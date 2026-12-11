use crate::types::{
    ExecBoundaryFact, ProjectGraph, SecurityRuleFact, SymbolNode, TestAssertionFact,
    normalize_route_pattern,
};
use ascent::ascent;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;

ascent! {
    struct BoundaryDatalog;

    // Input EDB relations (interned u32 IDs -> blazing fast integer hash joins!)
    relation prod_call(u32, u32);
    relation self_call(u32, u32, u32); // (caller_id, callee_id, call_line)
    relation tx_method(u32);
    relation method_tx(u32);
    relation distinct_tx_prop(u32);
    relation async_method(u32);
    relation tx_boundary_reset(u32); // @Async or REQUIRES_NEW/NOT_SUPPORTED/NEVER
    relation swallows_ex(u32, u32);  // (method_id, swallow_line)

    // Derived IDB fixpoint relations
    relation reaches_swallow(u32, u32, u32, u8); // (caller, sink, swallow_line, hops)
    relation tx_swallowed(u32, u32, u32, u8);
    relation aop_self_bypass(u32, u32, u32, u8); // (caller, callee, line, reason_code: 1=async, 2=distinct_prop, 3=non_tx_caller)

    reaches_swallow(m, m, line, 0) <-- swallows_ex(m, line);
    reaches_swallow(caller, sink, line, h + 1) <--
        prod_call(caller, mid),
        !tx_boundary_reset(mid),
        reaches_swallow(mid, sink, line, h),
        if *h < 4;

    tx_swallowed(caller, sink, line, h) <--
        tx_method(caller),
        reaches_swallow(caller, sink, line, h),
        if *h >= 1;

    aop_self_bypass(c, t, line, 1) <-- self_call(c, t, line), async_method(t);
    aop_self_bypass(c, t, line, 2) <-- self_call(c, t, line), method_tx(t), distinct_tx_prop(t);
    aop_self_bypass(c, t, line, 3) <-- self_call(c, t, line), method_tx(t), !tx_method(c);
}

ascent! {
    struct ServiceGuardDatalog;

    relation call_edge(u32, u32);
    relation is_auth_guard(u32);
    relation reaches_guard(u32, u32, u8); // (callable, guard_sym, hops)

    reaches_guard(g, g, 0) <-- is_auth_guard(g);
    reaches_guard(caller, g, h + 1) <--
        call_edge(caller, mid),
        reaches_guard(mid, g, h),
        if *h < 3;
}

fn is_service_auth_guard_symbol(sym: &SymbolNode) -> bool {
    if sym.kind != "callable" {
        return false;
    }
    // 1. Method/class itself carries a declarative security annotation (e.g. @PreAuthorize on @Service)
    if sym.guards.iter().any(|g| {
        let l = g.to_ascii_lowercase();
        !l.contains("transactional")
            && (l.contains("preauthorize")
                || l.contains("postauthorize")
                || l.contains("secured")
                || l.contains("rolesallowed")
                || l.contains("permission")
                || l.contains("auth")
                || l.contains("role")
                || l.contains("guard"))
    }) {
        return true;
    }
    let ml = sym.name.to_ascii_lowercase();
    let cl = sym.container.as_deref().unwrap_or("").to_ascii_lowercase();
    let fl = sym.file.to_ascii_lowercase();

    // 2. Method name itself explicitly checks/enforces permissions or ownership
    let explicit_method_guard = (ml.starts_with("require")
        || ml.starts_with("assert")
        || ml.starts_with("check")
        || ml.starts_with("ensure")
        || ml.starts_with("verify")
        || ml.starts_with("validate")
        || ml.starts_with("enforce")
        || ml.starts_with("authorize")
        || ml.starts_with("has")
        || ml.starts_with("can"))
        && (ml.contains("perm")
            || ml.contains("auth")
            || ml.contains("access")
            || ml.contains("role")
            || ml.contains("scope")
            || ml.contains("privilege")
            || ml.contains("owner")
            || ml.contains("creator")
            || ml.contains("allowed"));
    if explicit_method_guard {
        return true;
    }

    // 3. Dedicated Access/Permission/Security/Guard service with enforcement verb
    let is_guard_owner = cl.contains("permission")
        || cl.contains("access")
        || cl.contains("auth")
        || cl.contains("security")
        || cl.contains("guard")
        || cl.contains("scope")
        || fl.contains("/permission/")
        || fl.contains("/security/")
        || fl.contains("/auth/");
    if is_guard_owner
        && (ml.starts_with("require")
            || ml.starts_with("assert")
            || ml.starts_with("check")
            || ml.starts_with("ensure")
            || ml.starts_with("verify")
            || ml.starts_with("validate")
            || ml.starts_with("enforce")
            || ml.starts_with("authorize")
            || ml.starts_with("can")
            || ml.starts_with("has")
            || ml.starts_with("resolve")
            || ml.starts_with("filter"))
    {
        return true;
    }
    false
}

/// Uses compiled `ascent!` Datalog to propagate service-level authorization checks up to 3 hops
/// from HTTP endpoints into downstream `*Access*`/`*Permission*`/`*Guard*`/`@PreAuthorize` services.
/// Returns `symbol_id -> (guard_qualified_name, hops)`.
pub fn compute_service_level_auth_guards(graph: &ProjectGraph) -> FxHashMap<String, (String, u8)> {
    let mut id_to_idx: FxHashMap<&str, u32> = FxHashMap::default();
    let mut idx_to_sym: Vec<&SymbolNode> = Vec::new();
    for s in &graph.symbols {
        if s.kind == "callable" {
            let idx = idx_to_sym.len() as u32;
            id_to_idx.insert(s.id.as_str(), idx);
            idx_to_sym.push(s);
        }
    }
    if idx_to_sym.is_empty() {
        return FxHashMap::default();
    }

    let mut prog = ServiceGuardDatalog::default();
    for (i, s) in idx_to_sym.iter().enumerate() {
        // Don't treat controller endpoint itself as a "service-level" guard (controller guards are handled directly)
        let is_http_ep = s.entrypoint.as_ref().map(|e| e.kind == "http").unwrap_or(false);
        if !is_http_ep && is_service_auth_guard_symbol(s) {
            prog.is_auth_guard.push((i as u32,));
        }
    }
    if prog.is_auth_guard.is_empty() {
        return FxHashMap::default();
    }

    for edge in &graph.calls {
        if let (Some(&f), Some(&t)) = (id_to_idx.get(edge.from_id.as_str()), id_to_idx.get(edge.to_id.as_str())) {
            if f != t {
                prog.call_edge.push((f, t));
            }
        }
    }

    prog.run();

    let mut best: FxHashMap<u32, (u32, u8)> = FxHashMap::default();
    for &(caller, guard, hops) in &prog.reaches_guard {
        if hops == 0 {
            continue;
        }
        let replace = match best.get(&caller) {
            None => true,
            Some(&(_, old_h)) => hops < old_h,
        };
        if replace {
            best.insert(caller, (guard, hops));
        }
    }

    let mut out = FxHashMap::default();
    for (c_idx, (g_idx, hops)) in best {
        let cs = idx_to_sym[c_idx as usize];
        let gs = idx_to_sym[g_idx as usize];
        out.insert(cs.id.clone(), (gs.qualified_name.clone(), hops));
    }
    out
}

/// Runs the compiled `ascent` Datalog fixpoint engine on `graph` to derive whole-project
/// transitive execution boundaries (`tx_swallowed_exception` up to 4 hops stopping cleanly at tx resets,
/// and exact Spring AOP `tx_or_async_self_invocation`).
pub fn run_datalog_enrichment(graph: &mut ProjectGraph) {
    if graph.method_hints.is_empty() {
        return;
    }

    let mut id_to_idx: FxHashMap<&str, u32> = FxHashMap::default();
    let mut idx_to_hint: Vec<usize> = Vec::with_capacity(graph.method_hints.len());
    for (hi, h) in graph.method_hints.iter().enumerate() {
        let idx = idx_to_hint.len() as u32;
        id_to_idx.insert(h.callable_id.as_str(), idx);
        idx_to_hint.push(hi);
    }

    let mut prog = BoundaryDatalog::default();

    for (idx_u, &hi) in idx_to_hint.iter().enumerate() {
        let idx = idx_u as u32;
        let h = &graph.method_hints[hi];
        if h.is_transactional {
            prog.tx_method.push((idx,));
        }
        if h.has_method_transactional {
            prog.method_tx.push((idx,));
        }
        if h.has_distinct_tx_propagation {
            prog.distinct_tx_prop.push((idx,));
        }
        if h.is_async {
            prog.async_method.push((idx,));
        }
        if h.is_async || h.has_distinct_tx_propagation {
            prog.tx_boundary_reset.push((idx,));
        }
        if h.swallows_exception {
            prog.swallows_ex.push((idx, h.swallow_line));
        }
        for (target_id, call_line) in &h.self_calls {
            if let Some(&t_idx) = id_to_idx.get(target_id.as_str()) {
                if t_idx != idx {
                    prog.self_call.push((idx, t_idx, *call_line));
                }
            }
        }
    }

    for edge in &graph.calls {
        // Exclude low-confidence heuristic bare-name collisions from transitive tx_swallowed_exception propagation
        if edge.confidence == "heuristic" {
            continue;
        }
        if let (Some(&f), Some(&t)) = (id_to_idx.get(edge.from_id.as_str()), id_to_idx.get(edge.to_id.as_str())) {
            if f != t {
                prog.prod_call.push((f, t));
            }
        }
    }

    // Execute compiled semi-naive Datalog fixpoint!
    prog.run();

    let mut emitted: FxHashSet<(String, String)> = graph
        .exec_boundaries
        .iter()
        .map(|eb| (eb.kind.clone(), eb.callable_id.clone()))
        .collect();

    // Pick shortest hop per (caller) for tx_swallowed
    let mut best_tx: FxHashMap<u32, (u32, u32, u8)> = FxHashMap::default();
    for &(caller, sink, line, hops) in &prog.tx_swallowed {
        let replace = match best_tx.get(&caller) {
            None => true,
            Some(&(_, _, old_h)) => hops < old_h,
        };
        if replace {
            best_tx.insert(caller, (sink, line, hops));
        }
    }
    let mut best_tx_vec: Vec<(u32, (u32, u32, u8))> = best_tx.into_iter().collect();
    best_tx_vec.sort_by_key(|x| x.0);
    for (caller_idx, (sink_idx, sw_line, hops)) in best_tx_vec {
        let ch = &graph.method_hints[idx_to_hint[caller_idx as usize]];
        let sh = &graph.method_hints[idx_to_hint[sink_idx as usize]];
        if emitted.insert(("tx_swallowed_exception".to_string(), ch.callable_id.clone())) {
            let hop_note = if hops > 1 {
                format!(" ({hops} hops)")
            } else {
                String::new()
            };
            graph.exec_boundaries.push(ExecBoundaryFact {
                kind: "tx_swallowed_exception".to_string(),
                callable_id: ch.callable_id.clone(),
                callable_name: ch.callable_name.clone(),
                file: ch.file.clone(),
                line: ch.line,
                detail: format!(
                    "@Transactional method reaches{} {} ({}:{}) which catches Exception without rethrow — risk of silent failure or UnexpectedRollbackException",
                    hop_note, sh.callable_name, sh.file, sw_line
                ),
                confidence: "exact".to_string(),
            });
        }
    }

    let mut self_bypasses: Vec<(u32, u32, u32, u8)> = prog.aop_self_bypass.into_iter().collect();
    self_bypasses.sort();
    let mut emitted_self: FxHashSet<(u32, u32)> = FxHashSet::default();
    for (c_idx, t_idx, line, reason_code) in self_bypasses {
        if !emitted_self.insert((c_idx, t_idx)) {
            continue;
        }
        let ch = &graph.method_hints[idx_to_hint[c_idx as usize]];
        let th = &graph.method_hints[idx_to_hint[t_idx as usize]];
        let reason = match reason_code {
            1 => "@Async ignored — executes synchronously on caller thread",
            2 => "@Transactional(REQUIRES_NEW/NESTED/etc.) propagation ignored on self-invocation",
            _ => "non-transactional caller invokes @Transactional sibling via `this` — transaction ignored",
        };
        graph.exec_boundaries.push(ExecBoundaryFact {
            kind: "tx_or_async_self_invocation".to_string(),
            callable_id: ch.callable_id.clone(),
            callable_name: ch.callable_name.clone(),
            file: ch.file.clone(),
            line,
            detail: format!("Direct intra-class call to {} bypasses Spring proxy ({})", th.callable_name, reason),
            confidence: "exact".to_string(),
        });
    }
}

/// Checks whether an HTTP endpoint `(method, route)` matches a Spring `SecurityFilterChain` URL-level rule!
pub fn match_security_filter_rule<'a>(
    method: &str,
    route: &str,
    rules: &'a [SecurityRuleFact],
) -> Option<&'a SecurityRuleFact> {
    let norm_ep = normalize_route_pattern(route);
    for r in rules {
        // Coarse global interceptors (e.g. global ApiKeyInterceptor without path scope) are
        // informational only and must NOT silence fine-grained permission checks!
        if r.rule.starts_with("global_interceptor:") {
            continue;
        }
        if let Some(ref rm) = r.http_method {
            if rm != method && method != "ANY" {
                continue;
            }
        }
        let pat = r.pattern.trim();
        if pat == "/**" || pat == "/*" {
            return Some(r);
        }
        if let Some(prefix) = pat.strip_suffix("/**") {
            let np = normalize_route_pattern(prefix);
            if norm_ep == np || norm_ep.starts_with(&format!("{np}/")) {
                return Some(r);
            }
        } else if let Some(prefix) = pat.strip_suffix("/*") {
            let np = normalize_route_pattern(prefix);
            if norm_ep.starts_with(&format!("{np}/")) {
                return Some(r);
            }
        } else if normalize_route_pattern(pat) == norm_ep {
            return Some(r);
        }
    }
    None
}

// =========================================================================
// Test Seam Maps (`REAL -> ✂ MOCK CUT / UNWIRED_IN_UNIT_TEST -> UNREACHED`)
// & Assertion Reality Warnings
// =========================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TestSeamHop {
    pub symbol_id: String,
    pub symbol: String,
    pub file: String,
    pub line: u32,
    pub status: String, // "REAL" | "MOCK_CUT" | "UNWIRED_IN_UNIT_TEST" | "UNREACHED"
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mock_cut_evidence: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub isolated_tests: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TestSeamMap {
    pub chain_root: String,
    pub chain_root_file: String,
    pub has_end_to_end_real_path: bool,
    pub end_to_end_tests: Vec<String>,
    pub root_tests: Vec<String>,
    pub hops: Vec<TestSeamHop>,
    pub rendered_chain: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub caution: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AssertionRealityWarning {
    pub test_id: String,
    pub test_name: String,
    pub file: String,
    pub line: u32,
    pub classification: String,
    pub real_assert_count: u32,
    pub mock_verify_count: u32,
}

fn match_mock_for_symbol(graph: &ProjectGraph, test_file: &str, sym: &SymbolNode) -> Option<String> {
    for m in &graph.mocks {
        if m.test_file != test_file {
            continue;
        }
        if m.target_symbol_id.as_deref() == Some(sym.id.as_str())
            || m.target_file.as_deref() == Some(sym.file.as_str())
            || (sym.container.as_deref() == Some(m.target_name.as_str()))
        {
            return Some(format!("{}({})@{}:{}", m.mechanism, m.target_name, m.test_file, m.line));
        }
    }
    None
}

fn short_ref(full: &str) -> String {
    if let Some((head, tail)) = full.split_once('@') {
        let base = tail.rsplit('/').next().unwrap_or(tail);
        format!("{head}@{base}")
    } else {
        full.rsplit('/').next().unwrap_or(full).to_string()
    }
}

pub fn build_test_seam_maps(
    graph: &ProjectGraph,
    target_callable_ids: &[String],
    max_chains: usize,
    max_depth: usize,
) -> Vec<TestSeamMap> {
    if target_callable_ids.is_empty() {
        return Vec::new();
    }
    let test_file_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let sym_by_id: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let target_set: FxHashSet<&str> = target_callable_ids.iter().map(|s| s.as_str()).collect();

    let mut prod_callees: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    let mut prod_callers: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    let mut all_callers: FxHashMap<&str, Vec<&str>> = FxHashMap::default();

    for c in &graph.calls {
        if c.from_id == c.to_id {
            continue;
        }
        let (Some(&fs), Some(&ts)) = (sym_by_id.get(c.from_id.as_str()), sym_by_id.get(c.to_id.as_str())) else {
            continue;
        };
        all_callers.entry(ts.id.as_str()).or_default().push(fs.id.as_str());
        let f_test = fs.kind == "test" || test_file_set.contains(fs.file.as_str());
        let t_test = ts.kind == "test" || test_file_set.contains(ts.file.as_str());
        if !f_test && !t_test && fs.kind == "callable" && ts.kind == "callable" {
            let v = prod_callees.entry(fs.id.as_str()).or_default();
            if !v.contains(&ts.id.as_str()) {
                v.push(ts.id.as_str());
            }
            let vc = prod_callers.entry(ts.id.as_str()).or_default();
            if !vc.contains(&fs.id.as_str()) {
                vc.push(fs.id.as_str());
            }
        }
    }

    let mut test_imports: FxHashMap<&str, FxHashSet<&str>> = FxHashMap::default();
    for imp in &graph.imports {
        if test_file_set.contains(imp.from_file.as_str()) {
            test_imports
                .entry(imp.from_file.as_str())
                .or_default()
                .insert(imp.to_file.as_str());
        }
    }
    let test_files_with_mocks: FxHashSet<&str> = graph.mocks.iter().map(|m| m.test_file.as_str()).collect();
    let mut integration_test_files: FxHashSet<&str> = FxHashSet::default();
    for s in &graph.symbols {
        if !test_file_set.contains(s.file.as_str()) {
            continue;
        }
        if s.file.ends_with("IT.java")
            || s.file.ends_with("IntegrationTest.java")
            || s.file.ends_with("E2ETest.java")
            || s.annotations.iter().any(|a| {
                a.contains("SpringBootTest")
                    || a.contains("DataJpaTest")
                    || a.contains("WebMvcTest")
                    || a.contains("QuarkusTest")
            })
        {
            integration_test_files.insert(s.file.as_str());
        }
    }
    let mut test_direct_target_files: FxHashMap<&str, FxHashSet<&str>> = FxHashMap::default();
    for edge in &graph.calls {
        if let (Some(&f), Some(&t)) = (sym_by_id.get(edge.from_id.as_str()), sym_by_id.get(edge.to_id.as_str())) {
            if f.kind == "test" {
                test_direct_target_files.entry(f.file.as_str()).or_default().insert(t.file.as_str());
            }
        }
    }
    let is_mocked_unit_test = |tf: &str| test_files_with_mocks.contains(tf) && !integration_test_files.contains(tf);
    let is_wired_in_test = |tf: &str, target_file: &str| -> bool {
        test_imports.get(tf).map(|s| s.contains(target_file)).unwrap_or(false)
            || test_direct_target_files.get(tf).map(|s| s.contains(target_file)).unwrap_or(false)
    };

    // Helper closure via RefCell-free explicit fn
    let compute_tests_reaching = |sym_id: &str, cache: &mut FxHashMap<String, Vec<String>>| -> Vec<String> {
        if let Some(hit) = cache.get(sym_id) {
            return hit.clone();
        }
        let Some(&sym) = sym_by_id.get(sym_id) else {
            return Vec::new();
        };
        let mut found: FxHashSet<&str> = FxHashSet::default();
        let mut visited: FxHashSet<&str> = FxHashSet::default();
        visited.insert(sym_id);
        let mut frontier: Vec<(&str, Vec<&SymbolNode>)> = vec![(sym_id, vec![sym])];
        for depth in 0..4 {
            if frontier.is_empty() {
                break;
            }
            let mut next = Vec::new();
            for (cur_id, path_syms) in frontier {
                if let Some(callers) = all_callers.get(cur_id) {
                    for &cid in callers {
                        let Some(&cs) = sym_by_id.get(cid) else { continue };
                        if cs.kind == "test" {
                            let any_mocked = path_syms
                                .iter()
                                .any(|ps| match_mock_for_symbol(graph, &cs.file, ps).is_some());
                            let unwired = depth > 0
                                && is_mocked_unit_test(&cs.file)
                                && !is_wired_in_test(&cs.file, &sym.file);
                            if !any_mocked && !unwired {
                                found.insert(cs.id.as_str());
                            }
                            continue;
                        }
                        if visited.insert(cid) {
                            let mut np = path_syms.clone();
                            np.push(cs);
                            next.push((cid, np));
                        }
                    }
                }
            }
            frontier = next;
        }
        let mut out: Vec<String> = found.into_iter().map(|s| s.to_string()).collect();
        out.sort();
        cache.insert(sym_id.to_string(), out.clone());
        out
    };
    let mut tests_id_cache: FxHashMap<String, Vec<String>> = FxHashMap::default();

    // Pick chain roots among target_callable_ids
    let mut root_candidates: Vec<&SymbolNode> = target_callable_ids
        .iter()
        .filter_map(|id| sym_by_id.get(id.as_str()).copied())
        .filter(|s| s.kind == "callable" && !test_file_set.contains(s.file.as_str()))
        .filter(|s| prod_callees.get(s.id.as_str()).map(|v| !v.is_empty()).unwrap_or(false))
        .collect();
    root_candidates.sort_by(|a, b| {
        let a_has = prod_callers
            .get(a.id.as_str())
            .map(|v| v.iter().any(|c| target_set.contains(c)))
            .unwrap_or(false) as u8;
        let b_has = prod_callers
            .get(b.id.as_str())
            .map(|v| v.iter().any(|c| target_set.contains(c)))
            .unwrap_or(false) as u8;
        a_has
            .cmp(&b_has)
            .then_with(|| b.entrypoint.is_some().cmp(&a.entrypoint.is_some()))
            .then_with(|| {
                prod_callees
                    .get(b.id.as_str())
                    .map(|v| v.len())
                    .unwrap_or(0)
                    .cmp(&prod_callees.get(a.id.as_str()).map(|v| v.len()).unwrap_or(0))
            })
    });

    let mut raw_chains: Vec<Vec<&str>> = Vec::new();
    let mut seen_sig: FxHashSet<String> = FxHashSet::default();

    for root_sym in root_candidates.iter().take(max_chains * 2) {
        let mut stack: Vec<Vec<&str>> = vec![vec![root_sym.id.as_str()]];
        while let Some(path) = stack.pop() {
            if raw_chains.len() >= max_chains * 4 {
                break;
            }
            let cur_id = *path.last().unwrap();
            let cur_sym = sym_by_id.get(cur_id).copied();
            let mut nexts: Vec<(&str, &SymbolNode)> = prod_callees
                .get(cur_id)
                .map(|v| {
                    v.iter()
                        .copied()
                        .filter(|nid| !path.contains(nid))
                        .filter_map(|nid| sym_by_id.get(nid).map(|&s| (nid, s)))
                        .collect()
                })
                .unwrap_or_default();
            nexts.sort_by(|a, b| {
                let ac = target_set.contains(a.0) as u8;
                let bc = target_set.contains(b.0) as u8;
                bc.cmp(&ac)
                    .then_with(|| {
                        let ax = cur_sym.map(|cs| a.1.file != cs.file).unwrap_or(false) as u8;
                        let bx = cur_sym.map(|cs| b.1.file != cs.file).unwrap_or(false) as u8;
                        bx.cmp(&ax)
                    })
                    .then_with(|| {
                        prod_callees
                            .get(b.0)
                            .map(|v| v.len())
                            .unwrap_or(0)
                            .cmp(&prod_callees.get(a.0).map(|v| v.len()).unwrap_or(0))
                    })
            });

            let cross_depth = path.windows(2).fold(1usize, |acc, w| {
                let same = sym_by_id
                    .get(w[0])
                    .zip(sym_by_id.get(w[1]))
                    .map(|(x, y)| x.qualified_name == y.qualified_name)
                    .unwrap_or(false);
                if same { acc } else { acc + 1 }
            });

            if nexts.is_empty() || cross_depth >= max_depth || path.len() >= max_depth + 3 {
                if path.len() >= 2 {
                    let sig = path.join("->");
                    if seen_sig.insert(sig) {
                        raw_chains.push(path);
                    }
                }
                continue;
            }
            let branch_limit = if path.len() == 1 { 2 } else { 1 };
            for (nid, _) in nexts.into_iter().take(branch_limit) {
                let mut np = path.clone();
                np.push(nid);
                stack.push(np);
            }
        }
    }

    raw_chains.sort_by(|a, b| b.len().cmp(&a.len()));
    let mut maximal_chains: Vec<Vec<&str>> = Vec::new();
    for ch in raw_chains {
        let ch_str = ch.join("->");
        if maximal_chains.iter().any(|l| l.join("->").contains(&ch_str)) {
            continue;
        }
        let ch_set: FxHashSet<&str> = ch.iter().copied().collect();
        let dominated = maximal_chains.iter().any(|longer| {
            if longer.len() <= ch.len() || !longer.contains(&ch[0]) {
                return false;
            }
            let shared = longer.iter().filter(|id| ch_set.contains(*id)).count();
            shared >= 2.max(ch.len().saturating_sub(1))
        });
        if dominated {
            continue;
        }
        maximal_chains.push(ch);
    }

    let assertion_by_id: FxHashMap<&str, &TestAssertionFact> = graph
        .test_assertions
        .iter()
        .map(|a| (a.test_id.as_str(), a))
        .collect();

    let mut maps = Vec::new();
    for chain in maximal_chains {
        let root_sym = sym_by_id[chain[0]];
        let root_test_ids = compute_tests_reaching(root_sym.id.as_str(), &mut tests_id_cache);
        let mut surviving: Vec<String> = root_test_ids.clone();
        let mut hops = Vec::new();

        for (i, &cid) in chain.iter().enumerate() {
            let sym = sym_by_id[cid];
            if i == 0 {
                hops.push(TestSeamHop {
                    symbol_id: sym.id.clone(),
                    symbol: sym.qualified_name.clone(),
                    file: sym.file.clone(),
                    line: sym.start_line,
                    status: if !root_test_ids.is_empty() { "REAL" } else { "UNREACHED" }.to_string(),
                    mock_cut_evidence: Vec::new(),
                    isolated_tests: Vec::new(),
                });
                continue;
            }
            if surviving.is_empty() {
                let iso: Vec<String> = compute_tests_reaching(sym.id.as_str(), &mut tests_id_cache)
                    .into_iter()
                    .filter_map(|tid| sym_by_id.get(tid.as_str()).map(|t| format!("{}@{}", t.qualified_name, t.file)))
                    .take(3)
                    .collect();
                hops.push(TestSeamHop {
                    symbol_id: sym.id.clone(),
                    symbol: sym.qualified_name.clone(),
                    file: sym.file.clone(),
                    line: sym.start_line,
                    status: "UNREACHED".to_string(),
                    mock_cut_evidence: Vec::new(),
                    isolated_tests: iso,
                });
                continue;
            }

            let prev_sym = sym_by_id[chain[i - 1]];
            let mut next_surviving = Vec::new();
            let mut mock_ev = Vec::new();
            let mut unwired_cnt = 0usize;

            for tid in &surviving {
                let Some(&tsym) = sym_by_id.get(tid.as_str()) else { continue };
                if let Some(hit) = match_mock_for_symbol(graph, &tsym.file, sym) {
                    if !mock_ev.contains(&hit) {
                        mock_ev.push(hit);
                    }
                } else if sym.file != prev_sym.file
                    && is_mocked_unit_test(&tsym.file)
                    && !test_imports
                        .get(tsym.file.as_str())
                        .map(|s| s.contains(sym.file.as_str()))
                        .unwrap_or(false)
                {
                    unwired_cnt += 1;
                } else {
                    next_surviving.push(tid.clone());
                }
            }

            if !next_surviving.is_empty() {
                surviving = next_surviving;
                hops.push(TestSeamHop {
                    symbol_id: sym.id.clone(),
                    symbol: sym.qualified_name.clone(),
                    file: sym.file.clone(),
                    line: sym.start_line,
                    status: "REAL".to_string(),
                    mock_cut_evidence: mock_ev.into_iter().take(3).collect(),
                    isolated_tests: Vec::new(),
                });
            } else {
                surviving.clear();
                let iso: Vec<String> = compute_tests_reaching(sym.id.as_str(), &mut tests_id_cache)
                    .into_iter()
                    .filter(|tid| !root_test_ids.contains(tid))
                    .filter_map(|tid| sym_by_id.get(tid.as_str()).map(|t| format!("{}@{}", t.qualified_name, t.file)))
                    .take(3)
                    .collect();
                let status = if !mock_ev.is_empty() {
                    "MOCK_CUT"
                } else if unwired_cnt > 0 {
                    "UNWIRED_IN_UNIT_TEST"
                } else {
                    "UNREACHED"
                };
                hops.push(TestSeamHop {
                    symbol_id: sym.id.clone(),
                    symbol: sym.qualified_name.clone(),
                    file: sym.file.clone(),
                    line: sym.start_line,
                    status: status.to_string(),
                    mock_cut_evidence: mock_ev.into_iter().take(4).collect(),
                    isolated_tests: iso,
                });
            }
        }

        let has_e2e = !surviving.is_empty();
        let has_cut = hops.iter().any(|h| h.status == "MOCK_CUT");

        // Collapse consecutive overload-delegation hops with identical qualified_name + status
        let mut display: Vec<&TestSeamHop> = Vec::new();
        for h in &hops {
            if let Some(prev) = display.last() {
                if prev.symbol == h.symbol && prev.status == h.status {
                    continue;
                }
            }
            display.push(h);
        }

        let rendered_chain = display
            .iter()
            .map(|h| match h.status.as_str() {
                "REAL" => format!("{} [REAL]", h.symbol),
                "MOCK_CUT" => {
                    let ev = h.mock_cut_evidence.first().map(|s| short_ref(s)).unwrap_or_default();
                    let iso = h
                        .isolated_tests
                        .first()
                        .map(|s| format!(" (isolated: {})", short_ref(s)))
                        .unwrap_or_default();
                    format!("✂ MOCK CUT({ev}) -> {}{iso}", h.symbol)
                }
                "UNWIRED_IN_UNIT_TEST" => {
                    let iso = h
                        .isolated_tests
                        .first()
                        .map(|s| format!(" (isolated: {})", short_ref(s)))
                        .unwrap_or_default();
                    format!("✂ UNWIRED_IN_UNIT_TEST -> {}{iso}", h.symbol)
                }
                _ => {
                    let iso = h
                        .isolated_tests
                        .first()
                        .map(|s| format!(" (isolated: {})", short_ref(s)))
                        .unwrap_or_default();
                    format!("{} [UNREACHED]{iso}", h.symbol)
                }
            })
            .collect::<Vec<_>>()
            .join(" -> ");

        let mock_verify_root = root_test_ids
            .iter()
            .filter(|tid| {
                assertion_by_id
                    .get(tid.as_str())
                    .map(|a| a.classification == "mock_verify_only")
                    .unwrap_or(false)
            })
            .count();

        let caution = if has_cut && !has_e2e {
            Some("No single test executes this full chain end-to-end without a mock cut (integration seam unverified statically)".to_string())
        } else if root_test_ids.is_empty() {
            Some("Chain root has no static test caller".to_string())
        } else if mock_verify_root == root_test_ids.len() && !root_test_ids.is_empty() {
            Some("All tests reaching chain root are mock_verify_only (verify() without value assertions)".to_string())
        } else {
            None
        };

        maps.push(TestSeamMap {
            chain_root: root_sym.qualified_name.clone(),
            chain_root_file: root_sym.file.clone(),
            has_end_to_end_real_path: has_e2e,
            end_to_end_tests: surviving
                .iter()
                .filter_map(|tid| sym_by_id.get(tid.as_str()).map(|t| format!("{}@{}", t.qualified_name, t.file)))
                .take(5)
                .collect(),
            root_tests: root_test_ids
                .iter()
                .filter_map(|tid| sym_by_id.get(tid.as_str()).map(|t| format!("{}@{}", t.qualified_name, t.file)))
                .take(5)
                .collect(),
            hops,
            rendered_chain,
            caution,
        });
    }

    maps.sort_by(|a, b| {
        let a_cut = (a.hops.iter().any(|h| h.status == "MOCK_CUT") && !a.has_end_to_end_real_path) as u8;
        let b_cut = (b.hops.iter().any(|h| h.status == "MOCK_CUT") && !b.has_end_to_end_real_path) as u8;
        b_cut
            .cmp(&a_cut)
            .then_with(|| a.has_end_to_end_real_path.cmp(&b.has_end_to_end_real_path))
            .then_with(|| b.hops.len().cmp(&a.hops.len()))
    });
    maps.truncate(max_chains);
    maps
}

pub fn collect_assertion_warnings(
    graph: &ProjectGraph,
    relevant_test_files: &FxHashSet<String>,
    max_items: usize,
) -> Vec<AssertionRealityWarning> {
    let mut warnings: Vec<AssertionRealityWarning> = graph
        .test_assertions
        .iter()
        .filter(|a| relevant_test_files.is_empty() || relevant_test_files.contains(&a.file))
        .filter(|a| a.classification == "mock_verify_only" || a.classification == "no_assertion_found")
        .map(|a| AssertionRealityWarning {
            test_id: a.test_id.clone(),
            test_name: a.test_name.clone(),
            file: a.file.clone(),
            line: a.line,
            classification: a.classification.clone(),
            real_assert_count: a.real_assert_count,
            mock_verify_count: a.mock_verify_count,
        })
        .collect();
    warnings.sort_by(|a, b| {
        let ao = if a.classification == "mock_verify_only" { 0 } else { 1 };
        let bo = if b.classification == "mock_verify_only" { 0 } else { 1 };
        ao.cmp(&bo)
            .then_with(|| b.mock_verify_count.cmp(&a.mock_verify_count))
            .then_with(|| a.file.cmp(&b.file))
    });
    warnings.truncate(max_items);
    warnings
}

/// Tarjan's Strongly Connected Components (import cycles across files or modules).
pub fn find_import_cycles(edges: &[(String, String)]) -> Vec<Vec<String>> {
    let mut adj: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    let mut nodes: FxHashSet<&str> = FxHashSet::default();
    for (u, v) in edges {
        if u == v {
            continue;
        }
        adj.entry(u.as_str()).or_default().push(v.as_str());
        nodes.insert(u.as_str());
        nodes.insert(v.as_str());
    }
    let mut sorted_nodes: Vec<&str> = nodes.into_iter().collect();
    sorted_nodes.sort();

    struct State<'a> {
        index: usize,
        indices: FxHashMap<&'a str, usize>,
        lowlink: FxHashMap<&'a str, usize>,
        on_stack: FxHashSet<&'a str>,
        stack: Vec<&'a str>,
        cycles: Vec<Vec<String>>,
    }

    fn strongconnect<'a>(v: &'a str, adj: &FxHashMap<&'a str, Vec<&'a str>>, st: &mut State<'a>) {
        st.indices.insert(v, st.index);
        st.lowlink.insert(v, st.index);
        st.index += 1;
        st.stack.push(v);
        st.on_stack.insert(v);

        if let Some(nbrs) = adj.get(v) {
            for &w in nbrs {
                if !st.indices.contains_key(w) {
                    strongconnect(w, adj, st);
                    let lw = st.lowlink[w];
                    let lv = st.lowlink[v];
                    st.lowlink.insert(v, lv.min(lw));
                } else if st.on_stack.contains(w) {
                    let iw = st.indices[w];
                    let lv = st.lowlink[v];
                    st.lowlink.insert(v, lv.min(iw));
                }
            }
        }

        if st.lowlink[v] == st.indices[v] {
            let mut scc = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(w);
                scc.push(w.to_string());
                if w == v {
                    break;
                }
            }
            if scc.len() > 1 {
                scc.sort();
                st.cycles.push(scc);
            }
        }
    }

    let mut st = State {
        index: 0,
        indices: FxHashMap::default(),
        lowlink: FxHashMap::default(),
        on_stack: FxHashSet::default(),
        stack: Vec::new(),
        cycles: Vec::new(),
    };
    for v in sorted_nodes {
        if !st.indices.contains_key(v) {
            strongconnect(v, &adj, &mut st);
        }
    }
    st.cycles
}

/// Shortest call paths from `source_id` to `sink_id` in `graph.calls` (used by `srcproof_chop`).
pub fn shortest_call_paths(
    graph: &ProjectGraph,
    source_id: &str,
    sink_id: &str,
    max_depth: usize,
    max_paths: usize,
) -> Vec<Vec<String>> {
    let mut callees: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for c in &graph.calls {
        if c.from_id != c.to_id {
            let v = callees.entry(c.from_id.as_str()).or_default();
            if !v.contains(&c.to_id.as_str()) {
                v.push(c.to_id.as_str());
            }
        }
    }
    let mut found = Vec::new();
    let mut q: VecDeque<Vec<&str>> = VecDeque::new();
    q.push_back(vec![source_id]);
    let mut min_depth: FxHashMap<&str, usize> = FxHashMap::default();
    min_depth.insert(source_id, 0);
    let mut shortest_len = usize::MAX;

    while let Some(path) = q.pop_front() {
        if found.len() >= max_paths {
            break;
        }
        if path.len() - 1 > max_depth || path.len() > shortest_len.saturating_add(1) {
            continue;
        }
        let cur = *path.last().unwrap();
        if let Some(nbrs) = callees.get(cur) {
            for &nid in nbrs {
                if path.contains(&nid) {
                    continue;
                }
                let mut np = path.clone();
                np.push(nid);
                if nid == sink_id {
                    shortest_len = shortest_len.min(np.len());
                    found.push(np.into_iter().map(|s| s.to_string()).collect());
                    if found.len() >= max_paths {
                        break;
                    }
                } else if np.len() - 1 < max_depth {
                    let prev_d = min_depth.get(nid).copied().unwrap_or(usize::MAX);
                    if np.len() <= prev_d.saturating_add(1) {
                        min_depth.insert(nid, prev_d.min(np.len()));
                        q.push_back(np);
                    }
                }
            }
        }
    }
    found
}
