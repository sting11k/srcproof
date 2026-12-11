use crate::coverage::load_runtime_coverage_overlay;
use crate::datalog::{
    build_test_seam_maps, collect_assertion_warnings, compute_service_level_auth_guards,
    match_security_filter_rule,
};
use crate::lang::build_or_load_graph;
use crate::pdg::run_hrb_slice;
use crate::policy::evaluate_architectural_policy;
use crate::queries::{
    compute_arch_facts_in_memory, compute_diff_impact_in_memory, compute_full_diff_inventory,
    compute_merge_overlap_in_memory, compute_test_proof_in_memory,
};
use crate::semantic_diff::compute_semantic_diff;
use crate::sentinel::{EvidenceTokenSummary, issue_evidence_token};
use crate::snapshot::{assert_inside_root, git_diff_snippets_for_files, resolve_root, to_posix_rel};
use crate::sql::analyze_sql_diff_impact;
use crate::taint::compute_taint_in_memory;
use crate::types::{ExecBoundaryFact, SymbolNode, is_likely_test_path};
use crate::verify::{VerifyReceipt, build_targeted_test_commands, run_idempotent_verify};
use anyhow::Result;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use std::path::Path;

fn has_security_guard(guards: &[String]) -> bool {
    guards.iter().any(|g| {
        let l = g.to_ascii_lowercase();
        l.contains("auth")
            || l.contains("permission")
            || l.contains("role")
            || l.contains("secured")
            || l.contains("guard")
            || l.contains("middleware")
            || l.contains("access")
            || l.contains("policy")
    })
}

fn is_write_http(method: &str) -> bool {
    matches!(method.to_ascii_uppercase().as_str(), "POST" | "PUT" | "PATCH" | "DELETE" | "ANY")
}

fn classify_high_risk_non_code(rel: &str) -> Option<&'static str> {
    let lower = rel.to_ascii_lowercase();
    if lower.ends_with(".sql") || lower.contains("/migration") {
        if lower.contains("revoke")
            || lower.contains("drop")
            || lower.contains("delete")
            || lower.contains("grant")
            || lower.contains("role")
            || lower.contains("perm")
            || lower.contains("auth")
            || lower.contains("acl")
        {
            return Some("sql_security_or_destructive_migration");
        }
        return Some("sql_migration");
    }
    if (lower.contains("security") || lower.contains("auth") || lower.contains("rbac") || lower.contains("permission"))
        && (lower.ends_with(".yml")
            || lower.ends_with(".yaml")
            || lower.ends_with(".properties")
            || lower.ends_with(".json")
            || lower.ends_with(".xml"))
    {
        return Some("security_config");
    }
    if lower.ends_with("pom.xml")
        || lower.ends_with("build.gradle")
        || lower.ends_with("build.gradle.kts")
        || lower.ends_with("package.json")
        || lower.ends_with("cargo.toml")
        || lower.contains(".github/workflows/")
    {
        return Some("build_or_runtime_config");
    }
    None
}

fn module_key_of(file: &str) -> String {
    let parts: Vec<&str> = file.split('/').collect();
    if parts.len() <= 2 {
        parts.first().copied().unwrap_or("<root>").to_string()
    } else {
        parts[..parts.len().saturating_sub(1).min(6)].join("/")
    }
}

pub fn query_preflight_pack(
    root_opt: Option<&str>,
    scope: Option<&str>,
    files: Option<&[String]>,
    symbols: Option<&[String]>,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let max_items = max_items.clamp(5, 50);
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let graph = &res.graph;

    let mut target_files = FxHashSet::default();
    if let Some(fl) = files {
        for f in fl {
            target_files.insert(to_posix_rel(&root, &assert_inside_root(&root, f)?));
        }
    }
    let sym_names: FxHashSet<&str> = symbols
        .map(|v| v.iter().map(|s| s.as_str()).collect())
        .unwrap_or_default();
    let scope_pref = scope.unwrap_or("").trim_end_matches('/');

    let in_scope = |f: &str| {
        if !target_files.is_empty() {
            target_files.contains(f)
        } else if !scope_pref.is_empty() {
            f.starts_with(scope_pref)
        } else {
            true
        }
    };

    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let mut callers_cnt: FxHashMap<&str, usize> = FxHashMap::default();
    let mut callees_cnt: FxHashMap<&str, usize> = FxHashMap::default();
    for c in &graph.calls {
        *callers_cnt.entry(c.to_id.as_str()).or_insert(0) += 1;
        *callees_cnt.entry(c.from_id.as_str()).or_insert(0) += 1;
    }

    let scoped_callables: Vec<&SymbolNode> = graph
        .symbols
        .iter()
        .filter(|s| {
            s.kind == "callable"
                && !test_set.contains(s.file.as_str())
                && in_scope(&s.file)
                && (sym_names.is_empty()
                    || sym_names.contains(s.name.as_str())
                    || sym_names.contains(s.qualified_name.as_str()))
        })
        .collect();

    let target_surface: Vec<Value> = scoped_callables
        .iter()
        .take(max_items)
        .map(|s| {
            json!({
                "symbol": s.qualified_name,
                "file": s.file,
                "lines": [s.start_line, s.end_line],
                "callers": callers_cnt.get(s.id.as_str()).copied().unwrap_or(0),
                "callees": callees_cnt.get(s.id.as_str()).copied().unwrap_or(0),
                "entrypoint": s.entrypoint,
                "guards": s.guards,
            })
        })
        .collect();

    let exec_bounds: Vec<&ExecBoundaryFact> = graph
        .exec_boundaries
        .iter()
        .filter(|b| in_scope(&b.file))
        .take(max_items)
        .collect();

    // Shared state couplings (multi-writer)
    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let mut writers_by_state: FxHashMap<&str, FxHashSet<&str>> = FxHashMap::default();
    for se in &graph.state_edges {
        if se.access == "write" && in_scope(&se.file) {
            if let Some(cs) = sym_map.get(se.callable_id.as_str()) {
                writers_by_state.entry(se.state_id.as_str()).or_default().insert(cs.qualified_name.as_str());
            }
        }
    }
    let couplings: Vec<Value> = writers_by_state
        .into_iter()
        .filter(|(_, w)| w.len() >= 2)
        .take(10)
        .map(|(sid, w)| {
            let st = sym_map.get(sid);
            json!({
                "state": st.map(|x| x.qualified_name.as_str()).unwrap_or(sid),
                "file": st.map(|x| x.file.as_str()).unwrap_or(""),
                "writers": w.into_iter().collect::<Vec<_>>(),
            })
        })
        .collect();

    let arch = compute_arch_facts_in_memory(&root, graph, scope, None, max_items);
    let proof = compute_test_proof_in_memory(graph, &scoped_callables.iter().take(40).copied().collect::<Vec<_>>(), 4);
    let mut existing_tests: FxHashSet<String> = FxHashSet::default();
    if let Some(arr) = proof.get("proofs").and_then(|v| v.as_array()) {
        for p in arr {
            for k in ["direct_real_tests", "transitive_real_tests"] {
                if let Some(ts) = p.get(k).and_then(|v| v.as_array()) {
                    for t in ts {
                        if let Some(f) = t.get("file").and_then(|v| v.as_str()) {
                            existing_tests.insert(f.to_string());
                        }
                    }
                }
            }
        }
    }
    let test_vec: Vec<String> = existing_tests.into_iter().collect();
    let suggested = build_targeted_test_commands(&root, graph, &test_vec);
    let blind_spots: Vec<_> = graph
        .unresolved_calls
        .iter()
        .filter(|u| in_scope(&u.file))
        .take(10)
        .collect();

    let ev_tok = issue_evidence_token(
        &res.snapshot,
        "srcproof_preflight_pack",
        None,
        EvidenceTokenSummary {
            tool: "srcproof_preflight_pack".to_string(),
            critical_count: arch["summary"]["policy_errors"].as_u64().unwrap_or(0) as usize,
            warning_count: arch["summary"]["policy_warnings"].as_u64().unwrap_or(0) as usize,
            snapshot_mutated: false,
            verify_exit_code: None,
            blocking_reasons: Vec::new(),
            warning_reasons: Vec::new(),
        },
        use_cache,
        cache_path,
    );

    Ok(json!({
        "pack": "preflight",
        "snapshot": res.snapshot,
        "evidence_token": ev_tok,
        "languages": graph.languages,
        "scope": if !scope_pref.is_empty() { scope_pref.to_string() } else { "<all>".to_string() },
        "target_surface": target_surface,
        "execution_boundaries": exec_bounds,
        "blast_radius": {
            "hotspots": arch["hotspots"],
            "entrypoints": arch["entrypoints"],
            "file_cycles_count": arch["summary"]["file_cycles"],
            "boundary_violations": arch["boundary_violations"],
            "policy": arch["policy"],
        },
        "ownership_couplings": couplings,
        "existing_tests": {
            "summary": proof["summary"],
            "test_files": test_vec,
            "suggested_test_commands": suggested,
        },
        "blind_spots": {
            "unresolved_calls_count": blind_spots.len(),
            "samples": blind_spots,
        },
        "cache": res.cache,
    }))
}

pub fn query_evidence_pack(
    root_opt: Option<&str>,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    depth: usize,
    run_verify: bool,
    verify_commands: Option<&[Vec<String>]>,
    force_rerun: bool,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let max_items = max_items.clamp(5, 80);
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let graph = &res.graph;
    let inv = compute_full_diff_inventory(&root, graph, base_ref, head_ref);
    let impact = compute_diff_impact_in_memory(&root, &res.snapshot, graph, &inv, base_ref, head_ref, depth.clamp(1, 5), max_items);

    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let prod_files: Vec<String> = inv
        .all_changed_files
        .iter()
        .filter(|f| !test_set.contains(f.as_str()) && !is_likely_test_path(f) && graph.file_languages.contains_key(f.as_str()))
        .cloned()
        .collect();
    let test_files: Vec<String> = inv
        .all_changed_files
        .iter()
        .filter(|f| test_set.contains(f.as_str()) || is_likely_test_path(f))
        .cloned()
        .collect();
    let prod_callables: Vec<&SymbolNode> = inv
        .all_changed_symbols
        .iter()
        .filter(|s| s.kind == "callable" && !test_set.contains(s.file.as_str()) && !is_likely_test_path(&s.file))
        .collect();

    let proof = compute_test_proof_in_memory(graph, &prod_callables.iter().take(80).copied().collect::<Vec<_>>(), 4);
    let mut impacted_tests: FxHashSet<String> = test_files.iter().cloned().collect();
    let mut theater_flags = Vec::new();
    if let Some(arr) = proof.get("proofs").and_then(|v| v.as_array()) {
        for p in arr {
            let st = p["proof_status"].as_str().unwrap_or("");
            if st != "exact_real_path" && st != "http_route_test_match" {
                theater_flags.push(json!({
                    "symbol": p["symbol"],
                    "file": p["file"],
                    "proof_status": st,
                }));
            }
            for k in ["direct_real_tests", "transitive_real_tests"] {
                if let Some(ts) = p.get(k).and_then(|v| v.as_array()) {
                    for t in ts {
                        if let Some(f) = t.get("file").and_then(|v| v.as_str()) {
                            impacted_tests.insert(f.to_string());
                        }
                    }
                }
            }
        }
    }

    let prod_ids: Vec<String> = prod_callables.iter().take(80).map(|s| s.id.clone()).collect();
    let seams = build_test_seam_maps(graph, &prod_ids, 8, 7);
    let assertion_warnings = collect_assertion_warnings(graph, &impacted_tests, 15);
    let runtime_cov = load_runtime_coverage_overlay(&root, &prod_files, &inv.hunks);

    let test_vec: Vec<String> = impacted_tests.into_iter().collect();
    let suggested = build_targeted_test_commands(&root, graph, &test_vec);
    let mut receipts: Vec<VerifyReceipt> = Vec::new();
    if run_verify {
        let cmds: Vec<Vec<String>> = match verify_commands {
            Some(v) if !v.is_empty() => v.to_vec(),
            _ => suggested.clone(),
        };
        for cmd in cmds.into_iter().take(5) {
            if let Ok(r) = run_idempotent_verify(root_opt, None, &cmd, force_rerun, use_cache, cache_path) {
                receipts.push(r);
            }
        }
    }

    let changed_set_ev: FxHashSet<String> = inv.all_changed_files.iter().cloned().collect();
    let policy_ev = evaluate_architectural_policy(&root, graph, None, Some(&changed_set_ev));
    let taint_ev = compute_taint_in_memory(&root, graph, None, Some(&changed_set_ev), 15);
    let crit_taint_ev: Vec<String> = taint_ev
        .findings
        .iter()
        .filter(|f| f.severity == "critical")
        .map(|f| format!("TAINT_{}: {} -> {} ({}:{})", f.sink_kind, f.source_symbol, f.sink_symbol, f.sink_file, f.sink_line))
        .collect();
    let any_mutated = receipts.iter().any(|r| r.snapshot_mutated);
    let worst_exit = receipts.iter().map(|r| r.exit_code).find(|&c| c != 0).or_else(|| receipts.first().map(|r| r.exit_code));
    let mut ev_blockers = crit_taint_ev;
    for pv in &policy_ev.violations {
        if pv.severity == "error" {
            ev_blockers.push(format!("POLICY_ERROR[{}]: {} @ {}:{}", pv.rule_id, pv.detail, pv.file, pv.line));
        }
    }
    let mut ev_warnings: Vec<String> = Vec::new();
    if !theater_flags.is_empty() {
        ev_warnings.push(format!("{} symbol(s) lack direct/HTTP real test path", theater_flags.len()));
    }
    if !assertion_warnings.is_empty() {
        ev_warnings.push(format!("{} test(s) flagged mock_verify_only / no_assertion_found", assertion_warnings.len()));
    }
    let ev_tok = issue_evidence_token(
        &res.snapshot,
        "srcproof_evidence_pack",
        None,
        EvidenceTokenSummary {
            tool: "srcproof_evidence_pack".to_string(),
            critical_count: ev_blockers.len(),
            warning_count: ev_warnings.len(),
            snapshot_mutated: any_mutated,
            verify_exit_code: worst_exit,
            blocking_reasons: ev_blockers,
            warning_reasons: ev_warnings,
        },
        use_cache,
        cache_path,
    );

    Ok(json!({
        "pack": "evidence",
        "snapshot": res.snapshot,
        "evidence_token": ev_tok,
        "diff_range": impact["diff_range"],
        "change_accounting": {
            "total_changed_files": inv.all_changed_files.len(),
            "production_files_count": prod_files.len(),
            "test_files_count": test_files.len(),
            "changed_prod_callables": prod_callables.len(),
        },
        "affected_entrypoints": impact["affected_entrypoints"],
        "taint_analysis": taint_ev,
        "policy": policy_ev,
        "test_proof_summary": proof["summary"],
        "test_seam_maps": seams,
        "assertion_warnings": assertion_warnings,
        "runtime_coverage": runtime_cov,
        "theater_flags": theater_flags,
        "suggested_targeted_tests": test_vec,
        "suggested_test_commands": suggested,
        "verification_receipts": receipts,
        "unresolved_blind_spots": impact["unresolved_in_changed_files"],
        "cache": res.cache,
    }))
}

/// Strictly Read-Only One-Shot Review Pack — reuses ONE single loaded `ProjectGraph` in RAM!
pub fn query_review_pack(
    root_opt: Option<&str>,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    depth: usize,
    include_slices: bool,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let max_items = max_items.clamp(5, 80);

    // SINGLE load — ZERO redundant SQLite reloads!
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let graph = &res.graph;

    let inv = compute_full_diff_inventory(&root, graph, base_ref, head_ref);
    let impact = compute_diff_impact_in_memory(&root, &res.snapshot, graph, &inv, base_ref, head_ref, depth.clamp(1, 5), max_items);
    let arch = compute_arch_facts_in_memory(&root, graph, None, None, max_items);

    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let mut prod_callers_cnt: FxHashMap<&str, usize> = FxHashMap::default();
    for c in &graph.calls {
        if !test_set.contains(c.file.as_str()) && !is_likely_test_path(&c.file) {
            *prod_callers_cnt.entry(c.to_id.as_str()).or_insert(0) += 1;
        }
    }
    let state_writers: FxHashSet<&str> = graph
        .state_edges
        .iter()
        .filter(|se| se.access == "write")
        .map(|se| se.callable_id.as_str())
        .collect();

    let repo_guarded_http = graph
        .symbols
        .iter()
        .filter(|s| s.entrypoint.as_ref().map(|e| e.kind == "http").unwrap_or(false) && has_security_guard(&s.guards))
        .count();
    let repo_uses_http_guards = repo_guarded_http >= 3;

    let mut mod_http_totals: FxHashMap<String, (usize, usize)> = FxHashMap::default();
    for s in &graph.symbols {
        if s.entrypoint.as_ref().map(|e| e.kind == "http").unwrap_or(false) {
            let mk = module_key_of(&s.file);
            let e = mod_http_totals.entry(mk).or_insert((0, 0));
            e.0 += 1;
            if has_security_guard(&s.guards) {
                e.1 += 1;
            }
        }
    }

    let mut exec_by_callable: FxHashMap<&str, Vec<&ExecBoundaryFact>> = FxHashMap::default();
    for eb in &graph.exec_boundaries {
        exec_by_callable.entry(eb.callable_id.as_str()).or_default().push(eb);
    }

    let all_prod_callables: Vec<&SymbolNode> = inv
        .all_changed_symbols
        .iter()
        .filter(|s| s.kind == "callable" && !test_set.contains(s.file.as_str()) && !is_likely_test_path(&s.file))
        .collect();

    // Pre-score ALL changed production callables BEFORE slicing top 80 candidates!
    let service_auth_guards = compute_service_level_auth_guards(graph);
    let semantic_diff = compute_semantic_diff(&root, base_ref, head_ref, 120);
    let mut sem_by_sym: FxHashMap<(&str, &str), Vec<&str>> = FxHashMap::default();
    for f in &semantic_diff.findings {
        sem_by_sym
            .entry((f.file.as_str(), f.symbol.as_str()))
            .or_default()
            .push(f.kind.as_str());
    }

    struct Candidate<'a> {
        sym: &'a SymbolNode,
        pre_weight: i32,
        fan_in: usize,
        unguarded_http: bool,
        is_write_http: bool,
        filter_chain_rule: Option<String>,
        service_auth_guard: Option<(String, u8)>,
        bounds: Vec<&'a ExecBoundaryFact>,
    }

    let mut pre_scored: Vec<Candidate<'_>> = all_prod_callables
        .iter()
        .map(|&sym| {
            let mut w = 0i32;
            let is_http = sym.entrypoint.as_ref().map(|e| e.kind == "http").unwrap_or(false);
            let is_sec_guarded = has_security_guard(&sym.guards);
            let method = sym.entrypoint.as_ref().and_then(|e| e.method.as_deref()).unwrap_or("");
            let route = sym.entrypoint.as_ref().and_then(|e| e.route.as_deref()).unwrap_or("");
            let is_write = is_http && is_write_http(method);

            // Check Spring SecurityFilterChain URL-level match!
            let filter_rule = if is_http && !is_sec_guarded && !graph.security_rules.is_empty() {
                match_security_filter_rule(method, route, &graph.security_rules)
                    .map(|r| format!("{}:{}", r.rule, r.pattern))
            } else {
                None
            };
            let covered_by_filter = filter_rule
                .as_deref()
                .map(|r| !r.starts_with("permitAll"))
                .unwrap_or(false);

            // Check Datalog service-level auth guard propagation (1-3 hops downstream)!
            let svc_guard = if is_http && !is_sec_guarded && !covered_by_filter {
                service_auth_guards.get(&sym.id).cloned()
            } else {
                None
            };
            let covered_by_service = svc_guard.is_some();

            let unguarded =
                is_http && repo_uses_http_guards && !is_sec_guarded && !covered_by_filter && !covered_by_service;
            let bounds = exec_by_callable.get(sym.id.as_str()).cloned().unwrap_or_default();
            if let Some(skinds) = sem_by_sym.get(&(sym.file.as_str(), sym.qualified_name.as_str())) {
                for sk in skinds {
                    w += if *sk == "SECURITY_REGRESSION" { 12 } else if *sk == "TX_BOUNDARY_CHANGED" || *sk == "API_ROUTE_CHANGED" { 6 } else { 3 };
                }
            }
            if unguarded {
                w += if is_write { 7 } else { 5 };
            }
            if !bounds.is_empty() {
                w += 4;
            }
            if sym.entrypoint.is_some() {
                w += 4;
            }
            if !sym.guards.is_empty() {
                w += 3;
            }
            if state_writers.contains(sym.id.as_str()) {
                w += 2;
            }
            let fan_in = prod_callers_cnt.get(sym.id.as_str()).copied().unwrap_or(0);
            if fan_in >= 3 { w += 2; }
            if fan_in >= 10 { w += 2; }

            Candidate {
                sym,
                pre_weight: w,
                fan_in,
                unguarded_http: unguarded,
                is_write_http: is_write,
                filter_chain_rule: filter_rule,
                service_auth_guard: svc_guard,
                bounds,
            }
        })
        .collect();

    pre_scored.sort_by(|a, b| b.pre_weight.cmp(&a.pre_weight).then_with(|| b.fan_in.cmp(&a.fan_in)));

    let cand_limit = (max_items * 2).max(80);
    let top_cands: Vec<&Candidate<'_>> = pre_scored.iter().take(cand_limit).collect();
    let top_syms: Vec<&SymbolNode> = top_cands.iter().map(|c| c.sym).collect();
    let proof = compute_test_proof_in_memory(graph, &top_syms, 4);

    let mut proof_by_id: FxHashMap<&str, &Value> = FxHashMap::default();
    if let Some(arr) = proof.get("proofs").and_then(|v| v.as_array()) {
        for p in arr {
            if let Some(id) = p.get("symbol_id").and_then(|v| v.as_str()) {
                proof_by_id.insert(id, p);
            }
        }
    }

    let mut ranked_raw: Vec<(i32, usize, Value)> = top_cands
        .iter()
        .map(|c| {
            let p = proof_by_id.get(c.sym.id.as_str()).copied();
            let pstatus = p.and_then(|v| v["proof_status"].as_str()).unwrap_or("unknown");
            let mut reasons: Vec<String> = Vec::new();
            let mut weight = 0i32;

            if let Some(skinds) = sem_by_sym.get(&(c.sym.file.as_str(), c.sym.qualified_name.as_str())) {
                for sk in skinds {
                    reasons.push(format!("semantic_diff:{sk}"));
                    weight += if *sk == "SECURITY_REGRESSION" { 10 } else if *sk == "TX_BOUNDARY_CHANGED" || *sk == "API_ROUTE_CHANGED" { 6 } else { 3 };
                }
            }
            if c.unguarded_http {
                reasons.push(if c.is_write_http { "unguarded_write_http_entrypoint" } else { "unguarded_http_entrypoint" }.to_string());
                weight += if c.is_write_http { 6 } else { 4 };
            }
            if let Some(ref fr) = c.filter_chain_rule {
                reasons.push(format!("security_filter_chain:{fr}"));
            }
            if let Some((ref sg, hops)) = c.service_auth_guard {
                reasons.push(format!("service_auth_guard:{sg}({hops}h)"));
            }
            let unique_bounds: FxHashSet<&str> = c.bounds.iter().map(|b| b.kind.as_str()).collect();
            for bk in unique_bounds {
                reasons.push(format!("exec_boundary:{bk}"));
                weight += if bk == "tx_swallowed_exception" || bk == "tx_or_async_self_invocation" { 4 } else { 3 };
            }
            if let Some(ref ep) = c.sym.entrypoint {
                reasons.push(format!("entrypoint:{} {}", ep.method.as_deref().unwrap_or(&ep.kind), ep.route.as_deref().unwrap_or("")).trim().to_string());
                weight += 4;
            }
            if !c.sym.guards.is_empty() {
                reasons.push(format!("guarded:{}", c.sym.guards.join(",")));
                weight += 3;
            }
            match pstatus {
                "only_mocked" => { reasons.push("only_mocked_tests".to_string()); weight += 4; }
                "no_static_path_found" => { reasons.push("no_static_test_path".to_string()); weight += 3; }
                "polymorphic_real_path_only" => { reasons.push("polymorphic_test_only".to_string()); weight += 1; }
                "http_route_test_match" => { reasons.push("http_route_it_match".to_string()); }
                _ => {}
            }
            if state_writers.contains(c.sym.id.as_str()) {
                reasons.push("writes_shared_state".to_string());
                weight += 2;
            }
            if c.fan_in >= 3 {
                reasons.push(format!("prod_callers:{}", c.fan_in));
                weight += if c.fan_in >= 10 { 4 } else { 2 };
            }

            let val = json!({
                "symbol": c.sym.qualified_name,
                "symbol_id": c.sym.id,
                "file": c.sym.file,
                "lines": [c.sym.start_line, c.sym.end_line],
                "proof_status": pstatus,
                "prod_callers": c.fan_in,
                "risk_reasons": reasons,
            });
            (weight, c.fan_in, val)
        })
        .collect();

    ranked_raw.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    let risk_ranked: Vec<Value> = ranked_raw.into_iter().take(max_items).map(|x| x.2).collect();

    let unguarded_http: Vec<Value> = pre_scored
        .iter()
        .filter(|c| c.unguarded_http)
        .take(25)
        .map(|c| {
            let mk = module_key_of(&c.sym.file);
            let mrate = mod_http_totals.get(&mk).map(|(t, g)| format!("{g}/{t}"));
            json!({
                "symbol": c.sym.qualified_name,
                "file": c.sym.file,
                "line": c.sym.start_line,
                "method": c.sym.entrypoint.as_ref().and_then(|e| e.method.as_deref()).unwrap_or("HTTP"),
                "route": c.sym.entrypoint.as_ref().and_then(|e| e.route.as_deref()).unwrap_or(""),
                "module_guard_rate": mrate,
                "auth_status": "NO_AUTH_FOUND",
            })
        })
        .collect();

    let service_guarded_http: Vec<Value> = pre_scored
        .iter()
        .filter(|c| c.service_auth_guard.is_some())
        .take(20)
        .map(|c| {
            let (gname, hops) = c.service_auth_guard.as_ref().unwrap();
            json!({
                "symbol": c.sym.qualified_name,
                "file": c.sym.file,
                "line": c.sym.start_line,
                "method": c.sym.entrypoint.as_ref().and_then(|e| e.method.as_deref()).unwrap_or("HTTP"),
                "route": c.sym.entrypoint.as_ref().and_then(|e| e.route.as_deref()).unwrap_or(""),
                "service_guard": gname,
                "hops": hops,
            })
        })
        .collect();

    let changed_file_set: FxHashSet<&str> = inv.all_changed_files.iter().map(|s| s.as_str()).collect();
    let diff_exec_bounds: Vec<&ExecBoundaryFact> = graph
        .exec_boundaries
        .iter()
        .filter(|eb| changed_file_set.contains(eb.file.as_str()))
        .take(30)
        .collect();
    let sql_impact = analyze_sql_diff_impact(&root, &inv.all_changed_files, graph);

    let deleted_code_set: FxHashSet<&str> = semantic_diff
        .deleted_code_files
        .iter()
        .map(|s| s.as_str())
        .collect();
    let prod_existing_files: Vec<String> = inv
        .all_changed_files
        .iter()
        .filter(|f| !test_set.contains(f.as_str()) && !is_likely_test_path(f) && graph.file_languages.contains_key(f.as_str()))
        .cloned()
        .collect();
    let prod_deleted_files: Vec<String> = inv
        .all_changed_files
        .iter()
        .filter(|f| {
            !test_set.contains(f.as_str())
                && !is_likely_test_path(f)
                && !graph.file_languages.contains_key(f.as_str())
                && (deleted_code_set.contains(f.as_str()) || crate::types::LanguageId::from_extension(f).is_some())
        })
        .cloned()
        .collect();
    let mut prod_files = prod_existing_files.clone();
    prod_files.extend(prod_deleted_files.iter().cloned());
    let test_files: Vec<String> = inv
        .all_changed_files
        .iter()
        .filter(|f| test_set.contains(f.as_str()) || is_likely_test_path(f))
        .cloned()
        .collect();
    let other_files: Vec<String> = inv
        .all_changed_files
        .iter()
        .filter(|f| !prod_files.contains(f) && !test_files.contains(f))
        .cloned()
        .collect();

    let mut high_risk_non_code: Vec<Value> = other_files
        .iter()
        .filter_map(|f| classify_high_risk_non_code(f).map(|cat| json!({"file": f, "category": cat})))
        .collect();
    high_risk_non_code.sort_by_key(|v| {
        if v["category"].as_str().unwrap_or("").contains("security") { 0 } else { 1 }
    });
    high_risk_non_code.truncate(20);

    let mut rel_test_files: FxHashSet<String> = test_files.iter().cloned().collect();
    let mut theater_flags = Vec::new();
    if let Some(arr) = proof.get("proofs").and_then(|v| v.as_array()) {
        for p in arr {
            let st = p["proof_status"].as_str().unwrap_or("");
            if st != "exact_real_path" && st != "http_route_test_match" {
                theater_flags.push(json!({"symbol": p["symbol"], "file": p["file"], "proof_status": st}));
            }
            for k in ["direct_real_tests", "transitive_real_tests"] {
                if let Some(ts) = p.get(k).and_then(|v| v.as_array()) {
                    for t in ts {
                        if let Some(f) = t.get("file").and_then(|v| v.as_str()) {
                            rel_test_files.insert(f.to_string());
                        }
                    }
                }
            }
        }
    }
    theater_flags.truncate(max_items);

    let top_cand_ids: Vec<String> = top_cands.iter().map(|c| c.sym.id.clone()).collect();
    let seams = build_test_seam_maps(graph, &top_cand_ids, 8, 7);
    let assertion_warnings = collect_assertion_warnings(graph, &rel_test_files, 15);
    let runtime_cov = load_runtime_coverage_overlay(&root, &prod_existing_files, &inv.hunks);

    // Optional Diff-Guided HRB PDG Slices (< 5ms!)
    let mut key_slices = Vec::new();
    if include_slices {
        let mut hunks_by_file: FxHashMap<&str, Vec<&crate::types::DiffHunk>> = FxHashMap::default();
        for h in &inv.hunks {
            hunks_by_file.entry(h.file.as_str()).or_default().push(h);
        }
        for top in risk_ranked.iter().take(3) {
            let f = top["file"].as_str().unwrap_or("");
            let sym = top["symbol"].as_str().unwrap_or("");
            let s_start = top["lines"][0].as_u64().unwrap_or(1) as u32;
            let s_end = top["lines"][1].as_u64().unwrap_or(s_start as u64) as u32;
            let mut changed_lns = Vec::new();
            if let Some(fh) = hunks_by_file.get(f) {
                for h in fh {
                    let lo = h.start_line.max(s_start);
                    let hi = h.end_line.min(s_end);
                    for ln in lo..=hi {
                        if changed_lns.len() < 10 {
                            changed_lns.push(ln);
                        }
                    }
                }
            }
            let dir = if changed_lns.is_empty() { "backward" } else { "both" };
            let lines_opt = if changed_lns.is_empty() { None } else { Some(changed_lns.as_slice()) };
            if let Ok(sl) = run_hrb_slice(&root, graph, f, None, lines_opt, Some(sym), dir, 1, 25) {
                key_slices.push(json!({
                    "symbol": sym,
                    "file": f,
                    "anchor_line": sl.anchor.line,
                    "lines": sl.slice_lines,
                }));
            }
        }
    }

    let head_note = match (head_ref, res.snapshot.head_sha.as_deref()) {
        (Some(hr), Some(hsha)) if hr != "HEAD" && !hsha.starts_with(hr) => Some(format!(
            "Static graph reflects current HEAD ({}); diff accounting covers {}..{}.",
            &hsha[..hsha.len().min(10)],
            base_ref.unwrap_or("HEAD"),
            hr
        )),
        _ => None,
    };

    // Compact Hotspot Diff Hunks for Top 3 highest-risk files (eliminates redundant `git show` turns!)
    let mut hotspot_files: Vec<String> = Vec::new();
    for f in &semantic_diff.findings {
        if (f.severity == "critical" || f.severity == "high") && !hotspot_files.contains(&f.file) && hotspot_files.len() < 3 {
            hotspot_files.push(f.file.clone());
        }
    }
    for r in &risk_ranked {
        if hotspot_files.len() >= 3 {
            break;
        }
        if let Some(rf) = r["file"].as_str() {
            if !rf.is_empty() && !hotspot_files.iter().any(|x| x == rf) {
                hotspot_files.push(rf.to_string());
            }
        }
    }
    let hotspot_diff_hunks: Vec<Value> = git_diff_snippets_for_files(&root, base_ref, head_ref, &hotspot_files, 24)
        .into_iter()
        .map(|(file, diff)| json!({ "file": file, "diff": diff }))
        .collect();

    let changed_set_owned: FxHashSet<String> = inv.all_changed_files.iter().cloned().collect();
    let policy_rep = evaluate_architectural_policy(&root, graph, None, Some(&changed_set_owned));
    let taint_rep = compute_taint_in_memory(&root, graph, None, Some(&changed_set_owned), 15);

    let mut rev_blockers: Vec<String> = Vec::new();
    for f in &semantic_diff.findings {
        if f.severity == "critical" {
            rev_blockers.push(format!("{}: {} @ {}:{}", f.kind, f.symbol, f.file, f.line));
        }
    }
    for tf in &taint_rep.findings {
        if tf.severity == "critical" {
            rev_blockers.push(format!(
                "TAINT_{}: {} -> {} ({}:{})",
                tf.sink_kind, tf.source_symbol, tf.sink_symbol, tf.sink_file, tf.sink_line
            ));
        }
    }
    for pv in &policy_rep.violations {
        if pv.severity == "error" {
            rev_blockers.push(format!("POLICY_ERROR[{}]: {} @ {}:{}", pv.rule_id, pv.detail, pv.file, pv.line));
        }
    }
    let mut rev_warnings: Vec<String> = Vec::new();
    if !theater_flags.is_empty() {
        rev_warnings.push(format!("{} changed callable(s) lack real test proof", theater_flags.len()));
    }
    if !assertion_warnings.is_empty() {
        rev_warnings.push(format!("{} mock_verify_only / weak assertion warning(s)", assertion_warnings.len()));
    }
    let rev_tok = issue_evidence_token(
        &res.snapshot,
        "srcproof_review_pack",
        None,
        EvidenceTokenSummary {
            tool: "srcproof_review_pack".to_string(),
            critical_count: rev_blockers.len(),
            warning_count: rev_warnings.len(),
            snapshot_mutated: false,
            verify_exit_code: None,
            blocking_reasons: rev_blockers,
            warning_reasons: rev_warnings,
        },
        use_cache,
        cache_path,
    );

    let mut out = json!({
        "pack": "review",
        "read_only_guaranteed": true,
        "snapshot": res.snapshot,
        "evidence_token": rev_tok,
        "diff_range": impact["diff_range"],
        "head_ref": head_ref,
        "review_manifest": {
            "total_changed_files": inv.all_changed_files.len(),
            "production_files_count": prod_files.len(),
            "production_existing_files_count": prod_existing_files.len(),
            "production_deleted_files_count": prod_deleted_files.len(),
            "test_files_count": test_files.len(),
            "other_files_count": other_files.len(),
            "deleted_code_files_count": semantic_diff.deleted_code_files.len(),
            "deleted_code_files": semantic_diff.deleted_code_files.iter().take(20).collect::<Vec<_>>(),
            "changed_prod_callables_total": all_prod_callables.len(),
            "candidates_checked_for_test_proof": top_cands.len(),
            "production_files": prod_files.iter().take(40).collect::<Vec<_>>(),
            "test_files": test_files.iter().take(40).collect::<Vec<_>>(),
            "other_files": other_files.iter().take(25).collect::<Vec<_>>(),
            "high_risk_non_code_files": high_risk_non_code,
        },
        "semantic_diff": semantic_diff,
        "taint_analysis": taint_rep,
        "policy": policy_rep,
        "unguarded_http_endpoints": unguarded_http,
        "service_guarded_http_endpoints": service_guarded_http,
        "security_filter_rules_count": graph.security_rules.len(),
        "execution_boundaries": diff_exec_bounds,
        "sql_schema_and_permission_impact": sql_impact.into_iter().take(20).collect::<Vec<_>>(),
        "risk_ranked_symbols": risk_ranked,
        "affected_entrypoints": impact["affected_entrypoints"],
        "test_seam_maps": seams,
        "assertion_warnings": assertion_warnings,
        "runtime_coverage": runtime_cov,
        "theater_flags": theater_flags,
        "hotspot_diff_hunks": hotspot_diff_hunks,
        "boundary_and_cycle_alerts": {
            "boundary_violations": arch["boundary_violations"],
            "import_cycles_touching_diff": arch["file_cycles"],
        },
        "blind_spots": {
            "unresolved_calls": impact["unresolved_in_changed_files"],
            "note": "Review must inspect unresolved_calls and polymorphic_real_path_only paths manually before concluding.",
        },
        "cache": res.cache,
    });
    if let Some(n) = head_note {
        out["snapshot_note"] = json!(n);
    }
    if include_slices {
        out["key_slices"] = json!(key_slices);
    }
    Ok(out)
}

pub fn query_merge_pack(
    root_opt: Option<&str>,
    base_ref: &str,
    ref_a: &str,
    ref_b: &str,
    run_verify: bool,
    verify_commands: Option<&[Vec<String>]>,
    force_rerun: bool,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let overlap = compute_merge_overlap_in_memory(&root, &res.snapshot, &res.graph, base_ref, ref_a, ref_b);
    let mut flags = Vec::new();
    if overlap["same_file_overlaps"].as_array().map(|a| !a.is_empty()).unwrap_or(false) {
        flags.push(format!("same_file_overlap:{}", overlap["same_file_overlaps"].as_array().unwrap().len()));
    }
    if overlap["cross_branch_calls"].as_array().map(|a| !a.is_empty()).unwrap_or(false) {
        flags.push(format!("cross_branch_calls:{}", overlap["cross_branch_calls"].as_array().unwrap().len()));
    }
    if overlap["shared_state_overlaps"].as_array().map(|a| !a.is_empty()).unwrap_or(false) {
        flags.push(format!("shared_state_overlap:{}", overlap["shared_state_overlaps"].as_array().unwrap().len()));
    }
    let mut receipts = Vec::new();
    if run_verify {
        if let Some(cmds) = verify_commands {
            for cmd in cmds.iter().take(5) {
                if let Ok(r) = run_idempotent_verify(root_opt, None, cmd, force_rerun, use_cache, cache_path) {
                    receipts.push(r);
                }
            }
        }
    }
    let merge_tok = issue_evidence_token(
        &res.snapshot,
        "srcproof_merge_pack",
        None,
        EvidenceTokenSummary {
            tool: "srcproof_merge_pack".to_string(),
            critical_count: 0,
            warning_count: flags.len(),
            snapshot_mutated: receipts.iter().any(|r| r.snapshot_mutated),
            verify_exit_code: receipts.iter().map(|r| r.exit_code).find(|&c| c != 0).or_else(|| receipts.first().map(|r| r.exit_code)),
            blocking_reasons: Vec::new(),
            warning_reasons: flags.clone(),
        },
        use_cache,
        cache_path,
    );
    Ok(json!({
        "pack": "merge",
        "snapshot": res.snapshot,
        "evidence_token": merge_tok,
        "refs": overlap["refs"],
        "clean_git_does_not_prove_compatibility": !flags.is_empty(),
        "behavioral_risk_flags": flags,
        "overlap": overlap,
        "verification_receipts": receipts,
        "cache": res.cache,
    }))
}
