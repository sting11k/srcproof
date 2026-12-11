use crate::datalog::{
    compute_service_level_auth_guards, find_import_cycles, match_security_filter_rule,
};
use crate::queries::compute_test_proof_in_memory;
use crate::types::{ProjectGraph, SymbolNode, is_likely_test_path};
use ascent::ascent;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};

ascent! {
    struct FileReachDatalog;

    relation edge(u32, u32);
    relation reaches(u32, u32, u8); // (from_file, to_file, hops)

    reaches(a, b, 1) <-- edge(a, b);
    reaches(a, c, h + 1) <--
        reaches(a, b, h),
        edge(b, c),
        if *h < 4;
}

#[derive(Debug, Clone, Deserialize)]
pub struct InvariantRule {
    pub id: String,
    pub kind: String, // "forbid_dependency" | "require_guard" | "forbid_state_writer" | "forbid_cycles" | "require_real_test" | "max_fan_in"
    #[serde(default = "default_sev")]
    pub severity: String, // "error" | "warn"
    #[serde(default)]
    pub message: Option<String>,
    // forbid_dependency
    #[serde(default)]
    pub from: Option<String>,
    #[serde(default)]
    pub to: Option<String>,
    #[serde(default)]
    pub transitive: bool,
    // require_guard
    #[serde(default)]
    pub route_prefix: Option<String>,
    #[serde(default)]
    pub guard_pattern: Option<String>,
    // forbid_state_writer
    #[serde(default)]
    pub state_pattern: Option<String>,
    #[serde(default)]
    pub allowed_writers: Vec<String>,
    // forbid_cycles / require_real_test / max_fan_in
    #[serde(default)]
    pub scope: Option<String>,
    #[serde(default)]
    pub threshold: Option<usize>,
}

fn default_sev() -> String {
    "error".to_string()
}

#[derive(Debug, Clone, Deserialize)]
struct LegacyBoundary {
    name: Option<String>,
    from: String,
    forbid: String,
}

#[derive(Debug, Clone, Default, Deserialize)]
struct PolicyFileSchema {
    #[serde(default)]
    invariants: Vec<InvariantRule>,
    #[serde(default)]
    rules: Vec<InvariantRule>,
    #[serde(default)]
    boundaries: Vec<LegacyBoundary>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PolicyViolation {
    pub rule_id: String,
    pub kind: String,
    pub severity: String, // "error" | "warn"
    pub file: String,
    pub line: u32,
    pub symbol_or_target: String,
    pub detail: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PolicyReport {
    pub policy_file: Option<String>,
    pub rules_evaluated: usize,
    pub errors_count: usize,
    pub warnings_count: usize,
    pub violations: Vec<PolicyViolation>,
}

fn glob_matches(pattern: &str, text: &str) -> bool {
    let p = pattern.trim();
    if p.is_empty() || p == "*" || p == "**" {
        return true;
    }
    // Support simple glob (`**/foo/**`, `prefix/**`, `*.java`, substring if no wildcard)
    if !p.contains('*') {
        return text.contains(p);
    }
    let parts: Vec<&str> = p.split('*').filter(|s| !s.is_empty()).collect();
    if parts.is_empty() {
        return true;
    }
    let mut rest = text;
    for (i, part) in parts.iter().enumerate() {
        if i == 0 && !p.starts_with('*') {
            if let Some(after) = rest.strip_prefix(part) {
                rest = after;
            } else {
                return false;
            }
        } else if let Some(idx) = rest.find(part) {
            rest = &rest[idx + part.len()..];
        } else {
            return false;
        }
    }
    if !p.ends_with('*') {
        if let Some(last) = parts.last() {
            return text.ends_with(last);
        }
    }
    true
}

fn find_policy_file(root: &Path, explicit: Option<&str>) -> Option<PathBuf> {
    if let Some(e) = explicit {
        let p = Path::new(e);
        let full = if p.is_absolute() { p.to_path_buf() } else { root.join(p) };
        if full.is_file() {
            return Some(full);
        }
    }
    for rel in [".srcproof/invariants.json", ".srcproof/rules.json", "srcproof.invariants.json", "srcproof.rules.json"] {
        let p = root.join(rel);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

/// Evaluates declarative Architectural Policy-as-Code invariants (`.srcproof/invariants.json`)
/// via compiled `ascent!` Datalog fixpoint (`forbid_dependency` direct+transitive, `require_guard`,
/// `forbid_state_writer`, `forbid_cycles`, `require_real_test`, `max_fan_in`).
pub fn evaluate_architectural_policy(
    root: &Path,
    graph: &ProjectGraph,
    explicit_rules_file: Option<&str>,
    target_files: Option<&FxHashSet<String>>,
) -> PolicyReport {
    let Some(pf_path) = find_policy_file(root, explicit_rules_file) else {
        return PolicyReport::default();
    };
    let Ok(raw) = fs::read_to_string(&pf_path) else {
        return PolicyReport::default();
    };
    let Ok(parsed) = serde_json::from_str::<PolicyFileSchema>(&raw) else {
        return PolicyReport {
            policy_file: Some(pf_path.to_string_lossy().to_string()),
            ..Default::default()
        };
    };

    let mut rules = parsed.invariants;
    rules.extend(parsed.rules);
    for (idx, lb) in parsed.boundaries.into_iter().enumerate() {
        rules.push(InvariantRule {
            id: lb.name.unwrap_or_else(|| format!("boundary_{idx}")),
            kind: "forbid_dependency".to_string(),
            severity: "error".to_string(),
            message: None,
            from: Some(lb.from),
            to: Some(lb.forbid),
            transitive: false,
            route_prefix: None,
            guard_pattern: None,
            state_pattern: None,
            allowed_writers: Vec::new(),
            scope: None,
            threshold: None,
        });
    }

    if rules.is_empty() {
        return PolicyReport {
            policy_file: Some(pf_path.to_string_lossy().to_string()),
            ..Default::default()
        };
    }

    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let in_target = |file: &str| -> bool {
        match target_files {
            Some(tf) => tf.contains(file),
            None => true,
        }
    };

    // Lazy-build transitive file reachability in `ascent!` only if any rule requests `transitive: true`
    let needs_transitive = rules.iter().any(|r| r.kind == "forbid_dependency" && r.transitive);
    let mut file_to_idx: FxHashMap<&str, u32> = FxHashMap::default();
    let mut idx_to_file: Vec<&str> = Vec::new();
    let mut transitive_reach: Vec<(u32, u32, u8)> = Vec::new();
    if needs_transitive {
        for f in &graph.files {
            if !test_set.contains(f.as_str()) {
                let idx = idx_to_file.len() as u32;
                file_to_idx.insert(f.as_str(), idx);
                idx_to_file.push(f.as_str());
            }
        }
        let mut prog = FileReachDatalog::default();
        for imp in &graph.imports {
            if let (Some(&a), Some(&b)) = (file_to_idx.get(imp.from_file.as_str()), file_to_idx.get(imp.to_file.as_str())) {
                if a != b {
                    prog.edge.push((a, b));
                }
            }
        }
        prog.run();
        transitive_reach = prog.reaches;
    }

    let needs_svc_guards = rules.iter().any(|r| r.kind == "require_guard");
    let svc_guards = if needs_svc_guards {
        compute_service_level_auth_guards(graph)
    } else {
        FxHashMap::default()
    };

    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let mut violations: Vec<PolicyViolation> = Vec::new();

    for rule in &rules {
        match rule.kind.as_str() {
            "forbid_dependency" => {
                let from_pat = rule.from.as_deref().unwrap_or("");
                let to_pat = rule.to.as_deref().unwrap_or("");
                if from_pat.is_empty() || to_pat.is_empty() {
                    continue;
                }
                let mut seen_pair: FxHashSet<(String, String)> = FxHashSet::default();
                for imp in &graph.imports {
                    if test_set.contains(imp.from_file.as_str()) || !in_target(&imp.from_file) {
                        continue;
                    }
                    if glob_matches(from_pat, &imp.from_file) && glob_matches(to_pat, &imp.to_file) {
                        if seen_pair.insert((imp.from_file.clone(), imp.to_file.clone())) {
                            violations.push(PolicyViolation {
                                rule_id: rule.id.clone(),
                                kind: rule.kind.clone(),
                                severity: rule.severity.clone(),
                                file: imp.from_file.clone(),
                                line: imp.line,
                                symbol_or_target: imp.to_file.clone(),
                                detail: rule.message.clone().unwrap_or_else(|| {
                                    format!(
                                        "Forbidden direct dependency: {} imports {} (violates {} -> {})",
                                        imp.from_file, imp.to_file, from_pat, to_pat
                                    )
                                }),
                            });
                        }
                    }
                }
                if rule.transitive {
                    for &(a, b, hops) in &transitive_reach {
                        if hops <= 1 {
                            continue;
                        }
                        let fa = idx_to_file[a as usize];
                        let fb = idx_to_file[b as usize];
                        if !in_target(fa) {
                            continue;
                        }
                        if glob_matches(from_pat, fa) && glob_matches(to_pat, fb) {
                            if seen_pair.insert((fa.to_string(), fb.to_string())) {
                                violations.push(PolicyViolation {
                                    rule_id: rule.id.clone(),
                                    kind: rule.kind.clone(),
                                    severity: rule.severity.clone(),
                                    file: fa.to_string(),
                                    line: 1,
                                    symbol_or_target: fb.to_string(),
                                    detail: rule.message.clone().unwrap_or_else(|| {
                                        format!(
                                            "Forbidden transitive ({hops}-hop) dependency via Datalog: {fa} reaches {fb}"
                                        )
                                    }),
                                });
                            }
                        }
                    }
                }
            }
            "require_guard" => {
                let rpref = rule.route_prefix.as_deref().unwrap_or("/");
                let scope_pat = rule.scope.as_deref().unwrap_or("**");
                let gpat = rule.guard_pattern.as_deref().unwrap_or("");
                let gtokens: Vec<String> = gpat
                    .split('|')
                    .map(|s| s.trim().to_ascii_lowercase())
                    .filter(|s| !s.is_empty())
                    .collect();

                for s in &graph.symbols {
                    if s.kind != "callable" || test_set.contains(s.file.as_str()) || !in_target(&s.file) {
                        continue;
                    }
                    let Some(ref ep) = s.entrypoint else { continue };
                    if ep.kind != "http" {
                        continue;
                    }
                    let route = ep.route.as_deref().unwrap_or("");
                    let method = ep.method.as_deref().unwrap_or("ANY");
                    if !route.starts_with(rpref) || !glob_matches(scope_pat, &s.file) {
                        continue;
                    }
                    let mut all_guards: Vec<String> = s.guards.clone();
                    if let Some(fr) = match_security_filter_rule(method, route, &graph.security_rules) {
                        if !fr.rule.starts_with("permitAll") {
                            all_guards.push(fr.rule.clone());
                        }
                    }
                    if let Some((sg, _)) = svc_guards.get(&s.id) {
                        all_guards.push(sg.clone());
                    }
                    let satisfied = if gtokens.is_empty() {
                        !all_guards.is_empty()
                    } else {
                        all_guards.iter().any(|g| {
                            let gl = g.to_ascii_lowercase();
                            gtokens.iter().any(|tok| gl.contains(tok))
                        })
                    };
                    if !satisfied {
                        violations.push(PolicyViolation {
                            rule_id: rule.id.clone(),
                            kind: rule.kind.clone(),
                            severity: rule.severity.clone(),
                            file: s.file.clone(),
                            line: s.start_line,
                            symbol_or_target: format!("{method} {route} ({})", s.qualified_name),
                            detail: rule.message.clone().unwrap_or_else(|| {
                                format!(
                                    "Endpoint {method} {route} ({}) lacks required guard matching `{gpat}` across controller, SecurityFilterChain, and 3-hop service layer",
                                    s.qualified_name
                                )
                            }),
                        });
                    }
                }
            }
            "forbid_state_writer" => {
                let spat = rule.state_pattern.as_deref().unwrap_or("");
                if spat.is_empty() {
                    continue;
                }
                for se in &graph.state_edges {
                    if se.access != "write" || test_set.contains(se.file.as_str()) || !in_target(&se.file) {
                        continue;
                    }
                    let st_name = sym_map
                        .get(se.state_id.as_str())
                        .map(|s| s.qualified_name.as_str())
                        .unwrap_or(se.state_id.as_str());
                    if !glob_matches(spat, st_name) && !st_name.contains(spat) {
                        continue;
                    }
                    let allowed = rule
                        .allowed_writers
                        .iter()
                        .any(|aw| glob_matches(aw, &se.file));
                    if !allowed {
                        let writer = sym_map
                            .get(se.callable_id.as_str())
                            .map(|s| s.qualified_name.as_str())
                            .unwrap_or(se.callable_id.as_str());
                        violations.push(PolicyViolation {
                            rule_id: rule.id.clone(),
                            kind: rule.kind.clone(),
                            severity: rule.severity.clone(),
                            file: se.file.clone(),
                            line: se.line,
                            symbol_or_target: format!("{writer} -> {st_name}"),
                            detail: rule.message.clone().unwrap_or_else(|| {
                                format!(
                                    "Unauthorized state mutation: {writer} writes `{st_name}` outside allowed writers {:?}",
                                    rule.allowed_writers
                                )
                            }),
                        });
                    }
                }
            }
            "forbid_cycles" => {
                let scope_pat = rule.scope.as_deref().unwrap_or("**");
                let imp_edges: Vec<(String, String)> = graph
                    .imports
                    .iter()
                    .map(|e| (e.from_file.clone(), e.to_file.clone()))
                    .collect();
                for cyc in find_import_cycles(&imp_edges).into_iter().take(20) {
                    if cyc.iter().any(|f| glob_matches(scope_pat, f) && in_target(f)) {
                        violations.push(PolicyViolation {
                            rule_id: rule.id.clone(),
                            kind: rule.kind.clone(),
                            severity: rule.severity.clone(),
                            file: cyc[0].clone(),
                            line: 1,
                            symbol_or_target: cyc.join(" -> "),
                            detail: rule.message.clone().unwrap_or_else(|| {
                                format!("Circular dependency cycle ({} files): {}", cyc.len(), cyc.join(" -> "))
                            }),
                        });
                    }
                }
            }
            "require_real_test" => {
                let scope_pat = rule.scope.as_deref().unwrap_or("**");
                let targets: Vec<&SymbolNode> = graph
                    .symbols
                    .iter()
                    .filter(|s| {
                        s.kind == "callable"
                            && !test_set.contains(s.file.as_str())
                            && !is_likely_test_path(&s.file)
                            && glob_matches(scope_pat, &s.file)
                            && in_target(&s.file)
                    })
                    .take(60)
                    .collect();
                if !targets.is_empty() {
                    let proof = compute_test_proof_in_memory(graph, &targets, 4);
                    if let Some(arr) = proof.get("proofs").and_then(|v| v.as_array()) {
                        for p in arr {
                            let st = p["proof_status"].as_str().unwrap_or("");
                            if st == "only_mocked" || st == "no_static_path_found" {
                                violations.push(PolicyViolation {
                                    rule_id: rule.id.clone(),
                                    kind: rule.kind.clone(),
                                    severity: rule.severity.clone(),
                                    file: p["file"].as_str().unwrap_or("").to_string(),
                                    line: p["lines"][0].as_u64().unwrap_or(0) as u32,
                                    symbol_or_target: p["symbol"].as_str().unwrap_or("").to_string(),
                                    detail: rule.message.clone().unwrap_or_else(|| {
                                        format!(
                                            "Critical symbol {} failed require_real_test invariant (proof_status={st})",
                                            p["symbol"].as_str().unwrap_or("")
                                        )
                                    }),
                                });
                            }
                        }
                    }
                }
            }
            "max_fan_in" => {
                let scope_pat = rule.scope.as_deref().unwrap_or("**");
                let limit = rule.threshold.unwrap_or(40);
                let mut fan_in: FxHashMap<&str, usize> = FxHashMap::default();
                for c in &graph.calls {
                    if !test_set.contains(c.file.as_str()) {
                        *fan_in.entry(c.to_id.as_str()).or_insert(0) += 1;
                    }
                }
                for (sid, cnt) in fan_in {
                    if cnt > limit {
                        if let Some(&s) = sym_map.get(sid) {
                            if glob_matches(scope_pat, &s.file) && in_target(&s.file) {
                                violations.push(PolicyViolation {
                                    rule_id: rule.id.clone(),
                                    kind: rule.kind.clone(),
                                    severity: rule.severity.clone(),
                                    file: s.file.clone(),
                                    line: s.start_line,
                                    symbol_or_target: s.qualified_name.clone(),
                                    detail: format!(
                                        "Fan-in coupling exceeded on {}: {cnt} production callers > threshold {limit}",
                                        s.qualified_name
                                    ),
                                });
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let sev_rank = |s: &str| if s == "error" { 0u8 } else { 1 };
    violations.sort_by(|a, b| {
        sev_rank(&a.severity)
            .cmp(&sev_rank(&b.severity))
            .then_with(|| a.rule_id.cmp(&b.rule_id))
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
    });
    let errors_count = violations.iter().filter(|v| v.severity == "error").count();
    let warnings_count = violations.len() - errors_count;
    violations.truncate(40);

    PolicyReport {
        policy_file: Some(pf_path.to_string_lossy().to_string()),
        rules_evaluated: rules.len(),
        errors_count,
        warnings_count,
        violations,
    }
}
