use crate::cache::SrcproofCache;
use crate::datalog::find_import_cycles;
use crate::lang::{build_or_load_graph, try_open_fact_store};
use crate::pdg::{ProgramChopResult, UnifiedSliceResult, run_hrb_slice, run_program_chop};
use crate::snapshot::{assert_inside_root, git_diff_changed_files, git_diff_hunks, resolve_root, to_posix_rel};
use crate::types::{
    CacheStats, CallEdge, DiffHunk, ProjectGraph, SnapshotInfo, SymbolNode, is_likely_test_path,
};
use anyhow::Result;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use std::fs;
use std::path::Path;

pub struct DiffInventory {
    pub all_changed_files: Vec<String>,
    pub all_changed_symbols: Vec<SymbolNode>,
    pub hunks: Vec<DiffHunk>,
}

pub fn symbols_touched_by_hunks(graph: &ProjectGraph, hunks: &[DiffHunk]) -> Vec<SymbolNode> {
    let mut by_file: FxHashMap<&str, Vec<&DiffHunk>> = FxHashMap::default();
    for h in hunks {
        by_file.entry(h.file.as_str()).or_default().push(h);
    }
    let mut seen = FxHashSet::default();
    let mut out = Vec::new();
    for sym in &graph.symbols {
        if let Some(fh) = by_file.get(sym.file.as_str()) {
            if fh.iter().any(|h| h.start_line <= sym.end_line && h.end_line >= sym.start_line) {
                if seen.insert(sym.id.as_str()) {
                    out.push(sym.clone());
                }
            }
        }
    }
    out
}

pub fn compute_full_diff_inventory(
    root: &Path,
    graph: &ProjectGraph,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
) -> DiffInventory {
    let hunks = git_diff_hunks(root, base_ref, head_ref);
    let name_only = git_diff_changed_files(root, base_ref, head_ref);
    let mut files_set: FxHashSet<String> = name_only.into_iter().collect();
    for h in &hunks {
        files_set.insert(h.file.clone());
    }
    let mut all_changed_files: Vec<String> = files_set.into_iter().collect();
    all_changed_files.sort();
    let all_changed_symbols = symbols_touched_by_hunks(graph, &hunks);
    DiffInventory {
        all_changed_files,
        all_changed_symbols,
        hunks,
    }
}

pub fn query_snapshot_status(
    root_opt: Option<&str>,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    if let Some((store, fp, snapshot, t0)) = try_open_fact_store(&root, use_cache, cache_path) {
        if let Some(meta) = store.get_snapshot_meta(&fp) {
            return Ok(json!({
                "snapshot": snapshot,
                "languages": meta.languages,
                "adapters": meta.adapters,
                "stats": meta.stats,
                "cache": CacheStats {
                    enabled: true,
                    path: store.path,
                    snapshot_hit: true,
                    git_fast_path: true,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                }
            }));
        }
    }
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let stats = res.graph.compute_stats();
    Ok(json!({
        "snapshot": res.snapshot,
        "languages": res.graph.languages,
        "adapters": res.graph.adapters,
        "stats": stats,
        "cache": res.cache,
    }))
}

fn resolve_reexports_store(store: &SrcproofCache, fp: &str, start_file: &str, max_hops: usize) -> Vec<String> {
    let mut visited = FxHashSet::default();
    visited.insert(start_file.to_string());
    let mut targets = Vec::new();
    let mut frontier = vec![start_file.to_string()];
    for _ in 0..max_hops {
        if frontier.is_empty() { break; }
        let mut next = Vec::new();
        for f in frontier {
            for tf in store.query_imports_from_file(fp, &f) {
                if visited.insert(tf.clone()) {
                    targets.push(tf.clone());
                    next.push(tf);
                }
            }
        }
        frontier = next;
    }
    targets
}

fn read_call_line_snippet(
    root: &Path,
    file_cache: &mut FxHashMap<String, Vec<String>>,
    rel_file: &str,
    line_1based: u32,
) -> Option<String> {
    if line_1based == 0 {
        return None;
    }
    let lines = file_cache.entry(rel_file.to_string()).or_insert_with(|| {
        fs::read_to_string(root.join(rel_file))
            .map(|s| s.lines().map(|l| l.trim().to_string()).collect())
            .unwrap_or_default()
    });
    lines
        .get((line_1based - 1) as usize)
        .filter(|s| !s.is_empty())
        .map(|s| s.chars().take(120).collect())
}

pub fn query_symbol_context(
    root_opt: Option<&str>,
    symbol: &str,
    file: Option<&str>,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let max_items = max_items.clamp(5, 100);
    let rel_filter = match file {
        Some(f) if !f.trim().is_empty() => Some(to_posix_rel(&root, &assert_inside_root(&root, f)?)),
        _ => None,
    };

    // O(log N) SQLite Git Fast-Path!
    if let Some((store, fp, snapshot, t0)) = try_open_fact_store(&root, use_cache, cache_path) {
        let mut matches = store.query_symbols_by_name(&fp, symbol, rel_filter.as_deref());
        let mut via_reexport: Option<String> = None;
        if matches.is_empty() {
            if let Some(rf) = rel_filter.as_deref() {
                for tf in resolve_reexports_store(&store, &fp, rf, 3) {
                    let cand = store.query_symbols_by_name(&fp, symbol, Some(&tf));
                    if !cand.is_empty() {
                        matches.extend(cand);
                        via_reexport = Some(rf.to_string());
                    }
                }
            }
        }
        let matches_total = matches.len();
        let mut line_cache: FxHashMap<String, Vec<String>> = FxHashMap::default();
        let items: Vec<Value> = matches
            .iter()
            .take(10)
            .map(|sym| {
                let callers: Vec<Value> = store
                    .query_callers_of(&fp, &sym.id, max_items)
                    .into_iter()
                    .map(|e| {
                        let c = store.query_symbol_by_id(&fp, &e.from_id);
                        json!({
                            "symbol": c.as_ref().map(|x| x.qualified_name.as_str()).unwrap_or(&e.from_id),
                            "kind": c.as_ref().map(|x| x.kind.as_str()).unwrap_or("callable"),
                            "file": e.file,
                            "line": e.line,
                            "confidence": e.confidence,
                        })
                    })
                    .collect();
                let mut raw_callees = store.query_callees_of(&fp, &sym.id, max_items);
                raw_callees.sort_by_key(|e| (e.line, e.to_id.clone()));
                let callees: Vec<Value> = raw_callees
                    .into_iter()
                    .map(|e| {
                        let c = store.query_symbol_by_id(&fp, &e.to_id);
                        let call_expr = read_call_line_snippet(&root, &mut line_cache, &sym.file, e.line);
                        json!({
                            "symbol": c.as_ref().map(|x| x.qualified_name.as_str()).unwrap_or(&e.to_id),
                            "file": c.as_ref().map(|x| x.file.as_str()).unwrap_or(&e.file),
                            "line": e.line,
                            "confidence": e.confidence,
                            "callee_text": e.callee_text,
                            "call_expr": call_expr,
                        })
                    })
                    .collect();
                let direct_tests: Vec<Value> = callers
                    .iter()
                    .filter(|c| c.get("kind").and_then(|v| v.as_str()) == Some("test"))
                    .cloned()
                    .collect();
                let states: Vec<Value> = store
                    .query_states_for_callable(&fp, &sym.id)
                    .into_iter()
                    .map(|se| {
                        let st = store.query_symbol_by_id(&fp, &se.state_id);
                        json!({
                            "state": st.as_ref().map(|x| x.qualified_name.as_str()).unwrap_or(&se.state_id),
                            "access": se.access,
                            "line": se.line,
                        })
                    })
                    .collect();
                let mocks = store.query_mocks_for_symbol(&fp, &sym.id, &sym.file, sym.container.as_deref());
                let exec_bounds = store.query_exec_boundaries_for_callable(&fp, &sym.id);
                json!({
                    "id": sym.id,
                    "qualified_name": sym.qualified_name,
                    "kind": sym.kind,
                    "language": sym.language,
                    "file": sym.file,
                    "lines": [sym.start_line, sym.end_line],
                    "exported": sym.exported,
                    "signature": sym.signature,
                    "annotations": sym.annotations,
                    "guards": sym.guards,
                    "entrypoint": sym.entrypoint,
                    "direct_callers": callers,
                    "direct_callees": callees,
                    "state_accesses": states,
                    "direct_tests": direct_tests,
                    "mocks_affecting_symbol": mocks,
                    "execution_boundaries": exec_bounds,
                })
            })
            .collect();

        return Ok(json!({
            "snapshot": snapshot,
            "query": {
                "symbol": symbol,
                "file": rel_filter,
                "resolved_via_reexport_from": via_reexport,
            },
            "matches_total": matches_total,
            "matches": items,
            "truncated": matches_total > 10,
            "cache": CacheStats {
                enabled: true,
                path: store.path,
                snapshot_hit: true,
                git_fast_path: true,
                elapsed_ms: t0.elapsed().as_millis() as u64,
            }
        }));
    }

    // Cold path: build graph and persist, then answer directly!
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let sym_map: FxHashMap<&str, &SymbolNode> = res.graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let matches: Vec<&SymbolNode> = res
        .graph
        .symbols
        .iter()
        .filter(|s| {
            rel_filter.as_deref().map(|rf| s.file == rf).unwrap_or(true)
                && (s.id == symbol
                    || s.qualified_name == symbol
                    || s.name == symbol
                    || s.qualified_name.ends_with(&format!(".{symbol}")))
        })
        .collect();
    let matches_total = matches.len();
    let mut line_cache: FxHashMap<String, Vec<String>> = FxHashMap::default();
    let items: Vec<Value> = matches
        .into_iter()
        .take(10)
        .map(|sym| {
            let callers: Vec<Value> = res
                .graph
                .calls
                .iter()
                .filter(|c| c.to_id == sym.id)
                .take(max_items)
                .map(|e| {
                    let c = sym_map.get(e.from_id.as_str()).copied();
                    json!({
                        "symbol": c.map(|x| x.qualified_name.as_str()).unwrap_or(&e.from_id),
                        "kind": c.map(|x| x.kind.as_str()).unwrap_or("callable"),
                        "file": e.file,
                        "line": e.line,
                        "confidence": e.confidence,
                    })
                })
                .collect();
            let mut raw_callees: Vec<&CallEdge> = res
                .graph
                .calls
                .iter()
                .filter(|c| c.from_id == sym.id)
                .collect();
            raw_callees.sort_by_key(|e| (e.line, e.to_id.as_str()));
            let callees: Vec<Value> = raw_callees
                .into_iter()
                .take(max_items)
                .map(|e| {
                    let c = sym_map.get(e.to_id.as_str()).copied();
                    let call_expr = read_call_line_snippet(&root, &mut line_cache, &sym.file, e.line);
                    json!({
                        "symbol": c.map(|x| x.qualified_name.as_str()).unwrap_or(&e.to_id),
                        "file": c.map(|x| x.file.as_str()).unwrap_or(&e.file),
                        "line": e.line,
                        "confidence": e.confidence,
                        "callee_text": e.callee_text,
                        "call_expr": call_expr,
                    })
                })
                .collect();
            let direct_tests: Vec<Value> = callers
                .iter()
                .filter(|c| c.get("kind").and_then(|v| v.as_str()) == Some("test"))
                .cloned()
                .collect();
            let states: Vec<Value> = res
                .graph
                .state_edges
                .iter()
                .filter(|se| se.callable_id == sym.id)
                .take(30)
                .map(|se| {
                    let st = sym_map.get(se.state_id.as_str()).copied();
                    json!({
                        "state": st.map(|x| x.qualified_name.as_str()).unwrap_or(&se.state_id),
                        "access": se.access,
                        "line": se.line,
                    })
                })
                .collect();
            let mocks: Vec<_> = res
                .graph
                .mocks
                .iter()
                .filter(|m| {
                    m.target_symbol_id.as_deref() == Some(sym.id.as_str())
                        || m.target_file.as_deref() == Some(sym.file.as_str())
                        || (sym.container.as_deref() == Some(m.target_name.as_str()))
                })
                .cloned()
                .collect();
            let exec_bounds: Vec<_> = res
                .graph
                .exec_boundaries
                .iter()
                .filter(|eb| eb.callable_id == sym.id)
                .cloned()
                .collect();
            json!({
                "id": sym.id,
                "qualified_name": sym.qualified_name,
                "kind": sym.kind,
                "language": sym.language,
                "file": sym.file,
                "lines": [sym.start_line, sym.end_line],
                "exported": sym.exported,
                "signature": sym.signature,
                "annotations": sym.annotations,
                "guards": sym.guards,
                "entrypoint": sym.entrypoint,
                "direct_callers": callers,
                "direct_callees": callees,
                "state_accesses": states,
                "direct_tests": direct_tests,
                "mocks_affecting_symbol": mocks,
                "execution_boundaries": exec_bounds,
            })
        })
        .collect();

    Ok(json!({
        "snapshot": res.snapshot,
        "query": { "symbol": symbol, "file": rel_filter },
        "matches_total": matches_total,
        "matches": items,
        "truncated": matches_total > 10,
        "cache": res.cache,
    }))
}

pub fn compute_test_proof_in_memory(
    graph: &ProjectGraph,
    target_syms: &[&SymbolNode],
    max_depth: usize,
) -> Value {
    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let test_file_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let mut callers_of: FxHashMap<&str, Vec<&CallEdge>> = FxHashMap::default();
    for c in &graph.calls {
        callers_of.entry(c.to_id.as_str()).or_default().push(c);
    }
    let assertion_by_id: FxHashMap<&str, &str> = graph
        .test_assertions
        .iter()
        .map(|a| (a.test_id.as_str(), a.classification.as_str()))
        .collect();
    let mut test_importers: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for imp in &graph.imports {
        if test_file_set.contains(imp.from_file.as_str()) {
            let v = test_importers.entry(imp.to_file.as_str()).or_default();
            if !v.contains(&imp.from_file.as_str()) {
                v.push(imp.from_file.as_str());
            }
        }
    }

    let mut exact_cnt = 0usize;
    let mut http_cnt = 0usize;
    let mut poly_cnt = 0usize;
    let mut mocked_cnt = 0usize;
    let mut none_cnt = 0usize;

    let proofs: Vec<Value> = target_syms
        .iter()
        .take(120)
        .map(|target| {
            let mut mocked_files = FxHashSet::default();
            let mut mocked_out = Vec::new();
            for m in &graph.mocks {
                if m.target_symbol_id.as_deref() == Some(target.id.as_str())
                    || m.target_file.as_deref() == Some(target.file.as_str())
                    || (target.container.as_deref() == Some(m.target_name.as_str()))
                {
                    mocked_files.insert(m.test_file.as_str());
                    mocked_out.push(json!({
                        "test_file": m.test_file,
                        "mechanism": m.mechanism,
                        "line": m.line,
                        "target_name": m.target_name,
                    }));
                }
            }

            let mut direct_real: Vec<Value> = Vec::new();
            let mut trans_real: Vec<Value> = Vec::new();
            let mut all_confs: Vec<&str> = Vec::new();
            let mut all_asserts: Vec<Option<&str>> = Vec::new();

            let mut visited: FxHashSet<&str> = FxHashSet::default();
            visited.insert(target.id.as_str());
            let mut queue: Vec<(&str, usize, Vec<&str>, &str)> =
                vec![(target.id.as_str(), 0, vec![target.qualified_name.as_str()], "exact")];

            while !queue.is_empty() {
                let mut next = Vec::new();
                for (cur_id, hop, path, cur_conf) in queue {
                    if hop >= max_depth {
                        continue;
                    }
                    if let Some(edges) = callers_of.get(cur_id) {
                        for edge in edges {
                            if !visited.insert(edge.from_id.as_str()) {
                                continue;
                            }
                            let Some(&caller) = sym_map.get(edge.from_id.as_str()) else { continue };
                            let conf = if cur_conf == "polymorphic" || edge.confidence == "polymorphic" {
                                "polymorphic"
                            } else if cur_conf == "heuristic" || edge.confidence == "heuristic" {
                                "heuristic"
                            } else {
                                "exact"
                            };
                            if caller.kind == "test" {
                                if !mocked_files.contains(caller.file.as_str()) {
                                    let ak = assertion_by_id.get(caller.id.as_str()).copied();
                                    all_confs.push(conf);
                                    all_asserts.push(ak);
                                    if hop == 0 {
                                        direct_real.push(json!({
                                            "test": caller.qualified_name,
                                            "file": caller.file,
                                            "line": caller.start_line,
                                            "confidence": conf,
                                            "assertion_kind": ak,
                                        }));
                                    } else {
                                        let mut full_path = vec![caller.qualified_name.as_str()];
                                        full_path.extend(&path);
                                        trans_real.push(json!({
                                            "test": caller.qualified_name,
                                            "file": caller.file,
                                            "line": caller.start_line,
                                            "hop": hop + 1,
                                            "path": full_path,
                                            "confidence": conf,
                                            "assertion_kind": ak,
                                        }));
                                    }
                                }
                            } else {
                                let mut np = vec![caller.qualified_name.as_str()];
                                np.extend(&path);
                                next.push((caller.id.as_str(), hop + 1, np, conf));
                            }
                        }
                    }
                }
                queue = next;
            }

            let status = if all_confs.contains(&"exact") {
                exact_cnt += 1;
                "exact_real_path"
            } else if all_confs.contains(&"polymorphic") {
                poly_cnt += 1;
                "polymorphic_real_path_only"
            } else if all_confs.contains(&"heuristic") {
                http_cnt += 1;
                "http_route_test_match"
            } else if !mocked_out.is_empty() {
                mocked_cnt += 1;
                "only_mocked"
            } else {
                none_cnt += 1;
                "no_static_path_found"
            };

            let all_mock_verify = !all_asserts.is_empty()
                && all_asserts.iter().all(|a| *a == Some("mock_verify_only"));

            let prod_callers: Vec<Value> = callers_of
                .get(target.id.as_str())
                .map(|edges| {
                    edges
                        .iter()
                        .filter(|e| !test_file_set.contains(e.file.as_str()))
                        .take(15)
                        .map(|e| {
                            json!({
                                "caller": sym_map.get(e.from_id.as_str()).map(|s| s.qualified_name.as_str()).unwrap_or(&e.from_id),
                                "file": e.file,
                                "line": e.line,
                                "confidence": e.confidence,
                            })
                        })
                        .collect()
                })
                .unwrap_or_default();

            let mut obj = json!({
                "symbol": target.qualified_name,
                "symbol_id": target.id,
                "language": target.language,
                "file": target.file,
                "lines": [target.start_line, target.end_line],
                "proof_status": status,
                "direct_real_tests": direct_real.into_iter().take(15).collect::<Vec<_>>(),
                "transitive_real_tests": trans_real.into_iter().take(15).collect::<Vec<_>>(),
                "mocked_out_in_tests": mocked_out.into_iter().take(15).collect::<Vec<_>>(),
                "importing_test_files": test_importers.get(target.file.as_str()).cloned().unwrap_or_default(),
                "production_call_sites": prod_callers,
            });
            if all_mock_verify {
                obj["assertion_caution"] = json!("All statically reachable tests only call mock verify() without value assertions (mock_verify_only)");
            }
            obj
        })
        .collect();

    json!({
        "targets_checked": proofs.len(),
        "summary": {
            "exact_real_path": exact_cnt,
            "http_route_test_match": http_cnt,
            "polymorphic_real_path_only": poly_cnt,
            "only_mocked": mocked_cnt,
            "no_static_path_found": none_cnt,
        },
        "proofs": proofs,
    })
}

pub fn query_test_proof(
    root_opt: Option<&str>,
    symbols: Option<&[String]>,
    file: Option<&str>,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    max_depth: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let max_depth = max_depth.clamp(1, 8);
    let rel_filter = match file {
        Some(f) if !f.trim().is_empty() => Some(to_posix_rel(&root, &assert_inside_root(&root, f)?)),
        _ => None,
    };

    // O(log N) Fast-Path when symbols or file specified!
    if (symbols.map(|s| !s.is_empty()).unwrap_or(false) || rel_filter.is_some())
        && base_ref.is_none()
        && head_ref.is_none()
    {
        if let Some((store, fp, snapshot, t0)) = try_open_fact_store(&root, use_cache, cache_path) {
            let mut targets_map: FxHashMap<String, SymbolNode> = FxHashMap::default();
            if let Some(syms) = symbols {
                for q in syms {
                    for s in store.query_symbols_by_name(&fp, q, rel_filter.as_deref()) {
                        if s.kind == "callable" && (s.name == *q || s.qualified_name == *q || s.id == *q) {
                            targets_map.insert(s.id.clone(), s);
                        }
                    }
                }
            } else if let Some(rf) = rel_filter.as_deref() {
                for s in store.query_symbols_by_file(&fp, rf) {
                    if s.kind == "callable" {
                        targets_map.insert(s.id.clone(), s);
                    }
                }
            }
            let targets: Vec<SymbolNode> = targets_map.into_values().take(120).collect();
            let mut sym_memo: FxHashMap<String, Option<SymbolNode>> = FxHashMap::default();
            let mut exact_cnt = 0;
            let mut http_cnt = 0;
            let mut poly_cnt = 0;
            let mut mocked_cnt = 0;
            let mut none_cnt = 0;

            let proofs: Vec<Value> = targets
                .iter()
                .map(|target| {
                    let mocks = store.query_mocks_for_symbol(&fp, &target.id, &target.file, target.container.as_deref());
                    let mocked_files: FxHashSet<String> = mocks.iter().map(|m| m.test_file.clone()).collect();
                    let mocked_out: Vec<Value> = mocks
                        .iter()
                        .take(15)
                        .map(|m| json!({"test_file": m.test_file, "mechanism": m.mechanism, "line": m.line, "target_name": m.target_name}))
                        .collect();
                    let mut direct_real = Vec::new();
                    let mut trans_real = Vec::new();
                    let mut all_confs: Vec<&str> = Vec::new();
                    let mut all_asserts: Vec<Option<String>> = Vec::new();
                    let mut visited = FxHashSet::default();
                    visited.insert(target.id.clone());
                    let mut queue = vec![(target.id.clone(), 0usize, vec![target.qualified_name.clone()], "exact")];

                    while !queue.is_empty() {
                        let mut next = Vec::new();
                        for (cur_id, hop, path, cur_conf) in queue {
                            if hop >= max_depth { continue; }
                            for edge in store.query_callers_of(&fp, &cur_id, 150) {
                                if !visited.insert(edge.from_id.clone()) { continue; }
                                let caller_opt = sym_memo
                                    .entry(edge.from_id.clone())
                                    .or_insert_with(|| store.query_symbol_by_id(&fp, &edge.from_id))
                                    .clone();
                                let Some(caller) = caller_opt else { continue };
                                let conf = if cur_conf == "polymorphic" || edge.confidence == "polymorphic" {
                                    "polymorphic"
                                } else if cur_conf == "heuristic" || edge.confidence == "heuristic" {
                                    "heuristic"
                                } else {
                                    "exact"
                                };
                                if caller.kind == "test" {
                                    if !mocked_files.contains(&caller.file) {
                                        let ak = store
                                            .query_test_assertion_by_id(&fp, &caller.id)
                                            .map(|a| a.classification);
                                        all_confs.push(conf);
                                        all_asserts.push(ak.clone());
                                        if hop == 0 {
                                            direct_real.push(json!({"test": caller.qualified_name, "file": caller.file, "line": caller.start_line, "confidence": conf, "assertion_kind": ak}));
                                        } else {
                                            let mut fpth = vec![caller.qualified_name.clone()];
                                            fpth.extend(path.iter().cloned());
                                            trans_real.push(json!({"test": caller.qualified_name, "file": caller.file, "line": caller.start_line, "hop": hop + 1, "path": fpth, "confidence": conf, "assertion_kind": ak}));
                                        }
                                    }
                                } else {
                                    let mut np = vec![caller.qualified_name.clone()];
                                    np.extend(path.iter().cloned());
                                    next.push((caller.id, hop + 1, np, conf));
                                }
                            }
                        }
                        queue = next;
                    }

                    let status = if all_confs.contains(&"exact") {
                        exact_cnt += 1; "exact_real_path"
                    } else if all_confs.contains(&"polymorphic") {
                        poly_cnt += 1; "polymorphic_real_path_only"
                    } else if all_confs.contains(&"heuristic") {
                        http_cnt += 1; "http_route_test_match"
                    } else if !mocked_out.is_empty() {
                        mocked_cnt += 1; "only_mocked"
                    } else {
                        none_cnt += 1; "no_static_path_found"
                    };
                    let all_mv = !all_asserts.is_empty() && all_asserts.iter().all(|a| a.as_deref() == Some("mock_verify_only"));
                    let prod_callers: Vec<Value> = store
                        .query_callers_of(&fp, &target.id, 40)
                        .into_iter()
                        .filter(|e| !store.query_is_test_file(&fp, &e.file))
                        .take(15)
                        .map(|e| {
                            let cname = sym_memo
                                .entry(e.from_id.clone())
                                .or_insert_with(|| store.query_symbol_by_id(&fp, &e.from_id))
                                .as_ref()
                                .map(|s| s.qualified_name.clone())
                                .unwrap_or(e.from_id);
                            json!({"caller": cname, "file": e.file, "line": e.line, "confidence": e.confidence})
                        })
                        .collect();
                    let mut obj = json!({
                        "symbol": target.qualified_name,
                        "language": target.language,
                        "file": target.file,
                        "lines": [target.start_line, target.end_line],
                        "proof_status": status,
                        "direct_real_tests": direct_real.into_iter().take(15).collect::<Vec<_>>(),
                        "transitive_real_tests": trans_real.into_iter().take(15).collect::<Vec<_>>(),
                        "mocked_out_in_tests": mocked_out,
                        "importing_test_files": store.query_test_importers_of_file(&fp, &target.file),
                        "production_call_sites": prod_callers,
                    });
                    if all_mv {
                        obj["assertion_caution"] = json!("All statically reachable tests only call mock verify() without value assertions (mock_verify_only)");
                    }
                    obj
                })
                .collect();

            return Ok(json!({
                "snapshot": snapshot,
                "targets_checked": proofs.len(),
                "summary": {
                    "exact_real_path": exact_cnt,
                    "http_route_test_match": http_cnt,
                    "polymorphic_real_path_only": poly_cnt,
                    "only_mocked": mocked_cnt,
                    "no_static_path_found": none_cnt,
                },
                "proofs": proofs,
                "cache": CacheStats {
                    enabled: true,
                    path: store.path,
                    snapshot_hit: true,
                    git_fast_path: true,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                }
            }));
        }
    }

    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let test_set: FxHashSet<&str> = res.graph.test_files.iter().map(|s| s.as_str()).collect();
    let targets: Vec<&SymbolNode> = if let Some(syms) = symbols.filter(|s| !s.is_empty()) {
        let wanted: FxHashSet<&str> = syms.iter().map(|s| s.as_str()).collect();
        res.graph
            .symbols
            .iter()
            .filter(|s| {
                s.kind == "callable"
                    && rel_filter.as_deref().map(|rf| s.file == rf).unwrap_or(true)
                    && (wanted.contains(s.name.as_str())
                        || wanted.contains(s.qualified_name.as_str())
                        || wanted.contains(s.id.as_str()))
            })
            .collect()
    } else if let Some(rf) = rel_filter.as_deref() {
        res.graph
            .symbols
            .iter()
            .filter(|s| s.kind == "callable" && s.file == rf)
            .collect()
    } else {
        let hunks = git_diff_hunks(&root, base_ref, head_ref);
        let touched: FxHashSet<String> = symbols_touched_by_hunks(&res.graph, &hunks)
            .into_iter()
            .map(|s| s.id)
            .collect();
        res.graph
            .symbols
            .iter()
            .filter(|s| s.kind == "callable" && !test_set.contains(s.file.as_str()) && touched.contains(&s.id))
            .collect()
    };

    let mut out = compute_test_proof_in_memory(&res.graph, &targets, max_depth);
    out["snapshot"] = serde_json::to_value(res.snapshot)?;
    out["cache"] = serde_json::to_value(res.cache)?;
    Ok(out)
}

pub fn compute_arch_facts_in_memory(
    root: &Path,
    graph: &ProjectGraph,
    scope: Option<&str>,
    rules_file: Option<&str>,
    max_items: usize,
) -> Value {
    let prefix = scope.unwrap_or("").trim_end_matches('/');
    let in_scope = |f: &str| prefix.is_empty() || f.starts_with(prefix);

    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let scoped_files: Vec<&String> = graph.files.iter().filter(|f| in_scope(f)).collect();

    let mut file_edges: Vec<(String, String)> = Vec::new();
    let mut mod_edges: Vec<(String, String)> = Vec::new();
    let mut fan_in_total: FxHashMap<&str, usize> = FxHashMap::default();
    let mut fan_in_prod: FxHashMap<&str, usize> = FxHashMap::default();

    let module_of = |f: &str| -> String {
        let parts: Vec<&str> = f.split('/').collect();
        if parts.len() <= 2 {
            parts.first().copied().unwrap_or("<root>").to_string()
        } else {
            parts[..parts.len().saturating_sub(1).min(5)].join("/")
        }
    };

    for imp in &graph.imports {
        if !in_scope(&imp.from_file) && !in_scope(&imp.to_file) {
            continue;
        }
        file_edges.push((imp.from_file.clone(), imp.to_file.clone()));
        let mf = module_of(&imp.from_file);
        let mt = module_of(&imp.to_file);
        if mf != mt {
            mod_edges.push((mf, mt));
        }
        *fan_in_total.entry(imp.to_file.as_str()).or_insert(0) += 1;
        if !test_set.contains(imp.from_file.as_str()) {
            *fan_in_prod.entry(imp.to_file.as_str()).or_insert(0) += 1;
        }
    }

    let file_cycles = find_import_cycles(&file_edges);
    let module_cycles = find_import_cycles(&mod_edges);

    let mut hotspots: Vec<Value> = fan_in_total
        .iter()
        .map(|(&f, &tot)| {
            json!({
                "file": f,
                "imported_by_files": tot,
                "imported_by_prod_files": fan_in_prod.get(f).copied().unwrap_or(0),
            })
        })
        .collect();
    hotspots.sort_by(|a, b| {
        b["imported_by_prod_files"]
            .as_u64()
            .cmp(&a["imported_by_prod_files"].as_u64())
            .then_with(|| b["imported_by_files"].as_u64().cmp(&a["imported_by_files"].as_u64()))
    });
    hotspots.truncate(max_items);

    let entrypoints: Vec<Value> = graph
        .symbols
        .iter()
        .filter(|s| in_scope(&s.file) && s.entrypoint.is_some())
        .take(max_items)
        .map(|s| json!({"symbol": s.qualified_name, "file": s.file, "line": s.start_line, "entrypoint": s.entrypoint, "guards": s.guards}))
        .collect();

    let guarded: Vec<Value> = graph
        .symbols
        .iter()
        .filter(|s| in_scope(&s.file) && s.kind == "callable" && !s.guards.is_empty())
        .take(max_items)
        .map(|s| json!({"symbol": s.qualified_name, "file": s.file, "line": s.start_line, "guards": s.guards}))
        .collect();

    // Optional `.srcproof.json` layer boundary rules
    let mut violations: Vec<Value> = Vec::new();
    let rpath = rules_file
        .map(|r| root.join(r))
        .unwrap_or_else(|| root.join(".srcproof.json"));
    if let Ok(raw) = fs::read_to_string(&rpath) {
        if let Ok(cfg) = serde_json::from_str::<Value>(&raw) {
            if let Some(rules) = cfg.get("forbidden_imports").and_then(|v| v.as_array()) {
                for r in rules {
                    let from_p = r.get("from").and_then(|v| v.as_str()).unwrap_or("");
                    let to_p = r.get("to").and_then(|v| v.as_str()).unwrap_or("");
                    let name = r.get("rule").and_then(|v| v.as_str()).unwrap_or("forbidden_import");
                    if from_p.is_empty() || to_p.is_empty() { continue; }
                    for imp in &graph.imports {
                        if imp.from_file.contains(from_p) && imp.to_file.contains(to_p) {
                            violations.push(json!({
                                "rule": name,
                                "from_file": imp.from_file,
                                "to_file": imp.to_file,
                                "line": imp.line,
                            }));
                        }
                    }
                }
            }
        }
    }

    let policy = crate::policy::evaluate_architectural_policy(root, graph, rules_file, None);

    json!({
        "scope": if prefix.is_empty() { "<all>" } else { prefix },
        "languages": graph.languages,
        "summary": {
            "scoped_files": scoped_files.len(),
            "entrypoints": entrypoints.len(),
            "guarded_callables": guarded.len(),
            "file_cycles": file_cycles.len(),
            "module_cycles": module_cycles.len(),
            "boundary_violations": violations.len(),
            "policy_rules_evaluated": policy.rules_evaluated,
            "policy_errors": policy.errors_count,
            "policy_warnings": policy.warnings_count,
            "security_filter_rules": graph.security_rules.len(),
        },
        "hotspots": hotspots,
        "entrypoints": entrypoints,
        "guarded_callables": guarded,
        "security_rules": graph.security_rules.iter().take(25).collect::<Vec<_>>(),
        "file_cycles": file_cycles.into_iter().take(max_items).collect::<Vec<_>>(),
        "module_cycles": module_cycles.into_iter().take(max_items).collect::<Vec<_>>(),
        "boundary_violations": violations.into_iter().take(max_items).collect::<Vec<_>>(),
        "policy": policy,
    })
}

pub fn query_arch_facts(
    root_opt: Option<&str>,
    scope: Option<&str>,
    rules_file: Option<&str>,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let mut out = compute_arch_facts_in_memory(&root, &res.graph, scope, rules_file, max_items.clamp(5, 100));
    out["snapshot"] = serde_json::to_value(res.snapshot)?;
    out["cache"] = serde_json::to_value(res.cache)?;
    Ok(out)
}

pub fn compute_diff_impact_in_memory(
    _root: &Path,
    snapshot: &SnapshotInfo,
    graph: &ProjectGraph,
    inv: &DiffInventory,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    depth: usize,
    max_items: usize,
) -> Value {
    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let mut callers_of: FxHashMap<&str, Vec<&CallEdge>> = FxHashMap::default();
    let mut callees_of: FxHashMap<&str, Vec<&CallEdge>> = FxHashMap::default();
    for c in &graph.calls {
        callers_of.entry(c.to_id.as_str()).or_default().push(c);
        callees_of.entry(c.from_id.as_str()).or_default().push(c);
    }

    let start_ids: Vec<&str> = inv
        .all_changed_symbols
        .iter()
        .filter(|s| s.kind == "callable")
        .map(|s| s.id.as_str())
        .collect();

    let mut trans_callers: Vec<Value> = Vec::new();
    let mut visited: FxHashSet<&str> = start_ids.iter().copied().collect();
    let mut frontier: Vec<(&str, usize)> = start_ids.iter().map(|&id| (id, 0)).collect();
    while !frontier.is_empty() && trans_callers.len() < max_items {
        let mut next = Vec::new();
        for (cid, hop) in frontier {
            if hop >= depth { continue; }
            if let Some(edges) = callers_of.get(cid) {
                for e in edges {
                    if !visited.insert(e.from_id.as_str()) { continue; }
                    let Some(&sym) = sym_map.get(e.from_id.as_str()) else { continue };
                    trans_callers.push(json!({
                        "symbol": sym.qualified_name,
                        "file": sym.file,
                        "line": e.line,
                        "hop": hop + 1,
                        "confidence": e.confidence,
                        "entrypoint": sym.entrypoint,
                        "guards": sym.guards,
                    }));
                    next.push((sym.id.as_str(), hop + 1));
                    if trans_callers.len() >= max_items { break; }
                }
            }
        }
        frontier = next;
    }

    let changed_file_set: FxHashSet<&str> = inv.all_changed_files.iter().map(|s| s.as_str()).collect();
    let unresolved: Vec<Value> = graph
        .unresolved_calls
        .iter()
        .filter(|u| changed_file_set.contains(u.file.as_str()))
        .take(30)
        .map(|u| json!({"file": u.file, "line": u.line, "callee_text": u.callee_text, "reason": u.reason}))
        .collect();

    let affected_entrypoints: Vec<Value> = inv
        .all_changed_symbols
        .iter()
        .filter(|s| s.entrypoint.is_some())
        .take(max_items)
        .map(|s| json!({"symbol": s.qualified_name, "file": s.file, "line": s.start_line, "entrypoint": s.entrypoint}))
        .collect();

    let _ = callees_of;
    json!({
        "snapshot": snapshot,
        "diff_range": {
            "base_ref": base_ref.unwrap_or("HEAD"),
            "head_ref": head_ref.unwrap_or("<working-tree>"),
        },
        "changed_files_total": inv.all_changed_files.len(),
        "changed_files": inv.all_changed_files.iter().take(max_items).collect::<Vec<_>>(),
        "changed_symbols": inv.all_changed_symbols.iter().take(max_items).map(|s| json!({"symbol": s.qualified_name, "file": s.file, "line": s.start_line, "kind": s.kind})).collect::<Vec<_>>(),
        "affected_entrypoints": affected_entrypoints,
        "transitive_callers": trans_callers,
        "unresolved_in_changed_files": unresolved,
    })
}

pub fn query_diff_impact(
    root_opt: Option<&str>,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    depth: usize,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let inv = compute_full_diff_inventory(&root, &res.graph, base_ref, head_ref);
    let mut out = compute_diff_impact_in_memory(
        &root,
        &res.snapshot,
        &res.graph,
        &inv,
        base_ref,
        head_ref,
        depth.clamp(1, 5),
        max_items.clamp(5, 200),
    );
    out["cache"] = serde_json::to_value(res.cache)?;
    Ok(out)
}

pub fn query_slice(
    root_opt: Option<&str>,
    file: &str,
    line: Option<u32>,
    lines: Option<&[u32]>,
    symbol: Option<&str>,
    direction: &str,
    depth: usize,
    max_lines: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<(SnapshotInfo, UnifiedSliceResult, CacheStats)> {
    let root = resolve_root(root_opt)?;
    let abs = assert_inside_root(&root, file)?;
    let rel = to_posix_rel(&root, &abs);
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let slice = run_hrb_slice(&root, &res.graph, &rel, line, lines, symbol, direction, depth, max_lines)?;
    Ok((res.snapshot, slice, res.cache))
}

pub fn query_chop(
    root_opt: Option<&str>,
    source_file: Option<&str>,
    source_symbol: Option<&str>,
    source_line: Option<u32>,
    sink_file: Option<&str>,
    sink_symbol: Option<&str>,
    sink_line: Option<u32>,
    max_depth: usize,
    max_lines: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<(SnapshotInfo, ProgramChopResult, CacheStats)> {
    let root = resolve_root(root_opt)?;
    let src_rel = match source_file {
        Some(f) if !f.trim().is_empty() => Some(to_posix_rel(&root, &assert_inside_root(&root, f)?)),
        _ => None,
    };
    let sink_rel = match sink_file {
        Some(f) if !f.trim().is_empty() => Some(to_posix_rel(&root, &assert_inside_root(&root, f)?)),
        _ => None,
    };
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let chop = run_program_chop(
        &root,
        &res.graph,
        src_rel.as_deref(),
        source_symbol,
        source_line,
        sink_rel.as_deref(),
        sink_symbol,
        sink_line,
        max_depth,
        max_lines,
    )?;
    Ok((res.snapshot, chop, res.cache))
}

pub fn compute_merge_overlap_in_memory(
    root: &Path,
    snapshot: &SnapshotInfo,
    graph: &ProjectGraph,
    base_ref: &str,
    ref_a: &str,
    ref_b: &str,
) -> Value {
    let inv_a = compute_full_diff_inventory(root, graph, Some(base_ref), Some(ref_a));
    let inv_b = compute_full_diff_inventory(root, graph, Some(base_ref), Some(ref_b));
    let files_a: FxHashSet<&str> = inv_a.all_changed_files.iter().map(|s| s.as_str()).collect();
    let files_b: FxHashSet<&str> = inv_b.all_changed_files.iter().map(|s| s.as_str()).collect();
    let same_files: Vec<String> = files_a.intersection(&files_b).map(|s| (*s).to_string()).collect();

    let ids_a: FxHashSet<&str> = inv_a.all_changed_symbols.iter().map(|s| s.id.as_str()).collect();
    let ids_b: FxHashSet<&str> = inv_b.all_changed_symbols.iter().map(|s| s.id.as_str()).collect();
    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();

    let shared_syms: Vec<Value> = ids_a
        .intersection(&ids_b)
        .filter_map(|id| sym_map.get(id).map(|s| json!({"symbol": s.qualified_name, "file": s.file, "line": s.start_line})))
        .collect();

    let mut cross_calls = Vec::new();
    for e in &graph.calls {
        if ids_a.contains(e.from_id.as_str()) && ids_b.contains(e.to_id.as_str()) {
            cross_calls.push(json!({
                "direction": "A_calls_B",
                "from": sym_map.get(e.from_id.as_str()).map(|s| s.qualified_name.as_str()).unwrap_or(&e.from_id),
                "to": sym_map.get(e.to_id.as_str()).map(|s| s.qualified_name.as_str()).unwrap_or(&e.to_id),
                "file": e.file,
                "line": e.line,
            }));
        } else if ids_b.contains(e.from_id.as_str()) && ids_a.contains(e.to_id.as_str()) {
            cross_calls.push(json!({
                "direction": "B_calls_A",
                "from": sym_map.get(e.from_id.as_str()).map(|s| s.qualified_name.as_str()).unwrap_or(&e.from_id),
                "to": sym_map.get(e.to_id.as_str()).map(|s| s.qualified_name.as_str()).unwrap_or(&e.to_id),
                "file": e.file,
                "line": e.line,
            }));
        }
    }

    let mut st_a: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    let mut st_b: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for se in &graph.state_edges {
        if ids_a.contains(se.callable_id.as_str()) {
            st_a.entry(se.state_id.as_str()).or_default().push(se.access.as_str());
        }
        if ids_b.contains(se.callable_id.as_str()) {
            st_b.entry(se.state_id.as_str()).or_default().push(se.access.as_str());
        }
    }
    let mut shared_state = Vec::new();
    for (sid, aa) in &st_a {
        if let Some(ab) = st_b.get(sid) {
            shared_state.push(json!({
                "state": sym_map.get(sid).map(|s| s.qualified_name.as_str()).unwrap_or(sid),
                "file": sym_map.get(sid).map(|s| s.file.as_str()).unwrap_or(""),
                "branch_a_access": aa,
                "branch_b_access": ab,
            }));
        }
    }

    let _ = is_likely_test_path;
    json!({
        "snapshot": snapshot,
        "refs": { "base_ref": base_ref, "ref_a": ref_a, "ref_b": ref_b },
        "same_file_overlaps": same_files,
        "shared_symbol_overlaps": shared_syms,
        "cross_branch_calls": cross_calls.into_iter().take(30).collect::<Vec<_>>(),
        "shared_state_overlaps": shared_state,
    })
}

pub fn query_merge_overlap(
    root_opt: Option<&str>,
    base_ref: &str,
    ref_a: &str,
    ref_b: &str,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let mut out = compute_merge_overlap_in_memory(&root, &res.snapshot, &res.graph, base_ref, ref_a, ref_b);
    out["cache"] = serde_json::to_value(res.cache)?;
    Ok(out)
}
