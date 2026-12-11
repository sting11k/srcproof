use crate::lang::build_or_load_graph;
use crate::read::estimate_tokens_bytes;
use crate::snapshot::{assert_inside_root, resolve_root};
use crate::types::{IndexedSymbolEntry, ProjectGraph, SymbolNode, is_likely_test_path};
use anyhow::Result;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

fn normalize_ident(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// Optimal String Alignment (restricted Damerau-Levenshtein) distance with early-exit max_dist.
fn damerau_levenshtein_bounded(a: &str, b: &str, max_dist: usize) -> Option<usize> {
    let aa: Vec<u8> = a.bytes().collect();
    let bb: Vec<u8> = b.bytes().collect();
    let n = aa.len();
    let m = bb.len();
    if n.abs_diff(m) > max_dist {
        return None;
    }
    if n == 0 {
        return Some(m);
    }
    if m == 0 {
        return Some(n);
    }
    let mut prev2 = vec![0usize; m + 1];
    let mut prev1: Vec<usize> = (0..=m).collect();
    let mut curr = vec![0usize; m + 1];

    for i in 1..=n {
        curr[0] = i;
        let mut row_min = i;
        for j in 1..=m {
            let cost = usize::from(aa[i - 1] != bb[j - 1]);
            let mut val = (prev1[j] + 1)
                .min(curr[j - 1] + 1)
                .min(prev1[j - 1] + cost);
            if i > 1 && j > 1 && aa[i - 1] == bb[j - 2] && aa[i - 2] == bb[j - 1] {
                val = val.min(prev2[j - 2] + 1);
            }
            curr[j] = val;
            if val < row_min {
                row_min = val;
            }
        }
        if row_min > max_dist {
            return None;
        }
        std::mem::swap(&mut prev2, &mut prev1);
        std::mem::swap(&mut prev1, &mut curr);
    }
    if prev1[m] <= max_dist {
        Some(prev1[m])
    } else {
        None
    }
}

fn scope_matches(file: &str, scope: Option<&str>) -> bool {
    match scope {
        None => true,
        Some(sc) => {
            let s = sc.trim().trim_matches('/');
            if s.is_empty() || s == "." {
                true
            } else {
                file == s || file.starts_with(&format!("{s}/"))
            }
        }
    }
}

fn dir_group_key(file: &str, scope: Option<&str>, depth: usize) -> String {
    let trimmed = if let Some(sc) = scope {
        let s = sc.trim().trim_matches('/');
        if !s.is_empty() && s != "." {
            file.strip_prefix(&format!("{s}/")).unwrap_or(file)
        } else {
            file
        }
    } else {
        file
    };
    let parts: Vec<&str> = trimmed.split('/').collect();
    if parts.len() <= 1 {
        return ".".to_string();
    }
    let dir_parts = &parts[..parts.len() - 1];
    let take_n = depth.min(dir_parts.len());
    dir_parts[..take_n].join("/")
}

fn matches_role(sym: &SymbolNode, role: Option<&str>) -> bool {
    let Some(r) = role.map(|x| x.trim().to_ascii_lowercase()) else {
        return true;
    };
    if r.is_empty() {
        return true;
    }
    match r.as_str() {
        "callable" | "type" | "state" | "test" => sym.kind == r,
        "route" | "entrypoint" | "endpoint" => sym.entrypoint.is_some(),
        "controller" => {
            sym.entrypoint.is_some()
                || sym.file.to_ascii_lowercase().contains("controller")
                || sym.qualified_name.to_ascii_lowercase().contains("controller")
                || sym.annotations.iter().any(|a| a.contains("Controller"))
        }
        "service" => {
            sym.file.to_ascii_lowercase().contains("service")
                || sym.qualified_name.to_ascii_lowercase().contains("service")
                || sym.annotations.iter().any(|a| a.contains("Service"))
        }
        "repo" | "repository" => {
            sym.file.to_ascii_lowercase().contains("repository")
                || sym.qualified_name.to_ascii_lowercase().contains("repository")
                || sym.annotations.iter().any(|a| a.contains("Repository"))
        }
        "entity" | "model" => {
            sym.file.to_ascii_lowercase().contains("entity")
                || sym.annotations.iter().any(|a| a.contains("Entity") || a.contains("Table"))
        }
        _ => sym.kind.to_ascii_lowercase() == r,
    }
}

fn run_overview(
    root: &Path,
    graph: &ProjectGraph,
    scope: Option<&str>,
    depth: usize,
    max_items: usize,
) -> Value {
    let scoped_files: Vec<&String> = graph
        .files
        .iter()
        .filter(|f| scope_matches(f, scope))
        .collect();

    // Fast parallel stat() without reading contents
    let file_sizes: FxHashMap<&str, u64> = scoped_files
        .par_iter()
        .map(|rel| {
            let bytes = fs::metadata(root.join(rel)).map(|m| m.len()).unwrap_or(0);
            (rel.as_str(), bytes)
        })
        .collect();

    // Compute per-file fan-in (incoming prod callers)
    let sym_to_file: FxHashMap<&str, &str> = graph
        .symbols
        .iter()
        .map(|s| (s.id.as_str(), s.file.as_str()))
        .collect();
    let mut file_fan_in: FxHashMap<&str, usize> = FxHashMap::default();
    for c in &graph.calls {
        if let (Some(&from_f), Some(&to_f)) = (
            sym_to_file.get(c.from_id.as_str()),
            sym_to_file.get(c.to_id.as_str()),
        ) {
            if from_f != to_f && !is_likely_test_path(from_f) {
                *file_fan_in.entry(to_f).or_insert(0) += 1;
            }
        }
    }

    #[derive(Default)]
    struct GroupAgg {
        files: usize,
        test_files: usize,
        bytes: u64,
        callables: usize,
        types: usize,
        entrypoints: usize,
        fan_in: usize,
    }

    let mut groups: BTreeMap<String, GroupAgg> = BTreeMap::new();
    let mut total_bytes = 0u64;
    for f in &scoped_files {
        let bytes = *file_sizes.get(f.as_str()).unwrap_or(&0);
        total_bytes += bytes;
        let key = dir_group_key(f, scope, depth);
        let g = groups.entry(key).or_default();
        g.files += 1;
        if is_likely_test_path(f) {
            g.test_files += 1;
        }
        g.bytes += bytes;
        g.fan_in += *file_fan_in.get(f.as_str()).unwrap_or(&0);
    }

    for sym in &graph.symbols {
        if !scope_matches(&sym.file, scope) {
            continue;
        }
        let key = dir_group_key(&sym.file, scope, depth);
        if let Some(g) = groups.get_mut(&key) {
            match sym.kind.as_str() {
                "callable" => g.callables += 1,
                "type" => g.types += 1,
                _ => {}
            }
            if sym.entrypoint.is_some() {
                g.entrypoints += 1;
            }
        }
    }

    // Inter-group dependency links
    let mut group_edges: FxHashMap<(String, String), usize> = FxHashMap::default();
    for imp in &graph.imports {
        if scope_matches(&imp.from_file, scope) && scope_matches(&imp.to_file, scope) {
            let a = dir_group_key(&imp.from_file, scope, depth);
            let b = dir_group_key(&imp.to_file, scope, depth);
            if a != b {
                *group_edges.entry((a, b)).or_insert(0) += 1;
            }
        }
    }
    let mut sorted_edges: Vec<((String, String), usize)> = group_edges.into_iter().collect();
    sorted_edges.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let mut dir_rows: Vec<(String, GroupAgg)> = groups.into_iter().collect();
    dir_rows.sort_by(|a, b| b.1.bytes.cmp(&a.1.bytes).then_with(|| a.0.cmp(&b.0)));
    let total_groups = dir_rows.len();

    let directories: Vec<Value> = dir_rows
        .into_iter()
        .take(max_items)
        .map(|(dir, g)| {
            json!({
                "dir": dir,
                "files": g.files,
                "test_files": g.test_files,
                "estimated_tokens": estimate_tokens_bytes(g.bytes),
                "callables": g.callables,
                "types": g.types,
                "entrypoints": g.entrypoints,
                "prod_fan_in": g.fan_in,
            })
        })
        .collect();

    // Top hotspot files in scope
    let mut hot_files: Vec<(&str, usize, usize)> = scoped_files
        .iter()
        .filter(|f| !is_likely_test_path(f))
        .map(|f| {
            let fi = *file_fan_in.get(f.as_str()).unwrap_or(&0);
            let toks = estimate_tokens_bytes(*file_sizes.get(f.as_str()).unwrap_or(&0));
            (f.as_str(), fi, toks)
        })
        .filter(|(_, fi, _)| *fi > 0)
        .collect();
    hot_files.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.2.cmp(&a.2)));

    let hotspot_files: Vec<Value> = hot_files
        .iter()
        .take(10)
        .map(|(f, fi, toks)| {
            json!({
                "file": f,
                "prod_fan_in": fi,
                "estimated_tokens": toks,
            })
        })
        .collect();

    let group_dependencies: Vec<Value> = sorted_edges
        .into_iter()
        .take(12)
        .map(|((from, to), count)| json!({ "from": from, "to": to, "imports": count }))
        .collect();

    let mut next_actions = Vec::new();
    if let Some((top_f, _, _)) = hot_files.first() {
        next_actions.push(format!("srcproof_read targets=[\"{top_f}\"] mode=\"outline\""));
    }
    if let Some(first_dir) = directories.first().and_then(|d| d["dir"].as_str()) {
        if first_dir != "." {
            let next_scope = match scope {
                Some(sc) if !sc.trim().is_empty() => format!("{}/{}", sc.trim_matches('/'), first_dir),
                _ => first_dir.to_string(),
            };
            next_actions.push(format!(
                "srcproof_explore mode=\"overview\" scope=\"{next_scope}\" depth=2"
            ));
        }
    }

    json!({
        "mode": "overview",
        "scope": scope.unwrap_or("."),
        "depth": depth,
        "summary": {
            "files": scoped_files.len(),
            "estimated_tokens": estimate_tokens_bytes(total_bytes),
            "directories_total": total_groups,
        },
        "directories": directories,
        "hotspot_files": hotspot_files,
        "group_dependencies": group_dependencies,
        "confidence": "indexed graph + filesystem byte sizes (token ~= bytes/4)",
        "caveat": "Token estimates cover indexed source files only (respecting .gitignore); adjust scope/depth to drill in.",
        "next_actions": next_actions,
    })
}

fn get_or_build_search_index(graph: &ProjectGraph) -> &[IndexedSymbolEntry] {
    graph.search_index.get_or_init(|| {
        let mut fan_in: FxHashMap<&str, usize> = FxHashMap::default();
        for c in &graph.calls {
            *fan_in.entry(c.to_id.as_str()).or_insert(0) += 1;
        }
        graph
            .symbols
            .iter()
            .enumerate()
            .map(|(sym_idx, sym)| IndexedSymbolEntry {
                sym_idx,
                name_lower: sym.name.to_ascii_lowercase(),
                qn_lower: sym.qualified_name.to_ascii_lowercase(),
                name_norm: normalize_ident(&sym.name),
                qn_norm: normalize_ident(&sym.qualified_name),
                route_lower: sym
                    .entrypoint
                    .as_ref()
                    .and_then(|e| e.route.as_deref())
                    .map(|r| r.to_ascii_lowercase()),
                fan_in: *fan_in.get(sym.id.as_str()).unwrap_or(&0),
                is_test: is_likely_test_path(&sym.file),
            })
            .collect()
    })
}

fn run_find(
    graph: &ProjectGraph,
    query: &str,
    scope: Option<&str>,
    role: Option<&str>,
    max_items: usize,
) -> Value {
    let q = query.trim();
    let ql = q.to_ascii_lowercase();
    let q_norm = normalize_ident(q);
    let q_dot = format!(".{ql}");
    let index = get_or_build_search_index(graph);

    // Zero-allocation scan over pre-normalized in-memory symbol index!
    let mut sym_hits: Vec<(u8, usize, bool, &SymbolNode)> = Vec::new();
    for entry in index {
        let sym = &graph.symbols[entry.sym_idx];
        if !scope_matches(&sym.file, scope) || !matches_role(sym, role) {
            continue;
        }
        let tier: Option<u8> = if sym.name == q || sym.qualified_name == q {
            Some(0)
        } else if entry.name_lower == ql
            || entry.qn_lower == ql
            || entry.route_lower.as_deref() == Some(ql.as_str())
        {
            Some(1)
        } else if !q_norm.is_empty() && (entry.name_norm == q_norm || entry.qn_norm == q_norm) {
            Some(2)
        } else if entry.name_lower.starts_with(&ql)
            || entry.qn_lower.ends_with(&q_dot)
            || entry.route_lower.as_deref().map(|r| r.contains(&ql)).unwrap_or(false)
        {
            Some(3)
        } else if entry.name_lower.contains(&ql)
            || entry.qn_lower.contains(&ql)
            || (!q_norm.is_empty() && q_norm.len() >= 4 && entry.qn_norm.contains(&q_norm))
        {
            Some(4)
        } else {
            None
        };

        if let Some(t) = tier {
            sym_hits.push((t, entry.fan_in, entry.is_test, sym));
        }
    }

    sym_hits.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.2.cmp(&b.2))
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.3.qualified_name.cmp(&b.3.qualified_name))
    });

    // Matching files
    let file_hits: Vec<&String> = if role.is_none() {
        let mut fh: Vec<&String> = graph
            .files
            .iter()
            .filter(|f| scope_matches(f, scope))
            .filter(|f| {
                let fl = f.to_ascii_lowercase();
                fl.contains(&ql) || (!q_norm.is_empty() && q_norm.len() >= 4 && normalize_ident(f).contains(&q_norm))
            })
            .collect();
        fh.sort_by_key(|f| (is_likely_test_path(f), f.len()));
        fh
    } else {
        Vec::new()
    };

    // Typo-tolerant + Cross-convention "Did you mean" when direct hits are sparse
    let mut did_you_mean: Vec<Value> = Vec::new();
    if sym_hits.len() < 3 && q_norm.len() >= 3 {
        let max_dist = if q_norm.len() <= 5 { 1 } else if q_norm.len() <= 10 { 2 } else { 3 };
        let existing_ids: FxHashSet<&str> = sym_hits.iter().map(|(_, _, _, s)| s.id.as_str()).collect();
        let mut fuzzy: Vec<(usize, usize, &SymbolNode)> = Vec::new();
        for entry in index {
            let sym = &graph.symbols[entry.sym_idx];
            if entry.name_norm.is_empty()
                || existing_ids.contains(sym.id.as_str())
                || !scope_matches(&sym.file, scope)
                || !matches_role(sym, role)
            {
                continue;
            }
            if let Some(d) = damerau_levenshtein_bounded(&q_norm, &entry.name_norm, max_dist) {
                fuzzy.push((d, entry.fan_in, sym));
            }
        }
        fuzzy.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| a.2.qualified_name.cmp(&b.2.qualified_name))
        });
        let mut seen_qn = FxHashSet::default();
        for (dist, _, s) in fuzzy {
            if seen_qn.insert(s.qualified_name.as_str()) {
                did_you_mean.push(json!({
                    "qualified_name": s.qualified_name,
                    "kind": s.kind,
                    "file": s.file,
                    "line": s.start_line,
                    "edit_distance": dist,
                }));
                if did_you_mean.len() >= 6 {
                    break;
                }
            }
        }
    }

    let symbols_total = sym_hits.len();
    let symbols: Vec<Value> = sym_hits
        .iter()
        .take(max_items)
        .map(|(tier, fi, _, s)| {
            json!({
                "qualified_name": s.qualified_name,
                "name": s.name,
                "kind": s.kind,
                "file": s.file,
                "lines": [s.start_line, s.end_line],
                "callers": fi,
                "match_tier": match tier {
                    0 => "exact",
                    1 => "case_insensitive",
                    2 => "cross_convention",
                    3 => "prefix_or_route",
                    _ => "substring",
                },
                "guards": s.guards,
                "entrypoint": s.entrypoint,
                "signature": s.signature,
            })
        })
        .collect();

    let files_sample: Vec<&str> = file_hits.iter().take(12).map(|s| s.as_str()).collect();
    let mut next_actions = Vec::new();
    if let Some((_, _, _, first)) = sym_hits.first() {
        next_actions.push(format!(
            "srcproof_read targets=[\"{}:{}\"] flow_map=true",
            first.file, first.qualified_name
        ));
        next_actions.push(format!(
            "srcproof_symbol_context symbol=\"{}\" file=\"{}\"",
            first.qualified_name, first.file
        ));
    } else if let Some(sug) = did_you_mean.first() {
        if let (Some(f), Some(qn)) = (sug["file"].as_str(), sug["qualified_name"].as_str()) {
            next_actions.push(format!("srcproof_read targets=[\"{f}:{qn}\"] flow_map=true"));
        }
    }

    json!({
        "mode": "find",
        "query": q,
        "scope": scope.unwrap_or("."),
        "role": role,
        "symbols_total": symbols_total,
        "symbols": symbols,
        "files_total": file_hits.len(),
        "files": files_sample,
        "did_you_mean": did_you_mean,
        "confidence": "indexed AST/Oxc/bytecode symbol & route table",
        "caveat": "Matches indexed symbols, HTTP routes, and source filenames; use grep for raw log strings or config values.",
        "next_actions": next_actions,
    })
}

fn run_access(
    root: &Path,
    graph: &ProjectGraph,
    query: &str,
    scope: Option<&str>,
    max_items: usize,
) -> Value {
    let q = query.trim();
    let ql = q.to_ascii_lowercase();
    let q_norm = normalize_ident(q);
    let sym_map: FxHashMap<&str, &SymbolNode> =
        graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();

    // 1. Graph-level StateEdge hits (exact ORM/shared-state reads & writes)
    let mut state_hits: Vec<Value> = Vec::new();
    for se in &graph.state_edges {
        if !scope_matches(&se.file, scope) {
            continue;
        }
        let st = sym_map.get(se.state_id.as_str()).copied();
        let st_name = st.map(|x| x.qualified_name.as_str()).unwrap_or(&se.state_id);
        let st_short = st.map(|x| x.name.as_str()).unwrap_or(st_name);
        if st_short.to_ascii_lowercase() == ql
            || st_name.to_ascii_lowercase().contains(&ql)
            || (!q_norm.is_empty() && normalize_ident(st_short) == q_norm)
        {
            let owner = sym_map
                .get(se.callable_id.as_str())
                .map(|x| x.qualified_name.as_str())
                .unwrap_or(&se.callable_id);
            state_hits.push(json!({
                "source": "state_graph",
                "state": st_name,
                "access": se.access,
                "owner": owner,
                "file": se.file,
                "line": se.line,
                "confidence": se.confidence,
            }));
        }
    }

    // 2. Parallel source-level member/accessor scan (`.field`, `->field`, `getField(`, `setField(`, `isField(`)
    let mut cap_first = String::new();
    for (i, ch) in q.chars().enumerate() {
        if i == 0 {
            cap_first.extend(ch.to_uppercase());
        } else {
            cap_first.push(ch);
        }
    }
    let dot_pat = format!(".{q}");
    let arrow_pat = format!("->{q}");
    let getter_pat = format!(".get{cap_first}(");
    let setter_pat = format!(".set{cap_first}(");
    let is_pat = format!(".is{cap_first}(");

    // Pre-index symbols by file for fast owner lookup
    let mut syms_by_file: FxHashMap<&str, Vec<&SymbolNode>> = FxHashMap::default();
    for s in &graph.symbols {
        if s.kind == "callable" || s.kind == "test" {
            syms_by_file.entry(s.file.as_str()).or_default().push(s);
        }
    }

    let scoped_files: Vec<&String> = graph
        .files
        .iter()
        .filter(|f| scope_matches(f, scope))
        .collect();

    let mut member_hits: Vec<Value> = scoped_files
        .par_iter()
        .flat_map_iter(|rel| {
            let Ok(abs) = assert_inside_root(root, rel) else {
                return Vec::new();
            };
            let Ok(meta) = fs::metadata(&abs) else {
                return Vec::new();
            };
            if meta.len() > 512 * 1024 {
                return Vec::new();
            }
            let Ok(text) = fs::read_to_string(&abs) else {
                return Vec::new();
            };
            // Fast whole-file precheck before line scanning
            if !text.contains(&dot_pat)
                && !text.contains(&arrow_pat)
                && !text.contains(&getter_pat)
                && !text.contains(&setter_pat)
                && !text.contains(&is_pat)
            {
                return Vec::new();
            }
            let file_syms = syms_by_file.get(rel.as_str());
            let mut local_hits = Vec::new();
            for (idx, line) in text.lines().enumerate() {
                let trimmed = line.trim();
                let upper = trimmed.to_ascii_uppercase();
                if trimmed.starts_with("//")
                    || trimmed.starts_with('*')
                    || trimmed.starts_with("import ")
                    || trimmed.starts_with('"')
                    || upper.starts_with("SELECT ")
                    || upper.starts_with("WHERE ")
                    || upper.starts_with("AND ")
                    || upper.starts_with("OR ")
                    || upper.starts_with("JOIN ")
                    || upper.starts_with("LEFT JOIN ")
                    || upper.starts_with("INNER JOIN ")
                    || upper.starts_with("FROM ")
                    || upper.starts_with("ORDER BY ")
                    || upper.starts_with("GROUP BY ")
                {
                    continue;
                }
                let access_kind = if has_ident_after(trimmed, &setter_pat) {
                    Some("write_setter")
                } else if has_ident_after(trimmed, &getter_pat) || has_ident_after(trimmed, &is_pat) {
                    Some("read_getter")
                } else if let Some(pos) = find_member_ident(trimmed, &dot_pat)
                    .or_else(|| find_member_ident(trimmed, &arrow_pat))
                {
                    let after = trimmed[pos..].trim_start();
                    if after.starts_with('=') && !after.starts_with("==") {
                        Some("write_field")
                    } else if after.starts_with("+=") || after.starts_with("-=") || after.starts_with("++") || after.starts_with("--") {
                        Some("mutate_field")
                    } else if after.starts_with('(') {
                        Some("member_call")
                    } else {
                        Some("read_field")
                    }
                } else {
                    None
                };

                if let Some(kind) = access_kind {
                    let lineno = (idx + 1) as u32;
                    let owner = file_syms.and_then(|fs| {
                        fs.iter()
                            .filter(|s| s.start_line <= lineno && s.end_line >= lineno)
                            .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
                            .map(|s| s.qualified_name.as_str())
                    });
                    local_hits.push(json!({
                        "source": "member_scan",
                        "access": kind,
                        "owner": owner.unwrap_or("<top-level>"),
                        "file": rel,
                        "line": lineno,
                        "code": trimmed.chars().take(120).collect::<String>(),
                    }));
                    if local_hits.len() >= 8 {
                        break;
                    }
                }
            }
            local_hits
        })
        .collect();

    // Prioritize writes first, then prod files before tests
    member_hits.sort_by(|a, b| {
        let aw = a["access"].as_str().unwrap_or("").starts_with("write")
            || a["access"].as_str().unwrap_or("").starts_with("mutate");
        let bw = b["access"].as_str().unwrap_or("").starts_with("write")
            || b["access"].as_str().unwrap_or("").starts_with("mutate");
        let at = is_likely_test_path(a["file"].as_str().unwrap_or(""));
        let bt = is_likely_test_path(b["file"].as_str().unwrap_or(""));
        bw.cmp(&aw)
            .then_with(|| at.cmp(&bt))
            .then_with(|| a["file"].as_str().cmp(&b["file"].as_str()))
            .then_with(|| a["line"].as_u64().cmp(&b["line"].as_u64()))
    });

    let total_member = member_hits.len();
    let total_state = state_hits.len();
    state_hits.truncate(max_items);
    member_hits.truncate(max_items);

    let mut next_actions = Vec::new();
    if let Some(first) = member_hits.first() {
        if let (Some(f), Some(ln)) = (first["file"].as_str(), first["line"].as_u64()) {
            next_actions.push(format!("srcproof_slice file=\"{f}\" line={ln} direction=\"both\""));
            next_actions.push(format!("srcproof_read targets=[\"{f}:{ln}\"]"));
        }
    }

    json!({
        "mode": "access",
        "query": q,
        "scope": scope.unwrap_or("."),
        "state_graph_hits_total": total_state,
        "state_graph_hits": state_hits,
        "member_access_hits_total": total_member,
        "member_access_hits": member_hits,
        "confidence": "indexed StateEdge graph + lexical member/accessor owner attribution",
        "caveat": "Member scan is lexical with owner attribution (not type-resolved); verify receiver types on ambiguous field names.",
        "next_actions": next_actions,
    })
}

fn has_ident_after(line: &str, pat: &str) -> bool {
    line.contains(pat)
}

/// Finds `pat` (e.g. `.status`) where the character immediately after `pat` is NOT an identifier char.
/// Returns byte offset immediately after `pat`.
fn find_member_ident(line: &str, pat: &str) -> Option<usize> {
    let mut start = 0usize;
    while let Some(rel) = line[start..].find(pat) {
        let after = start + rel + pat.len();
        let next_ok = line[after..]
            .chars()
            .next()
            .map(|c| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(true);
        if next_ok {
            return Some(after);
        }
        start = after;
    }
    None
}

pub fn query_explore(
    root_opt: Option<&str>,
    mode_opt: Option<&str>,
    query_opt: Option<&str>,
    scope_opt: Option<&str>,
    role_opt: Option<&str>,
    depth: usize,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let depth = depth.clamp(1, 5);
    let max_items = max_items.clamp(5, 100);
    let q = query_opt.map(str::trim).filter(|s| !s.is_empty());

    let effective_mode = match mode_opt.map(|s| s.trim().to_ascii_lowercase()).as_deref() {
        Some("overview") => "overview",
        Some("find") => "find",
        Some("access") => "access",
        _ => {
            if q.is_some() {
                "find"
            } else {
                "overview"
            }
        }
    };

    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let mut out = match effective_mode {
        "overview" => run_overview(&root, &res.graph, scope_opt, depth, max_items),
        "access" => {
            let query = q.ok_or_else(|| anyhow::anyhow!("srcproof_explore mode='access' requires 'query' (field/member/state name)"))?;
            run_access(&root, &res.graph, query, scope_opt, max_items)
        }
        _ => {
            let query = q.ok_or_else(|| anyhow::anyhow!("srcproof_explore mode='find' requires 'query' (or omit query for mode='overview')"))?;
            run_find(&res.graph, query, scope_opt, role_opt, max_items)
        }
    };
    out["snapshot"] = serde_json::to_value(res.snapshot)?;
    out["cache"] = serde_json::to_value(res.cache)?;
    Ok(out)
}
