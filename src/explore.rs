use crate::lang::build_or_load_graph;
use crate::read::estimate_tokens_bytes;
use crate::semble::{SembleHit, SembleQueryOutput, query_semble_related, query_semble_search, semble_available};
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

    let mut semantic_hint: Option<&'static str> = None;
    if sym_hits.is_empty() && file_hits.is_empty() && q.split_whitespace().count() >= 2 && semble_available() {
        semantic_hint = Some(
            "No exact symbol match; semble is installed — retry with mode='semantic' or mode='hybrid' for grounded natural-language search.",
        );
        next_actions.push(format!("srcproof_explore mode=\"semantic\" query=\"{q}\""));
    }

    let mut resp = json!({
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
        "caveat": "Matches indexed symbols, HTTP routes, and source filenames; use mode='semantic' or 'hybrid' for conceptual queries.",
        "next_actions": next_actions,
    });
    if let Some(h) = semantic_hint {
        resp["hint"] = json!(h);
    }
    resp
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

struct GraphGrounder<'a> {
    syms_by_file: FxHashMap<&'a str, Vec<&'a SymbolNode>>,
    prod_callers: FxHashMap<&'a str, usize>,
    test_callers: FxHashMap<&'a str, usize>,
    callees: FxHashMap<&'a str, usize>,
    boundaries_by_sym: FxHashMap<&'a str, Vec<&'a str>>,
}

impl<'a> GraphGrounder<'a> {
    fn new(graph: &'a ProjectGraph) -> Self {
        let mut syms_by_file: FxHashMap<&'a str, Vec<&'a SymbolNode>> = FxHashMap::default();
        let mut sym_to_file: FxHashMap<&'a str, &'a str> = FxHashMap::default();
        for s in &graph.symbols {
            syms_by_file.entry(s.file.as_str()).or_default().push(s);
            sym_to_file.insert(s.id.as_str(), s.file.as_str());
        }
        let mut prod_callers: FxHashMap<&'a str, usize> = FxHashMap::default();
        let mut test_callers: FxHashMap<&'a str, usize> = FxHashMap::default();
        let mut callees: FxHashMap<&'a str, usize> = FxHashMap::default();
        for c in &graph.calls {
            *callees.entry(c.from_id.as_str()).or_insert(0) += 1;
            let caller_is_test = sym_to_file
                .get(c.from_id.as_str())
                .map(|f| is_likely_test_path(f))
                .unwrap_or(false);
            if caller_is_test {
                *test_callers.entry(c.to_id.as_str()).or_insert(0) += 1;
            } else {
                *prod_callers.entry(c.to_id.as_str()).or_insert(0) += 1;
            }
        }
        let mut boundaries_by_sym: FxHashMap<&'a str, Vec<&'a str>> = FxHashMap::default();
        for b in &graph.exec_boundaries {
            let v = boundaries_by_sym.entry(b.callable_id.as_str()).or_default();
            if !v.contains(&b.kind.as_str()) {
                v.push(b.kind.as_str());
            }
        }
        Self {
            syms_by_file,
            prod_callers,
            test_callers,
            callees,
            boundaries_by_sym,
        }
    }

    fn resolve_enclosing(&self, file: &str, start_line: u32, end_line: u32) -> Option<&'a SymbolNode> {
        let syms = self.syms_by_file.get(file)?;
        // 1. Prefer smallest callable/test strictly enclosing the span
        if let Some(best) = syms
            .iter()
            .copied()
            .filter(|s| matches!(s.kind.as_str(), "callable" | "test"))
            .filter(|s| s.start_line <= start_line && s.end_line >= end_line)
            .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
        {
            return Some(best);
        }
        // 2. Else callable/test with maximum line overlap
        if let Some(best) = syms
            .iter()
            .copied()
            .filter(|s| matches!(s.kind.as_str(), "callable" | "test"))
            .filter(|s| s.start_line <= end_line && s.end_line >= start_line)
            .max_by_key(|s| {
                let ov_start = s.start_line.max(start_line);
                let ov_end = s.end_line.min(end_line);
                let overlap = ov_end.saturating_sub(ov_start) + 1;
                let inv_span = u32::MAX - s.end_line.saturating_sub(s.start_line);
                (overlap, inv_span)
            })
        {
            return Some(best);
        }
        // 3. Fallback to enclosing/overlapping type or state
        syms.iter()
            .copied()
            .filter(|s| s.start_line <= end_line && s.end_line >= start_line)
            .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
    }
}

fn estimate_span_tokens(
    root: &Path,
    file_cache: &mut FxHashMap<String, Vec<String>>,
    rel_file: &str,
    start_line: u32,
    end_line: u32,
) -> usize {
    if !file_cache.contains_key(rel_file) {
        let lines = assert_inside_root(root, rel_file)
            .ok()
            .and_then(|abs| fs::read_to_string(abs).ok())
            .map(|txt| txt.lines().map(ToString::to_string).collect::<Vec<_>>())
            .unwrap_or_default();
        file_cache.insert(rel_file.to_string(), lines);
    }
    let Some(lines) = file_cache.get(rel_file) else {
        return ((end_line.saturating_sub(start_line) + 1) as usize) * 10;
    };
    if lines.is_empty() {
        return ((end_line.saturating_sub(start_line) + 1) as usize) * 10;
    }
    let s = (start_line.max(1) as usize).saturating_sub(1).min(lines.len());
    let e = (end_line.max(start_line) as usize).min(lines.len());
    let bytes: u64 = lines[s..e].iter().map(|l| (l.len() + 1) as u64).sum();
    estimate_tokens_bytes(bytes)
}

fn infer_unindexed_role(file: &str) -> &'static str {
    let lower = file.to_ascii_lowercase();
    if lower.ends_with(".md") || lower.ends_with(".mdx") || lower.ends_with(".rst") || lower.ends_with(".txt") {
        "docs"
    } else if lower.ends_with(".yml")
        || lower.ends_with(".yaml")
        || lower.ends_with(".toml")
        || lower.ends_with(".json")
        || lower.ends_with(".xml")
        || lower.ends_with(".properties")
        || lower.ends_with(".env")
    {
        "config"
    } else if is_likely_test_path(file) {
        "test"
    } else {
        "file"
    }
}

fn has_tx_annotation(sym: &SymbolNode) -> bool {
    sym.annotations
        .iter()
        .any(|a| a.to_ascii_lowercase().contains("transactional"))
}

struct GroundedEntry<'a> {
    key: String,
    symbol: Option<&'a SymbolNode>,
    file: String,
    start_line: u32,
    end_line: u32,
    matched_spans: Vec<[u32; 2]>,
    chunk_hits: usize,
    semble_score: f64,
    rank_score: f64,
    source: &'static str, // "semantic" | "structural" | "both"
    structural_rank: Option<usize>,
    semantic_rank: Option<usize>,
    match_tier: Option<&'static str>,
}

fn build_grounded_value(
    root: &Path,
    grounder: &GraphGrounder<'_>,
    file_cache: &mut FxHashMap<String, Vec<String>>,
    e: &GroundedEntry<'_>,
) -> Value {
    let est_tokens = estimate_span_tokens(root, file_cache, &e.file, e.start_line, e.end_line);
    let is_test = is_likely_test_path(&e.file);
    if let Some(sym) = e.symbol {
        let prod_callers = *grounder.prod_callers.get(sym.id.as_str()).unwrap_or(&0);
        let test_callers = *grounder.test_callers.get(sym.id.as_str()).unwrap_or(&0);
        let callees = *grounder.callees.get(sym.id.as_str()).unwrap_or(&0);
        let boundaries = grounder
            .boundaries_by_sym
            .get(sym.id.as_str())
            .cloned()
            .unwrap_or_default();
        let has_tx = has_tx_annotation(sym);
        let read_target = format!("{}:{}", sym.file, sym.qualified_name);
        json!({
            "source": e.source,
            "grounded": true,
            "qualified_name": sym.qualified_name,
            "name": sym.name,
            "kind": sym.kind,
            "file": sym.file,
            "lines": [sym.start_line, sym.end_line],
            "matched_spans": e.matched_spans,
            "chunk_hits": e.chunk_hits,
            "estimated_tokens": est_tokens,
            "is_test": is_test,
            "has_tx": has_tx,
            "guards": sym.guards,
            "guard_count": sym.guards.len(),
            "entrypoint": sym.entrypoint,
            "prod_callers": prod_callers,
            "test_callers": test_callers,
            "callees": callees,
            "boundaries": boundaries,
            "signature": sym.signature,
            "semble_score": (e.semble_score * 10000.0).round() / 10000.0,
            "rank_score": (e.rank_score * 10000.0).round() / 10000.0,
            "structural_rank": e.structural_rank,
            "semantic_rank": e.semantic_rank,
            "match_tier": e.match_tier,
            "read_target": read_target,
        })
    } else {
        let kind = infer_unindexed_role(&e.file);
        let read_target = format!("{}:{}-{}", e.file, e.start_line, e.end_line);
        json!({
            "source": e.source,
            "grounded": false,
            "qualified_name": format!("{}:L{}-{}", e.file, e.start_line, e.end_line),
            "name": e.file.rsplit('/').next().unwrap_or(&e.file),
            "kind": kind,
            "file": e.file,
            "lines": [e.start_line, e.end_line],
            "matched_spans": e.matched_spans,
            "chunk_hits": e.chunk_hits,
            "estimated_tokens": est_tokens,
            "is_test": is_test,
            "has_tx": false,
            "guards": [],
            "guard_count": 0,
            "entrypoint": Value::Null,
            "prod_callers": 0,
            "test_callers": 0,
            "callees": 0,
            "boundaries": [],
            "signature": Value::Null,
            "semble_score": (e.semble_score * 10000.0).round() / 10000.0,
            "rank_score": (e.rank_score * 10000.0).round() / 10000.0,
            "structural_rank": e.structural_rank,
            "semantic_rank": e.semantic_rank,
            "match_tier": e.match_tier,
            "read_target": read_target,
        })
    }
}

fn detect_parity_alerts(grounded_hits: &[Value], is_related: bool) -> (Vec<String>, Option<(String, String)>) {
    let mut alerts = Vec::new();
    let mut guarded_eps: Vec<(String, String)> = Vec::new();
    let mut unguarded_eps: Vec<(String, String)> = Vec::new();
    let mut tx_svcs: Vec<String> = Vec::new();
    let mut non_tx_svcs: Vec<String> = Vec::new();

    for h in grounded_hits {
        if h["is_test"].as_bool().unwrap_or(false) {
            continue;
        }
        let target = h["read_target"].as_str().unwrap_or("").to_string();
        let qn = h["qualified_name"].as_str().unwrap_or("").to_string();
        if let Some(ep) = h["entrypoint"].as_object() {
            let m = ep.get("method").and_then(|v| v.as_str()).unwrap_or("EP");
            let r = ep.get("route").and_then(|v| v.as_str()).unwrap_or("");
            let label = format!("{qn} [{m} {r}]");
            if h["guard_count"].as_u64().unwrap_or(0) > 0 {
                guarded_eps.push((label, target));
            } else {
                unguarded_eps.push((label, target));
            }
        } else if is_related && h["kind"].as_str() == Some("callable") {
            let f_low = h["file"].as_str().unwrap_or("").to_ascii_lowercase();
            let l0 = h["lines"][0].as_u64().unwrap_or(0);
            let l1 = h["lines"][1].as_u64().unwrap_or(0);
            let short_name = h["name"].as_str().unwrap_or("");
            // Exclude 1-line interface declarations and constructors from @Transactional parity checks
            let is_concrete_service_method = (f_low.contains("serviceimpl") || f_low.contains("service/impl/"))
                && l1 > l0
                && short_name != "constructor"
                && !qn.ends_with(".constructor");
            if is_concrete_service_method {
                if h["has_tx"].as_bool().unwrap_or(false) {
                    tx_svcs.push(qn);
                } else {
                    non_tx_svcs.push(qn);
                }
            }
        }
    }

    let mut compare_pair: Option<(String, String)> = None;
    if !guarded_eps.is_empty() && !unguarded_eps.is_empty() {
        let unguarded_labels: Vec<&str> = unguarded_eps.iter().take(3).map(|(l, _)| l.as_str()).collect();
        alerts.push(format!(
            "GUARD_ASYMMETRY: {} guarded endpoint(s) vs {} unguarded ({})",
            guarded_eps.len(),
            unguarded_eps.len(),
            unguarded_labels.join(", "),
        ));
        compare_pair = Some((guarded_eps[0].1.clone(), unguarded_eps[0].1.clone()));
    }
    if is_related && !tx_svcs.is_empty() && !non_tx_svcs.is_empty() {
        let non_tx_sample: Vec<&str> = non_tx_svcs.iter().take(3).map(String::as_str).collect();
        alerts.push(format!(
            "TX_ASYMMETRY: {} @Transactional service method(s) vs {} without @Transactional ({})",
            tx_svcs.len(),
            non_tx_svcs.len(),
            non_tx_sample.join(", "),
        ));
    }
    (alerts, compare_pair)
}

fn ground_semble_hits<'a>(
    graph: &'a ProjectGraph,
    grounder: &GraphGrounder<'a>,
    raw_hits: &[SembleHit],
    scope: Option<&str>,
    role: Option<&str>,
) -> Vec<GroundedEntry<'a>> {
    let want_tests = role
        .map(|r| r.trim().eq_ignore_ascii_case("test"))
        .unwrap_or(false);
    let mut by_key: FxHashMap<String, usize> = FxHashMap::default();
    let mut entries: Vec<GroundedEntry<'a>> = Vec::new();
    let mut sem_rank = 0usize;

    let _ = graph; // kept for symmetry/clarity
    for h in raw_hits {
        if !scope_matches(&h.file_path, scope) {
            continue;
        }
        let sym = grounder.resolve_enclosing(&h.file_path, h.start_line, h.end_line);
        if let Some(s) = sym {
            if !matches_role(s, role) {
                continue;
            }
        } else if let Some(r) = role.map(|x| x.trim().to_ascii_lowercase()) {
            let inferred = infer_unindexed_role(&h.file_path);
            if !r.is_empty() && inferred != r {
                continue;
            }
        }

        sem_rank += 1;
        let key = match sym {
            Some(s) => s.id.clone(),
            None => format!("chunk:{}:{}-{}", h.file_path, h.start_line, h.end_line),
        };
        if let Some(&idx) = by_key.get(&key) {
            let existing = &mut entries[idx];
            existing.chunk_hits += 1;
            let span = [h.start_line, h.end_line];
            if !existing.matched_spans.contains(&span) {
                existing.matched_spans.push(span);
            }
            if h.score > existing.semble_score {
                existing.semble_score = h.score;
            }
            continue;
        }

        let is_test = is_likely_test_path(&h.file_path);
        let prod_callers = sym
            .and_then(|s| grounder.prod_callers.get(s.id.as_str()).copied())
            .unwrap_or(0);
        let prod_factor = if want_tests {
            1.0
        } else if is_test {
            0.65
        } else {
            1.15
        };
        let fan_factor = 1.0 + 0.03 * ((prod_callers as f64) + 1.0).ln();
        let rank_score = h.score * prod_factor * fan_factor;

        let (start_line, end_line) = match sym {
            Some(s) => (s.start_line, s.end_line),
            None => (h.start_line, h.end_line),
        };
        by_key.insert(key.clone(), entries.len());
        entries.push(GroundedEntry {
            key,
            symbol: sym,
            file: h.file_path.clone(),
            start_line,
            end_line,
            matched_spans: vec![[h.start_line, h.end_line]],
            chunk_hits: 1,
            semble_score: h.score,
            rank_score,
            source: "semantic",
            structural_rank: None,
            semantic_rank: Some(sem_rank),
            match_tier: None,
        });
    }

    entries.sort_by(|a, b| {
        b.rank_score
            .partial_cmp(&a.rank_score)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.start_line.cmp(&b.start_line))
    });
    entries
}

fn run_semantic(
    root: &Path,
    graph: &ProjectGraph,
    query_label: &str,
    is_related: bool,
    scope: Option<&str>,
    role: Option<&str>,
    content: Option<&str>,
    max_items: usize,
    semble_res: Result<SembleQueryOutput>,
) -> Value {
    match semble_res {
        Err(err) => {
            let mut next_actions = Vec::new();
            if !is_related && !query_label.is_empty() {
                next_actions.push(format!("srcproof_explore mode=\"find\" query=\"{query_label}\""));
            }
            json!({
                "mode": "semantic",
                "query": query_label,
                "related_mode": is_related,
                "scope": scope.unwrap_or("."),
                "role": role,
                "content": content.unwrap_or("code"),
                "semble_available": semble_available(),
                "backend": "unavailable",
                "error": err.to_string(),
                "raw_hits_total": 0,
                "grounded_hits_total": 0,
                "grounded_hits": [],
                "parity_alerts": [],
                "hint": "Install semble (`uv tool install 'semble[mcp]'`) or set SRCPROOF_SEMBLE_BIN, or use mode='find' for structural search.",
                "next_actions": next_actions,
            })
        }
        Ok(out) => {
            let raw_total = out.hits.len();
            let grounder = GraphGrounder::new(graph);
            let mut entries = ground_semble_hits(graph, &grounder, &out.hits, scope, role);
            let grounded_total = entries.len();
            entries.truncate(max_items);

            let mut file_cache = FxHashMap::default();
            let grounded_hits: Vec<Value> = entries
                .iter()
                .map(|e| build_grounded_value(root, &grounder, &mut file_cache, e))
                .collect();

            let (parity_alerts, compare_pair) = detect_parity_alerts(&grounded_hits, is_related);
            let mut next_actions = Vec::new();
            if let Some((a, b)) = compare_pair {
                next_actions.push(format!(
                    "srcproof_read targets=[\"{a}\", \"{b}\"] mode=\"compare\""
                ));
            }
            let top_targets: Vec<String> = grounded_hits
                .iter()
                .take(2)
                .filter_map(|h| h["read_target"].as_str().map(ToString::to_string))
                .collect();
            if !top_targets.is_empty() {
                let joined = top_targets
                    .iter()
                    .map(|t| format!("\"{t}\""))
                    .collect::<Vec<_>>()
                    .join(", ");
                next_actions.push(format!(
                    "srcproof_read targets=[{joined}] flow_map=true budget_tokens=1500"
                ));
            }

            json!({
                "mode": "semantic",
                "query": query_label,
                "related_mode": is_related,
                "scope": scope.unwrap_or("."),
                "role": role,
                "content": content.unwrap_or("code"),
                "semble_available": true,
                "backend": out.transport,
                "semble_elapsed_ms": out.elapsed_ms,
                "raw_hits_total": raw_total,
                "grounded_hits_total": grounded_total,
                "grounded_hits": grounded_hits,
                "parity_alerts": parity_alerts,
                "confidence": "neural+Shimmer semantic retrieval (semble) grounded into indexed AST/call-graph/guards/tx",
                "caveat": "Semantic scores are discovery hints, not proof; inspect top targets with srcproof_read / srcproof_slice / srcproof_gate.",
                "next_actions": next_actions,
            })
        }
    }
}

fn run_hybrid(
    root: &Path,
    graph: &ProjectGraph,
    query: &str,
    scope: Option<&str>,
    role: Option<&str>,
    content: Option<&str>,
    max_items: usize,
    semble_res: Result<SembleQueryOutput>,
) -> Value {
    let q = query.trim();
    let ql = q.to_ascii_lowercase();
    let q_norm = normalize_ident(q);
    let q_dot = format!(".{ql}");
    let index = get_or_build_search_index(graph);
    let grounder = GraphGrounder::new(graph);

    // 1. Structural search (same tiers as run_find)
    let mut struct_hits: Vec<(u8, usize, bool, &SymbolNode)> = Vec::new();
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
            struct_hits.push((t, entry.fan_in, entry.is_test, sym));
        }
    }
    struct_hits.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.2.cmp(&b.2))
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.3.qualified_name.cmp(&b.3.qualified_name))
    });

    // 2. Grounded semantic hits (optional — graceful fallback if semble missing)
    let (backend, semble_elapsed_ms, sem_entries, sem_error, sem_ok) = match semble_res {
        Ok(out) => {
            let entries = ground_semble_hits(graph, &grounder, &out.hits, scope, role);
            (out.transport, Some(out.elapsed_ms), entries, None, true)
        }
        Err(err) => ("structural-fallback", None, Vec::new(), Some(err.to_string()), false),
    };

    // 3. Reciprocal Rank Fusion (k = 60.0)
    const RRF_K: f64 = 60.0;
    let mut fused: Vec<GroundedEntry<'_>> = Vec::new();
    let mut by_key: FxHashMap<String, usize> = FxHashMap::default();

    for (rank0, (tier, _, _, sym)) in struct_hits.iter().take(max_items * 2).enumerate() {
        let rank1 = rank0 + 1;
        let exact_boost = if *tier <= 1 { 1.25 } else { 1.0 };
        let rrf = exact_boost / (RRF_K + rank1 as f64);
        let tier_label = match tier {
            0 => "exact",
            1 => "case_insensitive",
            2 => "cross_convention",
            3 => "prefix_or_route",
            _ => "substring",
        };
        let key = sym.id.clone();
        by_key.insert(key.clone(), fused.len());
        fused.push(GroundedEntry {
            key,
            symbol: Some(sym),
            file: sym.file.clone(),
            start_line: sym.start_line,
            end_line: sym.end_line,
            matched_spans: vec![[sym.start_line, sym.end_line]],
            chunk_hits: 0,
            semble_score: 0.0,
            rank_score: rrf,
            source: "structural",
            structural_rank: Some(rank1),
            semantic_rank: None,
            match_tier: Some(tier_label),
        });
    }

    for (rank0, sem) in sem_entries.into_iter().enumerate() {
        let rank1 = rank0 + 1;
        let rrf = 1.0 / (RRF_K + rank1 as f64);
        if let Some(&idx) = by_key.get(&sem.key) {
            let existing = &mut fused[idx];
            existing.source = "both";
            existing.semantic_rank = Some(rank1);
            existing.semble_score = sem.semble_score;
            existing.chunk_hits = sem.chunk_hits;
            existing.matched_spans = sem.matched_spans;
            existing.rank_score += rrf;
        } else {
            by_key.insert(sem.key.clone(), fused.len());
            fused.push(GroundedEntry {
                rank_score: rrf,
                semantic_rank: Some(rank1),
                ..sem
            });
        }
    }

    fused.sort_by(|a, b| {
        b.rank_score
            .partial_cmp(&a.rank_score)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.start_line.cmp(&b.start_line))
    });

    let total_fused = fused.len();
    let both_count = fused.iter().filter(|e| e.source == "both").count();
    let structural_only = fused.iter().filter(|e| e.source == "structural").count();
    let semantic_only = fused.iter().filter(|e| e.source == "semantic").count();
    fused.truncate(max_items);

    let mut file_cache = FxHashMap::default();
    let grounded_hits: Vec<Value> = fused
        .iter()
        .map(|e| build_grounded_value(root, &grounder, &mut file_cache, e))
        .collect();

    let (parity_alerts, compare_pair) = detect_parity_alerts(&grounded_hits, false);
    let mut next_actions = Vec::new();
    if let Some((a, b)) = compare_pair {
        next_actions.push(format!(
            "srcproof_read targets=[\"{a}\", \"{b}\"] mode=\"compare\""
        ));
    }
    let top_targets: Vec<String> = grounded_hits
        .iter()
        .take(2)
        .filter_map(|h| h["read_target"].as_str().map(ToString::to_string))
        .collect();
    if !top_targets.is_empty() {
        let joined = top_targets
            .iter()
            .map(|t| format!("\"{t}\""))
            .collect::<Vec<_>>()
            .join(", ");
        next_actions.push(format!(
            "srcproof_read targets=[{joined}] flow_map=true budget_tokens=1500"
        ));
    }

    let mut resp = json!({
        "mode": "hybrid",
        "query": q,
        "scope": scope.unwrap_or("."),
        "role": role,
        "content": content.unwrap_or("code"),
        "semble_available": sem_ok,
        "backend": backend,
        "semble_elapsed_ms": semble_elapsed_ms,
        "fusion": {
            "method": "rrf_k60",
            "both": both_count,
            "structural_only": structural_only,
            "semantic_only": semantic_only,
        },
        "grounded_hits_total": total_fused,
        "grounded_hits": grounded_hits,
        "parity_alerts": parity_alerts,
        "confidence": "Reciprocal Rank Fusion (srcproof structural index + semble neural/Shimmer retrieval), grounded in call-graph/guards/tx",
        "caveat": "Inspect top targets with srcproof_read / srcproof_slice / srcproof_gate before drawing conclusions.",
        "next_actions": next_actions,
    });
    if let Some(err) = sem_error {
        resp["semble_fallback_reason"] = json!(err);
    }
    resp
}

pub fn query_explore(
    root_opt: Option<&str>,
    mode_opt: Option<&str>,
    query_opt: Option<&str>,
    scope_opt: Option<&str>,
    role_opt: Option<&str>,
    file_opt: Option<&str>,
    line_opt: Option<u32>,
    content_opt: Option<&str>,
    depth: usize,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    let root = resolve_root(root_opt)?;
    let depth = depth.clamp(1, 5);
    let max_items = max_items.clamp(5, 100);
    let q = query_opt.map(str::trim).filter(|s| !s.is_empty());
    let file_rel = file_opt.map(str::trim).filter(|s| !s.is_empty());
    let content = content_opt
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| matches!(s.as_str(), "code" | "docs" | "config" | "all"));

    let effective_mode = match mode_opt.map(|s| s.trim().to_ascii_lowercase()).as_deref() {
        Some("overview") => "overview",
        Some("find") => "find",
        Some("access") => "access",
        Some("semantic") | Some("related") => "semantic",
        Some("hybrid") => "hybrid",
        _ => {
            if file_rel.is_some() && line_opt.is_some() {
                "semantic"
            } else if q.is_some() {
                "find"
            } else {
                "overview"
            }
        }
    };

    if effective_mode == "semantic" || effective_mode == "hybrid" {
        let is_related = effective_mode == "semantic" && file_rel.is_some() && line_opt.is_some();
        if effective_mode == "semantic" && !is_related && q.is_none() {
            anyhow::bail!(
                "srcproof_explore mode='semantic' requires either 'query' (natural language search) or 'file' + 'line' (find_related)"
            );
        }
        if effective_mode == "hybrid" && q.is_none() {
            anyhow::bail!("srcproof_explore mode='hybrid' requires 'query'");
        }
        let semble_top_k = (max_items * 2).clamp(12, 40);
        let content_ref = content.as_deref();

        // Run graph load and semble query concurrently so total latency ~= max(graph, semble)!
        let (graph_res, semble_res) = std::thread::scope(|s| {
            let g_handle = s.spawn(|| build_or_load_graph(&root, use_cache, cache_path));
            let sem_handle = s.spawn(|| {
                if is_related {
                    query_semble_related(
                        &root,
                        file_rel.expect("checked"),
                        line_opt.expect("checked"),
                        semble_top_k,
                        content_ref,
                    )
                } else {
                    query_semble_search(&root, q.expect("checked"), semble_top_k, content_ref)
                }
            });
            let g = g_handle.join().map_err(|_| anyhow::anyhow!("graph loader thread panicked"))?;
            let sm = sem_handle.join().map_err(|_| anyhow::anyhow!("semble thread panicked"))?;
            Ok::<_, anyhow::Error>((g, sm))
        })?;
        let res = graph_res?;
        let mut out = if effective_mode == "semantic" {
            let label = if is_related {
                format!("{}:{}", file_rel.unwrap_or(""), line_opt.unwrap_or(1))
            } else {
                q.unwrap_or("").to_string()
            };
            run_semantic(
                &root,
                &res.graph,
                &label,
                is_related,
                scope_opt,
                role_opt,
                content_ref,
                max_items,
                semble_res,
            )
        } else {
            run_hybrid(
                &root,
                &res.graph,
                q.expect("checked"),
                scope_opt,
                role_opt,
                content_ref,
                max_items,
                semble_res,
            )
        };
        out["snapshot"] = serde_json::to_value(res.snapshot)?;
        out["cache"] = serde_json::to_value(res.cache)?;
        return Ok(out);
    }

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
