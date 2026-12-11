use crate::lang::{build_or_load_graph, try_open_fact_store};
use crate::lang::java::parse_java_bytes_symbols;
use crate::lang::ts_vue::parse_ts_vue_bytes_symbols;
use crate::pdg::{CallablePdg, extract_file_pdgs_from_bytes};
use crate::snapshot::{
    assert_inside_root, git_find_path_at_ref, git_read_file_at_ref, inspect_snapshot_fast_head,
    resolve_root, to_posix_rel,
};
use crate::types::{CacheStats, LanguageId, ProjectGraph, SymbolNode, is_likely_test_path};
use std::time::Instant;
use anyhow::{Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub fn estimate_tokens_str(s: &str) -> usize {
    (s.len() + 3) / 4
}

pub fn estimate_tokens_bytes(bytes: u64) -> usize {
    ((bytes as usize) + 3) / 4
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FlowMapNode {
    pub id: String,
    pub kind: String, // "entry" | "decision" | "loop" | "action" | "action_group" | "return" | "throw"
    pub line: u32,
    pub end_line: u32,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub writes: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reads: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub calls: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub edges: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FlowMapShape {
    pub statements: usize,
    pub decisions: usize,
    pub loops: usize,
    pub returns: usize,
    pub throws: usize,
    pub cfg_edges: usize,
    pub cdg_edges: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FlowMap {
    pub symbol: String,
    pub file: String,
    pub lines: [u32; 2],
    pub params: Vec<String>,
    pub shape: FlowMapShape,
    pub nodes: Vec<FlowMapNode>,
    pub truncated: bool,
    pub omitted_nodes: usize,
    pub estimated_tokens: usize,
}

fn estimate_flow_node_tokens(nd: &FlowMapNode) -> usize {
    let mut chars = 28 + nd.id.len() + nd.summary.len();
    for w in &nd.writes {
        chars += w.len() + 2;
    }
    for r in &nd.reads {
        chars += r.len() + 2;
    }
    for c in &nd.calls {
        chars += c.len() + 3;
    }
    for e in &nd.edges {
        chars += e.len() + 3;
    }
    (chars + 3) / 4
}

pub fn build_flow_map_budgeted(pdg: &CallablePdg, max_tokens: usize) -> FlowMap {
    let n = pdg.stmts.len();
    let exit_idx = n;

    let mut loop_headers: FxHashSet<usize> = FxHashSet::default();
    let mut cfg_edge_count = 0usize;
    for (u, succs) in pdg.cfg_succ.iter().enumerate() {
        cfg_edge_count += succs.len();
        for &v in succs {
            if v < n && v <= u {
                loop_headers.insert(v);
            }
        }
    }
    for st in &pdg.stmts {
        let t = st.text.trim_start();
        if t.starts_with("for ")
            || t.starts_with("for(")
            || t.starts_with("while ")
            || t.starts_with("while(")
            || t.starts_with("loop ")
            || t.starts_with("loop{")
            || t.starts_with("do ")
            || t.starts_with("do{")
        {
            loop_headers.insert(st.index);
        }
    }

    let cdg_edge_count: usize = pdg.cdg_parents.iter().map(|p| p.len()).sum();
    let mut decisions = 0usize;
    let mut loops = 0usize;
    let mut returns = 0usize;
    let mut throws = 0usize;

    let mut raw_nodes: Vec<FlowMapNode> = Vec::with_capacity(n + 1);
    raw_nodes.push(FlowMapNode {
        id: "N0".to_string(),
        kind: "entry".to_string(),
        line: pdg.start_line,
        end_line: pdg.start_line,
        summary: truncate_line(&pdg.header_text, 90),
        writes: pdg.params.iter().take(6).cloned().collect(),
        reads: Vec::new(),
        calls: Vec::new(),
        edges: if n > 0 {
            vec!["next -> N1".to_string()]
        } else {
            vec!["exit".to_string()]
        },
    });

    for (idx, st) in pdg.stmts.iter().enumerate() {
        let succs = pdg.cfg_succ.get(idx).map(|v| v.as_slice()).unwrap_or(&[]);
        let kind = if st.is_throw {
            throws += 1;
            "throw"
        } else if st.is_return {
            returns += 1;
            "return"
        } else if loop_headers.contains(&idx) {
            loops += 1;
            "loop"
        } else if succs.len() > 1 || looks_like_branch(&st.text) {
            decisions += 1;
            "decision"
        } else {
            "action"
        };

        let mut edges = Vec::new();
        for (pos, &v) in succs.iter().enumerate() {
            if v == exit_idx {
                edges.push("exit".to_string());
            } else if v <= idx {
                edges.push(format!("loop_back -> N{}", v + 1));
            } else if succs.len() > 1 {
                let label = if kind == "loop" {
                    if pos == 0 { "body" } else { "after" }
                } else if pos == 0 {
                    "then"
                } else {
                    "else"
                };
                edges.push(format!("{label} -> N{}", v + 1));
            } else {
                edges.push(format!("next -> N{}", v + 1));
            }
        }
        edges.dedup();

        let mut calls: Vec<String> = st
            .calls
            .iter()
            .map(|c| {
                if c.arg_vars.is_empty() {
                    format!("{}()", c.callee_name)
                } else {
                    let args: Vec<&str> = c.arg_vars.iter().take(3).map(|s| s.as_str()).collect();
                    format!("{}({})", c.callee_name, args.join(", "))
                }
            })
            .collect();
        calls.dedup();

        raw_nodes.push(FlowMapNode {
            id: format!("N{}", idx + 1),
            kind: kind.to_string(),
            line: st.line,
            end_line: st.end_line,
            summary: truncate_line(&st.text, 85),
            writes: st.defs.iter().take(4).cloned().collect(),
            reads: st.uses.iter().take(5).cloned().collect(),
            calls,
            edges,
        });
    }

    // Step 1: Coalesce consecutive pure linear `action` nodes (no calls) when total exceeds budget
    let raw_total_toks: usize = raw_nodes.iter().map(estimate_flow_node_tokens).sum::<usize>() + 24;
    let compacted_nodes: Vec<FlowMapNode> = if raw_total_toks > max_tokens {
        let mut merged: Vec<FlowMapNode> = Vec::with_capacity(raw_nodes.len());
        let mut i = 0usize;
        while i < raw_nodes.len() {
            let cur = &raw_nodes[i];
            let is_pure_linear_action = cur.kind == "action"
                && cur.calls.is_empty()
                && cur.edges.len() == 1
                && cur.edges[0].starts_with("next ->");
            if is_pure_linear_action {
                let start_i = i;
                let mut writes = BTreeSet::new();
                while i < raw_nodes.len() {
                    let nd = &raw_nodes[i];
                    if nd.kind == "action"
                        && nd.calls.is_empty()
                        && nd.edges.len() == 1
                        && nd.edges[0].starts_with("next ->")
                    {
                        for w in &nd.writes {
                            writes.insert(w.clone());
                        }
                        i += 1;
                    } else {
                        break;
                    }
                }
                let run_len = i - start_i;
                if run_len >= 2 {
                    let first = &raw_nodes[start_i];
                    let last = &raw_nodes[i - 1];
                    merged.push(FlowMapNode {
                        id: format!("{}..{}", first.id, last.id),
                        kind: "action_group".to_string(),
                        line: first.line,
                        end_line: last.end_line,
                        summary: format!("{run_len} linear actions (:L{}-L{})", first.line, last.end_line),
                        writes: writes.into_iter().take(6).collect(),
                        reads: Vec::new(),
                        calls: Vec::new(),
                        edges: last.edges.clone(),
                    });
                } else {
                    merged.push(raw_nodes[start_i].clone());
                }
            } else {
                merged.push(cur.clone());
                i += 1;
            }
        }
        merged
    } else {
        raw_nodes
    };

    // Step 2: Hard-enforce `max_tokens` by prioritizing structural/control-flow nodes first
    let header_toks = 24usize;
    let effective_cap = max_tokens.max(60);
    let mut kept_indices: Vec<usize> = Vec::new();
    let mut used_tokens = header_toks;

    // Pass A: keep entry + decisions/loops/throws/returns (most diagnostic!)
    for (idx, nd) in compacted_nodes.iter().enumerate() {
        let is_high_prio = matches!(
            nd.kind.as_str(),
            "entry" | "decision" | "loop" | "throw" | "return"
        );
        if is_high_prio {
            let cost = estimate_flow_node_tokens(nd);
            if idx == 0 || used_tokens + cost <= effective_cap {
                kept_indices.push(idx);
                used_tokens += cost;
            }
        }
    }
    // Pass B: fill remaining budget with call-bearing actions, then remaining actions
    for pass_calls_only in [true, false] {
        for (idx, nd) in compacted_nodes.iter().enumerate() {
            if kept_indices.contains(&idx) {
                continue;
            }
            if pass_calls_only && nd.calls.is_empty() {
                continue;
            }
            let cost = estimate_flow_node_tokens(nd);
            if used_tokens + cost <= effective_cap {
                kept_indices.push(idx);
                used_tokens += cost;
            }
        }
    }
    kept_indices.sort_unstable();
    let omitted_nodes = compacted_nodes.len().saturating_sub(kept_indices.len());
    let final_nodes: Vec<FlowMapNode> = kept_indices
        .into_iter()
        .map(|idx| compacted_nodes[idx].clone())
        .collect();

    FlowMap {
        symbol: pdg.qualified_name.clone(),
        file: pdg.file.clone(),
        lines: [pdg.start_line, pdg.end_line],
        params: pdg.params.clone(),
        shape: FlowMapShape {
            statements: n,
            decisions,
            loops,
            returns,
            throws,
            cfg_edges: cfg_edge_count,
            cdg_edges: cdg_edge_count,
        },
        nodes: final_nodes,
        truncated: omitted_nodes > 0,
        omitted_nodes,
        estimated_tokens: used_tokens,
    }
}

fn looks_like_branch(text: &str) -> bool {
    let t = text.trim_start();
    t.starts_with("if ")
        || t.starts_with("if(")
        || t.starts_with("else if")
        || t.starts_with("switch ")
        || t.starts_with("switch(")
        || t.starts_with("match ")
        || t.starts_with("catch ")
        || t.starts_with("catch(")
}

fn truncate_line(s: &str, max_chars: usize) -> String {
    let clean: String = s.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut out = String::new();
    for (i, ch) in clean.chars().enumerate() {
        if i >= max_chars {
            out.push('…');
            break;
        }
        out.push(ch);
    }
    out
}

/// Splits a comma-separated list respecting `<...>` generic brackets and `(...)`.
pub fn split_target_list(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut angle_depth = 0usize;
    let mut paren_depth = 0usize;
    for ch in raw.chars() {
        match ch {
            '<' => {
                angle_depth += 1;
                cur.push(ch);
            }
            '>' => {
                angle_depth = angle_depth.saturating_sub(1);
                cur.push(ch);
            }
            '(' => {
                paren_depth += 1;
                cur.push(ch);
            }
            ')' => {
                paren_depth = paren_depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if angle_depth == 0 && paren_depth == 0 => {
                let t = cur.trim();
                if !t.is_empty() {
                    out.push(t.to_string());
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let t = cur.trim();
    if !t.is_empty() {
        out.push(t.to_string());
    }
    out
}

#[derive(Debug, Clone)]
enum TargetSelector {
    WholeFile,
    Line(u32),
    Range(u32, u32),
    Symbol(String),
}

#[derive(Debug, Clone)]
struct ParsedTarget {
    raw: String,
    file_hint: Option<String>,
    selector: TargetSelector,
}

fn parse_range_or_line(s: &str) -> Option<TargetSelector> {
    let t = s.trim();
    if let Some((a, b)) = t.split_once('-') {
        let start = a.trim().trim_start_matches('L').parse::<u32>().ok()?;
        let end = b.trim().trim_start_matches('L').parse::<u32>().ok()?;
        if start > 0 && end >= start {
            return Some(TargetSelector::Range(start, end));
        }
    }
    if let Ok(line) = t.trim_start_matches('L').parse::<u32>() {
        if line > 0 {
            return Some(TargetSelector::Line(line));
        }
    }
    None
}

fn expand_raw_targets(raw_targets: &[String]) -> Vec<ParsedTarget> {
    let mut out = Vec::new();
    let mut last_file: Option<String> = None;
    for raw_entry in raw_targets {
        for part in split_target_list(raw_entry) {
            let trimmed = part.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(colon_idx) = find_target_colon(trimmed) {
                let lhs = trimmed[..colon_idx].trim();
                let rhs = trimmed[colon_idx + 1..].trim();
                if !lhs.is_empty() && !rhs.is_empty() {
                    last_file = Some(lhs.to_string());
                    let sel = parse_range_or_line(rhs)
                        .unwrap_or_else(|| TargetSelector::Symbol(rhs.to_string()));
                    out.push(ParsedTarget {
                        raw: trimmed.to_string(),
                        file_hint: Some(lhs.to_string()),
                        selector: sel,
                    });
                    continue;
                }
            }
            if let Some(prev_file) = &last_file {
                if let Some(sel) = parse_range_or_line(trimmed) {
                    out.push(ParsedTarget {
                        raw: format!("{prev_file}:{trimmed}"),
                        file_hint: Some(prev_file.clone()),
                        selector: sel,
                    });
                    continue;
                }
                if !trimmed.contains('/') && !trimmed.contains('\\') && !looks_like_filename(trimmed) {
                    out.push(ParsedTarget {
                        raw: format!("{prev_file}:{trimmed}"),
                        file_hint: Some(prev_file.clone()),
                        selector: TargetSelector::Symbol(trimmed.to_string()),
                    });
                    continue;
                }
            }

            if trimmed.contains('/') || trimmed.contains('\\') || looks_like_filename(trimmed) {
                last_file = Some(trimmed.to_string());
                out.push(ParsedTarget {
                    raw: trimmed.to_string(),
                    file_hint: Some(trimmed.to_string()),
                    selector: TargetSelector::WholeFile,
                });
            } else {
                out.push(ParsedTarget {
                    raw: trimmed.to_string(),
                    file_hint: None,
                    selector: TargetSelector::Symbol(trimmed.to_string()),
                });
            }
        }
    }
    out
}

fn find_target_colon(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b':' {
            if i + 1 < bytes.len() && bytes[i + 1] == b':' {
                continue;
            }
            if i > 0 && bytes[i - 1] == b':' {
                continue;
            }
            if i == 1 && bytes[0].is_ascii_alphabetic() {
                continue;
            }
            return Some(i);
        }
    }
    None
}

fn looks_like_filename(s: &str) -> bool {
    const EXTS: &[&str] = &[
        ".java", ".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs", ".vue", ".py", ".go", ".rs",
        ".cs", ".kt", ".kts", ".cpp", ".cc", ".c", ".h", ".hpp", ".php", ".rb", ".sql",
        ".json", ".toml", ".yaml", ".yml", ".xml", ".md", ".txt", ".gradle", ".properties",
    ];
    let lower = s.to_ascii_lowercase();
    EXTS.iter().any(|e| lower.ends_with(e))
}

fn parse_historical_symbols(rel_file: &str, content: &str) -> Vec<SymbolNode> {
    let Some(lang) = LanguageId::from_extension(rel_file) else {
        return Vec::new();
    };
    let is_test = is_likely_test_path(rel_file);
    match lang {
        LanguageId::Java => parse_java_bytes_symbols(rel_file, content.as_bytes(), is_test),
        LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue => {
            parse_ts_vue_bytes_symbols(rel_file, content, lang, is_test)
        }
        _ => Vec::new(),
    }
}

fn resolve_file_rel(root: &Path, graph: &ProjectGraph, hint: &str, git_ref: Option<&str>) -> Result<String> {
    if let Some(gref) = git_ref {
        let norm = hint.replace('\\', "/").trim_start_matches("./").to_string();
        if norm.starts_with('/') || norm.split('/').any(|s| s == "..") {
            bail!("Path `{hint}` escapes workspace root");
        }
        if git_read_file_at_ref(root, gref, &norm).is_ok() {
            return Ok(norm);
        }
        let exact: Vec<&String> = graph
            .files
            .iter()
            .filter(|f| *f == &norm || f.ends_with(&format!("/{norm}")))
            .collect();
        if exact.len() == 1 && git_read_file_at_ref(root, gref, exact[0]).is_ok() {
            return Ok(exact[0].clone());
        }
        if let Some(found) = git_find_path_at_ref(root, gref, &norm) {
            return Ok(found);
        }
        bail!("File `{hint}` not found at git_ref `{gref}`");
    }

    if let Ok(abs) = assert_inside_root(root, hint) {
        if abs.is_file() {
            return Ok(to_posix_rel(root, &abs));
        }
    }
    let norm = hint.replace('\\', "/").trim_start_matches("./").to_string();
    let exact: Vec<&String> = graph
        .files
        .iter()
        .filter(|f| *f == &norm || f.ends_with(&format!("/{norm}")))
        .collect();
    if exact.len() == 1 {
        let abs = assert_inside_root(root, exact[0])?;
        if abs.is_file() {
            return Ok(to_posix_rel(root, &abs));
        }
    }
    if exact.len() > 1 {
        let sample: Vec<&str> = exact.iter().take(5).map(|s| s.as_str()).collect();
        bail!(
            "Ambiguous file `{hint}` matched {} files: {}. Specify a longer path.",
            exact.len(),
            sample.join(", ")
        );
    }
    let _ = assert_inside_root(root, hint)?;
    bail!("File not found: `{hint}`")
}

fn find_symbol_in_slice<'a>(syms: &'a [SymbolNode], sym_query: &str, rel_file: Option<&str>) -> Option<&'a SymbolNode> {
    let q = sym_query.trim();
    let in_file = |s: &SymbolNode| rel_file.map(|rf| s.file == rf).unwrap_or(true);
    if let Some(s) = syms.iter().find(|s| in_file(s) && (s.id == q || s.qualified_name == q)) {
        return Some(s);
    }
    let mut name_hits: Vec<&SymbolNode> = syms
        .iter()
        .filter(|s| {
            in_file(s)
                && (s.name == q
                    || s.qualified_name.ends_with(&format!(".{q}"))
                    || s.qualified_name.ends_with(&format!("::{q}")))
        })
        .collect();
    if !name_hits.is_empty() {
        name_hits.sort_by_key(|s| match s.kind.as_str() {
            "callable" => 0u8,
            "type" => 1,
            "test" => 2,
            _ => 3,
        });
        return Some(name_hits[0]);
    }
    let ql = q.to_ascii_lowercase();
    syms.iter()
        .find(|s| in_file(s) && (s.qualified_name.to_ascii_lowercase() == ql || s.name.to_ascii_lowercase() == ql))
}

fn render_numbered_code(
    lines: &[&str],
    start_1based: u32,
    end_1based: u32,
    max_tokens: usize,
) -> (String, usize, bool) {
    let total = lines.len();
    if total == 0 {
        return (String::new(), 0, false);
    }
    let s_idx = (start_1based.saturating_sub(1) as usize).min(total.saturating_sub(1));
    let e_idx = (end_1based.saturating_sub(1) as usize).min(total.saturating_sub(1));
    if s_idx > e_idx {
        return (String::new(), 0, false);
    }

    let mut out = String::new();
    let mut shown_lines = 0usize;
    let total_span = e_idx - s_idx + 1;
    let max_chars = max_tokens.saturating_mul(4).max(160);

    for (offset, line_text) in lines[s_idx..=e_idx].iter().enumerate() {
        let lineno = s_idx + offset + 1;
        let formatted = format!("{lineno:>4} | {line_text}\n");
        if out.len() + formatted.len() > max_chars && shown_lines >= 4 {
            let omitted = total_span - shown_lines;
            out.push_str(&format!(
                "  ... {omitted} lines omitted (budget={max_tokens} tokens); narrow range or raise budget_tokens.\n"
            ));
            return (out, omitted, true);
        }
        out.push_str(&formatted);
        shown_lines += 1;
    }
    (out, 0, false)
}

fn extract_direct_imports(content: &str) -> (usize, Vec<String>) {
    let mut total = 0usize;
    let mut sample = Vec::new();
    for line in content.lines().take(120) {
        let t = line.trim();
        let spec = if let Some(rest) = t.strip_prefix("import ") {
            let clean = rest
                .trim_start_matches("static ")
                .trim_end_matches(';')
                .trim();
            if let Some(idx) = clean.rfind("from ") {
                clean[idx + 5..].trim().trim_matches(|c| c == '\'' || c == '"')
            } else {
                clean
            }
        } else if let Some(rest) = t.strip_prefix("use ") {
            rest.trim_end_matches(';').trim()
        } else if t.starts_with("from ") && t.contains(" import ") {
            t.trim()
        } else {
            continue;
        };
        if !spec.is_empty() {
            total += 1;
            if sample.len() < 15 {
                sample.push(spec.to_string());
            }
        }
    }
    (total, sample)
}

fn build_file_outline(
    rel_file: &str,
    content: &str,
    syms_override: Option<&[SymbolNode]>,
    graph: &ProjectGraph,
    max_tokens: usize,
) -> (Value, usize, bool) {
    let total_lines = content.lines().count();
    let est_tokens = estimate_tokens_str(content);
    let (imports_count, imports) = if !graph.imports.is_empty() {
        let cnt = graph.imports.iter().filter(|e| e.from_file == rel_file).count();
        let sample: Vec<String> = graph
            .imports
            .iter()
            .filter(|e| e.from_file == rel_file)
            .map(|e| e.specifier.clone())
            .take(15)
            .collect();
        (cnt, sample)
    } else {
        extract_direct_imports(content)
    };

    let mut syms: Vec<&SymbolNode> = if let Some(ov) = syms_override {
        ov.iter().collect()
    } else {
        graph.symbols.iter().filter(|s| s.file == rel_file).collect()
    };
    syms.sort_by_key(|s| (s.start_line, s.end_line));

    let lines_vec: Vec<&str> = content.lines().collect();
    let mut used_toks = 45usize + imports.iter().map(|i| (i.len() + 2) / 4).sum::<usize>();
    let mut outline_items: Vec<Value> = Vec::new();
    let mut omitted_syms = 0usize;

    for s in syms {
        let row_toks = 12 + (s.qualified_name.len() + 3) / 4 + s.entrypoint.as_ref().map(|_| 10).unwrap_or(0);
        if used_toks + row_toks > max_tokens && outline_items.len() >= 8 {
            omitted_syms += 1;
            continue;
        }
        let s_idx = (s.start_line.saturating_sub(1) as usize).min(lines_vec.len());
        let e_idx = (s.end_line as usize).min(lines_vec.len());
        let span_bytes: usize = lines_vec[s_idx..e_idx].iter().map(|l| l.len() + 1).sum();
        used_toks += row_toks;
        outline_items.push(json!({
            "qualified_name": s.qualified_name,
            "name": s.name,
            "kind": s.kind,
            "lines": [s.start_line, s.end_line],
            "estimated_tokens": estimate_tokens_bytes(span_bytes as u64),
            "signature": s.signature,
            "guards": s.guards,
            "entrypoint": s.entrypoint,
            "annotations": s.annotations,
        }));
    }

    let val = json!({
        "file": rel_file,
        "total_lines": total_lines,
        "estimated_tokens": est_tokens,
        "imports_count": imports_count,
        "imports_sample": imports,
        "symbols": outline_items,
        "omitted_symbols": omitted_syms,
    });
    (val, used_toks, omitted_syms > 0)
}

fn load_file_text_and_syms(
    root: &Path,
    rel_file: &str,
    git_ref: Option<&str>,
    file_text_cache: &mut FxHashMap<String, String>,
    hist_sym_cache: &mut FxHashMap<String, Vec<SymbolNode>>,
) -> Result<String> {
    if let Some(cached) = file_text_cache.get(rel_file) {
        return Ok(cached.clone());
    }
    let txt = if let Some(gref) = git_ref {
        git_read_file_at_ref(root, gref, rel_file)?
    } else {
        let abs = assert_inside_root(root, rel_file)?;
        fs::read_to_string(&abs)?
    };
    if git_ref.is_some() && !hist_sym_cache.contains_key(rel_file) {
        let parsed_syms = parse_historical_symbols(rel_file, &txt);
        if !parsed_syms.is_empty() {
            hist_sym_cache.insert(rel_file.to_string(), parsed_syms);
        }
    }
    file_text_cache.insert(rel_file.to_string(), txt.clone());
    Ok(txt)
}

fn extract_compare_profile(
    root: &Path,
    graph: &ProjectGraph,
    rel_file: &str,
    sym: Option<&SymbolNode>,
    git_ref: Option<&str>,
    file_text_cache: &mut FxHashMap<String, String>,
    hist_sym_cache: &mut FxHashMap<String, Vec<SymbolNode>>,
    pdg_cache: &mut FxHashMap<String, Vec<CallablePdg>>,
) -> Value {
    let syms: Vec<&SymbolNode> = if let Some(s) = sym {
        vec![s]
    } else if let Some(hsyms) = hist_sym_cache.get(rel_file) {
        hsyms.iter().filter(|s| s.kind != "state").collect()
    } else {
        graph
            .symbols
            .iter()
            .filter(|s| s.file == rel_file && s.kind != "state")
            .collect()
    };
    let sym_ids: FxHashSet<&str> = syms.iter().map(|s| s.id.as_str()).collect();
    let sym_map: FxHashMap<&str, &SymbolNode> =
        graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();

    let mut annotations: BTreeSet<String> = BTreeSet::new();
    let mut guards: BTreeSet<String> = BTreeSet::new();
    let mut entrypoints: BTreeSet<String> = BTreeSet::new();
    for s in &syms {
        for a in &s.annotations {
            annotations.insert(a.clone());
        }
        for g in &s.guards {
            guards.insert(g.clone());
        }
        if let Some(ep) = &s.entrypoint {
            entrypoints.insert(format!(
                "{} {}",
                ep.method.as_deref().unwrap_or(&ep.kind),
                ep.route.as_deref().unwrap_or("")
            ));
        }
    }

    let mut callees: BTreeSet<String> = BTreeSet::new();
    for c in &graph.calls {
        if sym_ids.contains(c.from_id.as_str()) {
            let target_name = sym_map
                .get(c.to_id.as_str())
                .map(|x| x.qualified_name.clone())
                .unwrap_or_else(|| c.callee_text.clone());
            callees.insert(target_name);
        }
    }

    let mut state_accesses: BTreeSet<String> = BTreeSet::new();
    for se in &graph.state_edges {
        if sym_ids.contains(se.callable_id.as_str()) {
            let st_name = sym_map
                .get(se.state_id.as_str())
                .map(|x| x.qualified_name.as_str())
                .unwrap_or(&se.state_id);
            state_accesses.insert(format!("{}:{}", se.access, st_name));
        }
    }

    let boundaries: Vec<String> = graph
        .exec_boundaries
        .iter()
        .filter(|eb| sym_ids.contains(eb.callable_id.as_str()) || (sym.is_none() && eb.file == rel_file))
        .map(|eb| format!("{}@L{}: {}", eb.kind, eb.line, eb.detail))
        .collect();

    let mut cfg_shape = Value::Null;
    if let Some(s) = sym {
        if let Ok(content) = load_file_text_and_syms(root, rel_file, git_ref, file_text_cache, hist_sym_cache) {
            let ov = hist_sym_cache.get(rel_file).map(|v| v.as_slice());
            let pdgs = pdg_cache
                .entry(rel_file.to_string())
                .or_insert_with(|| extract_file_pdgs_from_bytes(rel_file, content.as_bytes(), ov, graph));
            if let Some(pdg) = pdgs
                .iter()
                .find(|p| p.symbol_id == s.id || p.qualified_name == s.qualified_name)
            {
                let fm = build_flow_map_budgeted(pdg, 400);
                cfg_shape = serde_json::to_value(&fm.shape).unwrap_or(Value::Null);
            }
        }
    }

    json!({
        "label": sym.map(|s| format!("{}:{}", s.file, s.qualified_name)).unwrap_or_else(|| rel_file.to_string()),
        "file": rel_file,
        "symbol": sym.map(|s| s.qualified_name.clone()),
        "lines": sym.map(|s| json!([s.start_line, s.end_line])),
        "signature": sym.and_then(|s| s.signature.clone()),
        "annotations": annotations.into_iter().collect::<Vec<_>>(),
        "guards": guards.into_iter().collect::<Vec<_>>(),
        "entrypoints": entrypoints.into_iter().collect::<Vec<_>>(),
        "callees": callees.into_iter().collect::<Vec<_>>(),
        "state_accesses": state_accesses.into_iter().collect::<Vec<_>>(),
        "execution_boundaries": boundaries,
        "cfg_shape": cfg_shape,
    })
}

fn diff_string_sets(left: &Value, right: &Value) -> Value {
    let l: BTreeSet<String> = left
        .as_array()
        .map(|a| a.iter().filter_map(|v| v.as_str().map(|s| s.to_string())).collect())
        .unwrap_or_default();
    let r: BTreeSet<String> = right
        .as_array()
        .map(|a| a.iter().filter_map(|v| v.as_str().map(|s| s.to_string())).collect())
        .unwrap_or_default();
    let shared: Vec<String> = l.intersection(&r).cloned().collect();
    let only_left: Vec<String> = l.difference(&r).cloned().collect();
    let only_right: Vec<String> = r.difference(&l).cloned().collect();
    json!({
        "shared": shared,
        "only_left": only_left,
        "only_right": only_right,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn query_read(
    root_opt: Option<&str>,
    raw_targets: &[String],
    mode: &str,
    include_flow_map: bool,
    budget_tokens: usize,
    context_lines: usize,
    git_ref: Option<&str>,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<Value> {
    if raw_targets.is_empty() {
        bail!("srcproof_read requires at least one target (e.g. `path/File.java`, `path/File.java:symA,symB`, `path/File.java:40-80`, or `Class.method`)");
    }
    let root = resolve_root(root_opt)?;
    let budget_tokens = budget_tokens.clamp(150, 12_000);
    let context_lines = context_lines.clamp(2, 60) as u32;
    let parsed = expand_raw_targets(raw_targets);
    if parsed.is_empty() {
        bail!("srcproof_read could not parse any targets");
    }
    let git_ref = git_ref.map(str::trim).filter(|s| !s.is_empty());

    // ZERO-GRAPH DIRECT SINGLE-FILE FAST PATH (~4-12ms even on 3,800-file repos in stateless CLI mode!):
    // When `mode != "compare"` and every target gives an explicit existing file path (or explicit git_ref path),
    // parse ONLY the requested file(s) directly (Java/TS/JS/Vue) or read symbols via O(log N) SQLite `query_symbols_by_file`!
    let fast_direct_eligible = mode != "compare"
        && parsed.iter().all(|pt| {
            let Some(fh) = pt.file_hint.as_deref() else {
                return false;
            };
            if let Some(gref) = git_ref {
                let norm = fh.replace('\\', "/").trim_start_matches("./").to_string();
                !norm.starts_with('/')
                    && !norm.split('/').any(|s| s == "..")
                    && LanguageId::from_extension(&norm).map(|l| matches!(l, LanguageId::Java | LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue)).unwrap_or(false)
                    && git_read_file_at_ref(&root, gref, &norm).is_ok()
            } else if let Ok(abs) = assert_inside_root(&root, fh) {
                abs.is_file()
            } else {
                false
            }
        });

    if fast_direct_eligible {
        let t0 = Instant::now();
        let mut all_syms_resolved = true;
        let mut direct_files: Vec<(String, String, Vec<SymbolNode>)> = Vec::with_capacity(parsed.len());
        let mut direct_text_cache: FxHashMap<String, String> = FxHashMap::default();
        let mut direct_sym_cache: FxHashMap<String, Vec<SymbolNode>> = FxHashMap::default();
        let mut sqlite_store_opt: Option<(crate::cache::SrcproofCache, String)> = None;

        for pt in &parsed {
            let fh = pt.file_hint.as_deref().unwrap();
            let rel = if git_ref.is_some() {
                fh.replace('\\', "/").trim_start_matches("./").to_string()
            } else {
                let abs = assert_inside_root(&root, fh)?;
                to_posix_rel(&root, &abs)
            };
            let txt = if let Some(c) = direct_text_cache.get(&rel) {
                c.clone()
            } else {
                let t = if let Some(gref) = git_ref {
                    git_read_file_at_ref(&root, gref, &rel)?
                } else {
                    fs::read_to_string(assert_inside_root(&root, &rel)?)?
                };
                direct_text_cache.insert(rel.clone(), t.clone());
                t
            };
            let syms = if let Some(s) = direct_sym_cache.get(&rel) {
                s.clone()
            } else {
                let parsed_direct = parse_historical_symbols(&rel, &txt);
                let resolved_syms = if !parsed_direct.is_empty() {
                    parsed_direct
                } else {
                    // For non-Java/TS languages (Rust, Python, Go, ...), try O(log N) SQLite per-file query!
                    if sqlite_store_opt.is_none() && git_ref.is_none() {
                        if let Some((st, fp, _, _)) = try_open_fact_store(&root, use_cache, cache_path) {
                            sqlite_store_opt = Some((st, fp));
                        }
                    }
                    if let Some((ref st, ref fp)) = sqlite_store_opt {
                        st.query_symbols_by_file(fp, &rel)
                    } else {
                        Vec::new()
                    }
                };
                if resolved_syms.is_empty()
                    && (matches!(pt.selector, TargetSelector::Symbol(_))
                        || mode == "outline"
                        || (mode == "auto" && matches!(pt.selector, TargetSelector::WholeFile) && txt.lines().count() > 45))
                {
                    all_syms_resolved = false;
                    break;
                }
                direct_sym_cache.insert(rel.clone(), resolved_syms.clone());
                resolved_syms
            };
            direct_files.push((rel, txt, syms));
        }

        if all_syms_resolved {
            let empty_graph = ProjectGraph::default();
            let snapshot = inspect_snapshot_fast_head(&root);
            let mut pdg_cache: FxHashMap<String, Vec<CallablePdg>> = FxHashMap::default();
            let n_targets = parsed.len();
            let mut remaining_budget = budget_tokens.saturating_sub(75).max(100);
            let mut total_est_tokens = 75usize;
            let mut any_compacted = false;
            let mut sections: Vec<Value> = Vec::with_capacity(n_targets);
            let mut next_actions: Vec<String> = Vec::new();
            let ref_suffix = git_ref.map(|r| format!(" git_ref=\"{r}\"")).unwrap_or_default();

            for (idx, (pt, (rel_file, content, syms))) in parsed.iter().zip(direct_files.into_iter()).enumerate() {
                let targets_left = n_targets - idx;
                let per_section_budget = (remaining_budget / targets_left).max(100);
                let lines_vec: Vec<&str> = content.lines().collect();
                let file_total_lines = lines_vec.len() as u32;

                let want_outline = mode == "outline"
                    || (mode == "auto"
                        && matches!(pt.selector, TargetSelector::WholeFile)
                        && file_total_lines > 45);
                let want_flow_only = mode == "flow_map";

                if want_outline {
                    let (outline, sec_toks, compacted) =
                        build_file_outline(&rel_file, &content, Some(&syms), &empty_graph, per_section_budget);
                    if compacted {
                        any_compacted = true;
                    }
                    total_est_tokens += sec_toks;
                    remaining_budget = remaining_budget.saturating_sub(sec_toks);
                    if let Some(first_sym) = outline["symbols"]
                        .as_array()
                        .and_then(|a| a.iter().find(|s| s["kind"].as_str() == Some("callable")))
                        .and_then(|s| s["qualified_name"].as_str())
                    {
                        next_actions.push(format!(
                            "srcproof_read targets=[\"{rel_file}:{first_sym}\"] flow_map=true{ref_suffix}"
                        ));
                    }
                    sections.push(json!({
                        "target": pt.raw,
                        "file": rel_file,
                        "section_kind": "outline",
                        "total_lines": file_total_lines,
                        "estimated_tokens": sec_toks,
                        "compacted": compacted,
                        "outline": outline,
                    }));
                    continue;
                }

                let sym_opt = match &pt.selector {
                    TargetSelector::Symbol(sym_name) => find_symbol_in_slice(&syms, sym_name, Some(&rel_file)).cloned(),
                    _ => None,
                };
                if matches!(pt.selector, TargetSelector::Symbol(_)) && sym_opt.is_none() {
                    sections.push(json!({
                        "target": pt.raw,
                        "file": rel_file,
                        "error": format!("Symbol not found in `{rel_file}`"),
                    }));
                    continue;
                }

                let (start_line, end_line, enclosing_sym): (u32, u32, Option<SymbolNode>) = match &pt.selector {
                    TargetSelector::WholeFile => (1, file_total_lines.max(1), None),
                    TargetSelector::Line(ln) => {
                        let enc = syms
                            .iter()
                            .filter(|s| s.start_line <= *ln && s.end_line >= *ln)
                            .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
                            .cloned();
                        (
                            ln.saturating_sub(context_lines).max(1),
                            (*ln + context_lines).min(file_total_lines.max(1)),
                            enc,
                        )
                    }
                    TargetSelector::Range(a, b) => {
                        let enc = syms
                            .iter()
                            .filter(|s| s.start_line <= *a && s.end_line >= *a)
                            .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
                            .cloned();
                        (*a, (*b).min(file_total_lines.max(1)), enc)
                    }
                    TargetSelector::Symbol(_) => {
                        let s = sym_opt.as_ref().unwrap();
                        (s.start_line, s.end_line.min(file_total_lines.max(1)), Some(s.clone()))
                    }
                };

                let mut fm_tokens = 0usize;
                let mut fm_compacted = false;
                let flow_map_val = if include_flow_map || want_flow_only {
                    let target_sym = sym_opt.as_ref().or(enclosing_sym.as_ref());
                    if let Some(s) = target_sym {
                        let flow_budget = if want_flow_only {
                            per_section_budget.saturating_sub(30).max(80)
                        } else {
                            ((per_section_budget * 38) / 100)
                                .max(85)
                                .min(per_section_budget.saturating_sub(90).max(85))
                        };
                        let pdgs = pdg_cache.entry(rel_file.clone()).or_insert_with(|| {
                            extract_file_pdgs_from_bytes(&rel_file, content.as_bytes(), Some(&syms), &empty_graph)
                        });
                        pdgs.iter()
                            .find(|p| p.symbol_id == s.id || p.qualified_name == s.qualified_name || p.qualified_name.ends_with(&format!(".{}", s.name)))
                            .map(|pdg| {
                                let fm = build_flow_map_budgeted(pdg, flow_budget);
                                fm_tokens = fm.estimated_tokens;
                                fm_compacted = fm.truncated;
                                serde_json::to_value(fm).unwrap_or(Value::Null)
                            })
                    } else {
                        None
                    }
                } else {
                    None
                };

                let code_budget = per_section_budget.saturating_sub(fm_tokens + 30).max(60);
                let (code_text, omitted_lines, code_compacted) = if want_flow_only && flow_map_val.is_some() {
                    (String::new(), 0usize, false)
                } else {
                    render_numbered_code(&lines_vec, start_line, end_line, code_budget)
                };
                let compacted = code_compacted || fm_compacted;
                if compacted {
                    any_compacted = true;
                }
                let sec_toks = 28 + fm_tokens + estimate_tokens_str(&code_text);
                total_est_tokens += sec_toks;
                remaining_budget = remaining_budget.saturating_sub(sec_toks);

                if let Some(s) = &enclosing_sym {
                    if !include_flow_map && !want_flow_only && next_actions.len() < 3 {
                        next_actions.push(format!(
                            "srcproof_read targets=[\"{rel_file}:{}\"] flow_map=true{ref_suffix}",
                            s.qualified_name
                        ));
                    }
                    if next_actions.len() < 4 {
                        next_actions.push(format!(
                            "srcproof_symbol_context symbol=\"{}\" file=\"{rel_file}\"",
                            s.qualified_name
                        ));
                    }
                }

                sections.push(json!({
                    "target": pt.raw,
                    "file": rel_file,
                    "section_kind": if want_flow_only && flow_map_val.is_some() { "flow_map" } else { "code" },
                    "lines": [start_line, end_line],
                    "total_file_lines": file_total_lines,
                    "estimated_tokens": sec_toks,
                    "compacted": compacted,
                    "omitted_lines": omitted_lines,
                    "enclosing_symbol": enclosing_sym.map(|s| json!({
                        "qualified_name": s.qualified_name,
                        "kind": s.kind,
                        "lines": [s.start_line, s.end_line],
                        "signature": s.signature,
                        "guards": s.guards,
                        "entrypoint": s.entrypoint,
                    })),
                    "code": if code_text.is_empty() { Value::Null } else { Value::String(code_text) },
                    "flow_map": flow_map_val.unwrap_or(Value::Null),
                }));
            }

            next_actions.dedup();
            next_actions.truncate(4);
            return Ok(json!({
                "snapshot": snapshot,
                "git_ref": git_ref,
                "mode": mode,
                "budget_tokens": budget_tokens,
                "estimated_tokens": total_est_tokens,
                "compacted": any_compacted,
                "sections": sections,
                "confidence": match (git_ref.is_some(), include_flow_map || mode == "flow_map") {
                    (true, true) => "exact historical gix blob + historical CFG/PDG static flow map",
                    (true, false) => "exact historical gix blob + historical AST symbols",
                    (false, true) => "exact source text + CFG/PDG static flow map",
                    (false, false) => "exact source text + direct AST outline",
                },
                "caveat": if any_compacted {
                    "Budget enforced strictly across Flow Map + code; raise budget_tokens or narrow targets for full detail."
                } else {
                    "Flow Map is intra-procedural static CFG/def-use; use srcproof_slice or srcproof_chop for inter-procedural causal paths."
                },
                "next_actions": next_actions,
                "cache": CacheStats {
                    enabled: use_cache,
                    path: String::new(),
                    snapshot_hit: true,
                    git_fast_path: true,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                },
            }));
        }
    }

    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let graph = &res.graph;
    let mut pdg_cache: FxHashMap<String, Vec<CallablePdg>> = FxHashMap::default();
    let mut file_text_cache: FxHashMap<String, String> = FxHashMap::default();
    let mut hist_sym_cache: FxHashMap<String, Vec<SymbolNode>> = FxHashMap::default();

    // Structural Compare mode (2 targets!)
    if mode == "compare" {
        if parsed.len() != 2 {
            bail!(
                "srcproof_read mode='compare' requires exactly 2 targets (got {})",
                parsed.len()
            );
        }
        let mut profiles = Vec::new();
        for pt in &parsed {
            let (rel, sym_opt) = resolve_parsed_target_owned(
                &root,
                graph,
                pt,
                git_ref,
                &mut file_text_cache,
                &mut hist_sym_cache,
            )?;
            profiles.push(extract_compare_profile(
                &root,
                graph,
                &rel,
                sym_opt.as_ref(),
                git_ref,
                &mut file_text_cache,
                &mut hist_sym_cache,
                &mut pdg_cache,
            ));
        }
        let left = &profiles[0];
        let right = &profiles[1];

        let guards_diff = diff_string_sets(&left["guards"], &right["guards"]);
        let ann_diff = diff_string_sets(&left["annotations"], &right["annotations"]);
        let callees_diff = diff_string_sets(&left["callees"], &right["callees"]);
        let state_diff = diff_string_sets(&left["state_accesses"], &right["state_accesses"]);

        let mut asymmetry_alerts: Vec<String> = Vec::new();
        let l_guards = left["guards"].as_array().map(|a| a.len()).unwrap_or(0);
        let r_guards = right["guards"].as_array().map(|a| a.len()).unwrap_or(0);
        if (l_guards > 0) != (r_guards > 0) {
            asymmetry_alerts.push(format!(
                "GUARD_ASYMMETRY: left has {} guard(s) while right has {} guard(s)",
                l_guards, r_guards
            ));
        }
        let l_tx = left["annotations"]
            .as_array()
            .map(|a| a.iter().any(|v| v.as_str().unwrap_or("").contains("Transactional")))
            .unwrap_or(false);
        let r_tx = right["annotations"]
            .as_array()
            .map(|a| a.iter().any(|v| v.as_str().unwrap_or("").contains("Transactional")))
            .unwrap_or(false);
        if l_tx != r_tx {
            asymmetry_alerts.push(format!(
                "TX_ASYMMETRY: left @Transactional={l_tx}, right @Transactional={r_tx}"
            ));
        }
        let l_eb = left["execution_boundaries"].as_array().map(|a| a.len()).unwrap_or(0);
        let r_eb = right["execution_boundaries"].as_array().map(|a| a.len()).unwrap_or(0);
        if l_eb != r_eb {
            asymmetry_alerts.push(format!(
                "BOUNDARY_ASYMMETRY: left has {l_eb} execution boundary alert(s), right has {r_eb}"
            ));
        }

        let ref_suffix = git_ref.map(|r| format!(" git_ref=\"{r}\"")).unwrap_or_default();
        let next_actions = vec![format!(
            "srcproof_read targets=[\"{}\", \"{}\"] flow_map=true{ref_suffix}",
            left["label"].as_str().unwrap_or(&parsed[0].raw),
            right["label"].as_str().unwrap_or(&parsed[1].raw),
        )];
        return Ok(json!({
            "snapshot": res.snapshot,
            "git_ref": git_ref,
            "mode": "compare",
            "left": left,
            "right": right,
            "diff": {
                "guards": guards_diff,
                "annotations": ann_diff,
                "callees": callees_diff,
                "state_accesses": state_diff,
            },
            "asymmetry_alerts": asymmetry_alerts,
            "confidence": "structural AST + CFG + graph facts",
            "caveat": "Static comparison of guards, annotations, calls, state accesses, and CFG shape; read both bodies before asserting behavioral equivalence.",
            "next_actions": next_actions,
            "cache": res.cache,
        }));
    }

    let n_targets = parsed.len();
    // Reserve small overhead for top header + footer (~75 tokens) so TOTAL rendered output fits budget_tokens!
    let mut remaining_budget = budget_tokens.saturating_sub(75).max(100);
    let mut total_est_tokens = 75usize;
    let mut any_compacted = false;
    let mut sections: Vec<Value> = Vec::with_capacity(n_targets);
    let mut next_actions: Vec<String> = Vec::new();
    let ref_suffix = git_ref.map(|r| format!(" git_ref=\"{r}\"")).unwrap_or_default();

    for (idx, pt) in parsed.iter().enumerate() {
        let targets_left = n_targets - idx;
        let per_section_budget = (remaining_budget / targets_left).max(100);

        let (rel_file, sym_opt) = match resolve_parsed_target_owned(
            &root,
            graph,
            pt,
            git_ref,
            &mut file_text_cache,
            &mut hist_sym_cache,
        ) {
            Ok(v) => v,
            Err(e) => {
                sections.push(json!({
                    "target": pt.raw,
                    "error": e.to_string(),
                }));
                continue;
            }
        };

        let content = match load_file_text_and_syms(
            &root,
            &rel_file,
            git_ref,
            &mut file_text_cache,
            &mut hist_sym_cache,
        ) {
            Ok(txt) => txt,
            Err(e) => {
                sections.push(json!({
                    "target": pt.raw,
                    "file": rel_file,
                    "error": e.to_string(),
                }));
                continue;
            }
        };
        let lines_vec: Vec<&str> = content.lines().collect();
        let file_total_lines = lines_vec.len() as u32;
        let hist_ov = hist_sym_cache.get(&rel_file).map(|v| v.as_slice());

        let want_outline = mode == "outline"
            || (mode == "auto"
                && matches!(pt.selector, TargetSelector::WholeFile)
                && file_total_lines > 45);
        let want_flow_only = mode == "flow_map";

        if want_outline {
            let (outline, sec_toks, compacted) =
                build_file_outline(&rel_file, &content, hist_ov, graph, per_section_budget);
            if compacted {
                any_compacted = true;
            }
            total_est_tokens += sec_toks;
            remaining_budget = remaining_budget.saturating_sub(sec_toks);

            if let Some(first_sym) = outline["symbols"]
                .as_array()
                .and_then(|a| a.iter().find(|s| s["kind"].as_str() == Some("callable")))
                .and_then(|s| s["qualified_name"].as_str())
            {
                next_actions.push(format!(
                    "srcproof_read targets=[\"{rel_file}:{first_sym}\"] flow_map=true{ref_suffix}"
                ));
            }
            sections.push(json!({
                "target": pt.raw,
                "file": rel_file,
                "section_kind": "outline",
                "total_lines": file_total_lines,
                "estimated_tokens": sec_toks,
                "compacted": compacted,
                "outline": outline,
            }));
            continue;
        }

        let active_syms: &[SymbolNode] = hist_ov.unwrap_or(&graph.symbols);
        let (start_line, end_line, enclosing_sym): (u32, u32, Option<SymbolNode>) = match &pt.selector {
            TargetSelector::WholeFile => (1, file_total_lines.max(1), None),
            TargetSelector::Line(ln) => {
                let enc = active_syms
                    .iter()
                    .filter(|s| s.file == rel_file && s.start_line <= *ln && s.end_line >= *ln)
                    .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
                    .cloned();
                (
                    ln.saturating_sub(context_lines).max(1),
                    (*ln + context_lines).min(file_total_lines.max(1)),
                    enc,
                )
            }
            TargetSelector::Range(a, b) => {
                let enc = active_syms
                    .iter()
                    .filter(|s| s.file == rel_file && s.start_line <= *a && s.end_line >= *a)
                    .min_by_key(|s| s.end_line.saturating_sub(s.start_line))
                    .cloned();
                (*a, (*b).min(file_total_lines.max(1)), enc)
            }
            TargetSelector::Symbol(_) => {
                if let Some(s) = &sym_opt {
                    (s.start_line, s.end_line.min(file_total_lines.max(1)), Some(s.clone()))
                } else {
                    (1, file_total_lines.min(60).max(1), None)
                }
            }
        };

        // Hard-budgeted CFG Flow Map!
        let mut fm_tokens = 0usize;
        let mut fm_compacted = false;
        let flow_map_val = if include_flow_map || want_flow_only {
            let target_sym = sym_opt.as_ref().or(enclosing_sym.as_ref());
            if let Some(s) = target_sym {
                let flow_budget = if want_flow_only {
                    per_section_budget.saturating_sub(30).max(80)
                } else {
                    ((per_section_budget * 38) / 100)
                        .max(85)
                        .min(per_section_budget.saturating_sub(90).max(85))
                };
                let pdgs = pdg_cache.entry(rel_file.clone()).or_insert_with(|| {
                    extract_file_pdgs_from_bytes(&rel_file, content.as_bytes(), hist_ov, graph)
                });
                pdgs.iter()
                    .find(|p| p.symbol_id == s.id || p.qualified_name == s.qualified_name || p.qualified_name.ends_with(&format!(".{}", s.name)))
                    .map(|pdg| {
                        let fm = build_flow_map_budgeted(pdg, flow_budget);
                        fm_tokens = fm.estimated_tokens;
                        fm_compacted = fm.truncated;
                        serde_json::to_value(fm).unwrap_or(Value::Null)
                    })
            } else {
                None
            }
        } else {
            None
        };

        let code_budget = per_section_budget.saturating_sub(fm_tokens + 30).max(60);
        let (code_text, omitted_lines, code_compacted) = if want_flow_only && flow_map_val.is_some() {
            (String::new(), 0usize, false)
        } else {
            render_numbered_code(&lines_vec, start_line, end_line, code_budget)
        };
        let compacted = code_compacted || fm_compacted;
        if compacted {
            any_compacted = true;
        }
        let sec_toks = 28 + fm_tokens + estimate_tokens_str(&code_text);
        total_est_tokens += sec_toks;
        remaining_budget = remaining_budget.saturating_sub(sec_toks);

        if let Some(s) = &enclosing_sym {
            if !include_flow_map && !want_flow_only && next_actions.len() < 3 {
                next_actions.push(format!(
                    "srcproof_read targets=[\"{rel_file}:{}\"] flow_map=true{ref_suffix}",
                    s.qualified_name
                ));
            }
            if next_actions.len() < 4 {
                next_actions.push(format!(
                    "srcproof_symbol_context symbol=\"{}\" file=\"{rel_file}\"",
                    s.qualified_name
                ));
            }
        }

        sections.push(json!({
            "target": pt.raw,
            "file": rel_file,
            "section_kind": if want_flow_only && flow_map_val.is_some() { "flow_map" } else { "code" },
            "lines": [start_line, end_line],
            "total_file_lines": file_total_lines,
            "estimated_tokens": sec_toks,
            "compacted": compacted,
            "omitted_lines": omitted_lines,
            "enclosing_symbol": enclosing_sym.map(|s| json!({
                "qualified_name": s.qualified_name,
                "kind": s.kind,
                "lines": [s.start_line, s.end_line],
                "signature": s.signature,
                "guards": s.guards,
                "entrypoint": s.entrypoint,
            })),
            "code": if code_text.is_empty() { Value::Null } else { Value::String(code_text) },
            "flow_map": flow_map_val.unwrap_or(Value::Null),
        }));
    }

    next_actions.dedup();
    next_actions.truncate(4);

    Ok(json!({
        "snapshot": res.snapshot,
        "git_ref": git_ref,
        "mode": mode,
        "budget_tokens": budget_tokens,
        "estimated_tokens": total_est_tokens,
        "compacted": any_compacted,
        "sections": sections,
        "confidence": match (git_ref.is_some(), include_flow_map || mode == "flow_map") {
            (true, true) => "exact historical gix blob + historical CFG/PDG static flow map",
            (true, false) => "exact historical gix blob + historical AST symbols",
            (false, true) => "exact source text + CFG/PDG static flow map",
            (false, false) => "exact source text + indexed AST outline",
        },
        "caveat": if any_compacted {
            "Budget enforced strictly across Flow Map + code; raise budget_tokens or narrow targets for full detail."
        } else {
            "Flow Map is intra-procedural static CFG/def-use; use srcproof_slice or srcproof_chop for inter-procedural causal paths."
        },
        "next_actions": next_actions,
        "cache": res.cache,
    }))
}

fn resolve_parsed_target_owned(
    root: &Path,
    graph: &ProjectGraph,
    pt: &ParsedTarget,
    git_ref: Option<&str>,
    file_text_cache: &mut FxHashMap<String, String>,
    hist_sym_cache: &mut FxHashMap<String, Vec<SymbolNode>>,
) -> Result<(String, Option<SymbolNode>)> {
    if let Some(fh) = &pt.file_hint {
        let rel = resolve_file_rel(root, graph, fh, git_ref)?;
        match &pt.selector {
            TargetSelector::Symbol(sym_name) => {
                if git_ref.is_some() {
                    let _ = load_file_text_and_syms(root, &rel, git_ref, file_text_cache, hist_sym_cache)?;
                    if let Some(hsyms) = hist_sym_cache.get(&rel) {
                        if let Some(s) = find_symbol_in_slice(hsyms, sym_name, Some(&rel)) {
                            return Ok((rel, Some(s.clone())));
                        }
                    }
                }
                if let Some(s) = find_symbol_in_slice(&graph.symbols, sym_name, Some(&rel)) {
                    return Ok((rel, Some(s.clone())));
                }
                bail!("Symbol `{sym_name}` not found in `{rel}`")
            }
            _ => Ok((rel, None)),
        }
    } else if let TargetSelector::Symbol(sym_name) = &pt.selector {
        let sym = find_symbol_in_slice(&graph.symbols, sym_name, None).ok_or_else(|| {
            anyhow::anyhow!("Symbol `{sym_name}` not found in workspace graph; try `srcproof_explore query=\"{sym_name}\"`")
        })?;
        let rel = sym.file.clone();
        if git_ref.is_some() {
            let _ = load_file_text_and_syms(root, &rel, git_ref, file_text_cache, hist_sym_cache)?;
            if let Some(hsyms) = hist_sym_cache.get(&rel) {
                if let Some(hs) = find_symbol_in_slice(hsyms, sym_name, Some(&rel)) {
                    return Ok((rel, Some(hs.clone())));
                }
            }
        }
        Ok((rel, Some(sym.clone())))
    } else {
        bail!("Unable to resolve target `{}`", pt.raw)
    }
}
