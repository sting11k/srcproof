use crate::datalog::shortest_call_paths;
use crate::types::{LanguageId, ProjectGraph, SymbolNode};
use anyhow::{Result, bail};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;
use tree_sitter::{Node, Parser};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SliceCallSite {
    pub callee_id: Option<String>,
    pub callee_name: String,
    pub arg_vars: Vec<String>,
    pub assigned_to: Option<String>,
}

#[derive(Debug, Clone)]
pub struct StmtNode {
    pub index: usize,
    pub line: u32,
    pub end_line: u32,
    pub text: String,
    pub defs: Vec<String>,
    pub uses: Vec<String>,
    pub ast_ctrl_parents: Vec<usize>,
    pub calls: Vec<SliceCallSite>,
    pub is_return: bool,
    pub is_throw: bool,
}

#[derive(Debug, Clone)]
pub struct CallablePdg {
    pub symbol_id: String,
    pub qualified_name: String,
    pub file: String,
    pub language: LanguageId,
    pub start_line: u32,
    pub end_line: u32,
    pub header_text: String,
    pub params: Vec<String>,
    pub stmts: Vec<StmtNode>,
    /// CFG successor adjacency (indices `0..n`, where `n` is synthetic EXIT node)
    pub cfg_succ: Vec<Vec<usize>>,
    /// Control Dependence parents computed from Post-Dominator Frontier + AST catch headers
    pub cdg_parents: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SliceEntry {
    pub file: String,
    pub symbol: String,
    pub line: u32,
    pub end_line: u32,
    pub text: String,
    pub reason: String,
    pub hop: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnchorInfo {
    pub file: String,
    pub symbol: String,
    pub symbol_id: String,
    pub language: LanguageId,
    pub line: u32,
    pub container_range: [u32; 2],
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SliceCallerCallee {
    pub id: String,
    pub symbol: String,
    pub file: String,
    pub line: u32,
    pub confidence: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnifiedSliceResult {
    pub anchor: AnchorInfo,
    pub direction: String,
    pub interprocedural_depth: usize,
    pub tracked_vars: Vec<String>,
    pub slice_lines: Vec<SliceEntry>,
    pub direct_callers: Vec<SliceCallerCallee>,
    pub direct_callees: Vec<SliceCallerCallee>,
    pub pdg_stats: PdgStats,
    pub truncated: bool,
    pub limitations: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PdgStats {
    pub cfg_nodes: usize,
    pub cfg_edges: usize,
    pub cdg_edges: usize,
    pub algorithm: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChopEndpoint {
    pub file: String,
    pub symbol: String,
    pub symbol_id: String,
    pub line: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BoundaryOnPath {
    pub kind: String,
    pub callable_name: String,
    pub file: String,
    pub line: u32,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProgramChopResult {
    pub connected: bool,
    pub source: ChopEndpoint,
    pub sink: ChopEndpoint,
    pub call_chains: Vec<Vec<String>>,
    pub chop_lines: Vec<SliceEntry>,
    pub execution_boundaries_on_path: Vec<BoundaryOnPath>,
    pub truncated: bool,
    pub limitations: Vec<String>,
}

// =========================================================================
// True Post-Dominator Tree (Cooper-Harvey-Kennedy) & Control Dependence Graph
// =========================================================================

fn compute_cdg_from_cfg(n: usize, cfg_succ: &[Vec<usize>], stmts: &[StmtNode]) -> Vec<Vec<usize>> {
    let exit = n;
    let total = n + 1;
    // Reverse CFG (predecessors of each node in original CFG = successors in reverse CFG)
    let mut rev_succ: Vec<Vec<usize>> = vec![Vec::new(); total];
    for (u, succs) in cfg_succ.iter().enumerate() {
        for &v in succs {
            if v < total {
                rev_succ[v].push(u);
            }
        }
    }

    // Reverse Postorder on reverse CFG starting from EXIT
    let mut visited = vec![false; total];
    let mut postorder = Vec::with_capacity(total);
    fn dfs_rpo(u: usize, rev_succ: &[Vec<usize>], vis: &mut [bool], po: &mut Vec<usize>) {
        vis[u] = true;
        for &v in &rev_succ[u] {
            if !vis[v] {
                dfs_rpo(v, rev_succ, vis, po);
            }
        }
        po.push(u);
    }
    dfs_rpo(exit, &rev_succ, &mut visited, &mut postorder);
    postorder.reverse(); // Now RPO starting at EXIT

    let mut rpo_rank = vec![usize::MAX; total];
    for (rank, &node) in postorder.iter().enumerate() {
        rpo_rank[node] = rank;
    }

    // Cooper-Harvey-Kennedy iterative post-dominator computation
    const UNDEF: usize = usize::MAX;
    let mut ipdom = vec![UNDEF; total];
    ipdom[exit] = exit;

    let intersect = |mut b1: usize, mut b2: usize, ipdom: &[usize], rank: &[usize]| -> usize {
        let mut guard = 0;
        while b1 != b2 && guard < total * 2 {
            guard += 1;
            while rank[b1] > rank[b2] {
                b1 = ipdom[b1];
                if b1 == UNDEF {
                    return exit;
                }
            }
            while rank[b2] > rank[b1] {
                b2 = ipdom[b2];
                if b2 == UNDEF {
                    return exit;
                }
            }
        }
        b1
    };

    let mut changed = true;
    let mut iter_guard = 0;
    while changed && iter_guard < 32 {
        changed = false;
        iter_guard += 1;
        for &b in &postorder {
            if b == exit {
                continue;
            }
            // Predecessors in reverse CFG are successors in original CFG!
            let mut new_ipdom = UNDEF;
            for &succ in &cfg_succ[b] {
                if succ < total && ipdom[succ] != UNDEF {
                    if new_ipdom == UNDEF {
                        new_ipdom = succ;
                    } else {
                        new_ipdom = intersect(succ, new_ipdom, &ipdom, &rpo_rank);
                    }
                }
            }
            if new_ipdom != UNDEF && ipdom[b] != new_ipdom {
                ipdom[b] = new_ipdom;
                changed = true;
            }
        }
    }

    // Ferrante-Ottenstein-Warren Control Dependence Graph from Post-Dominator Tree:
    // For every CFG edge (u -> v), walk cur = v up ipdom until reaching ipdom[u].
    let mut cdg_parents: Vec<Vec<usize>> = vec![Vec::new(); n];
    for u in 0..n {
        if cfg_succ[u].len() < 2 {
            continue;
        }
        let stop = ipdom[u];
        for &v in &cfg_succ[u] {
            let mut cur = v;
            let mut guard = 0;
            while cur != stop && cur != exit && cur != UNDEF && guard < n {
                guard += 1;
                if cur < n && !cdg_parents[cur].contains(&u) {
                    cdg_parents[cur].push(u);
                }
                let next = ipdom[cur];
                if next == cur {
                    break;
                }
                cur = next;
            }
        }
    }

    // Also include explicit AST control headers (preserves `try`/`catch` & nested branches reliably)
    for (i, st) in stmts.iter().enumerate() {
        for &cp in &st.ast_ctrl_parents {
            if cp < n && cp != i && !cdg_parents[i].contains(&cp) {
                cdg_parents[i].push(cp);
            }
        }
    }
    cdg_parents
}

// =========================================================================
// Native Rust Statement + CFG Extractor (Java + TS/Vue + 9 Native Languages)
// =========================================================================

fn node_text<'a>(n: Node<'_>, src: &'a [u8]) -> &'a str {
    n.utf8_text(src).unwrap_or("")
}

fn first_line_trim(text: &str) -> String {
    let first = text.lines().next().unwrap_or(text).trim();
    if first.len() > 140 {
        format!("{}...", &first[..first.floor_char_boundary(137)])
    } else {
        first.to_string()
    }
}

fn collect_field_sensitive_uses(node: Node<'_>, src: &[u8], out: &mut Vec<String>) {
    let mut seen: FxHashSet<String> = out.iter().cloned().collect();
    let mut stack = vec![node];
    while let Some(n) = stack.pop() {
        match n.kind() {
            "field_access" | "member_expression" => {
                let obj = n
                    .child_by_field_name("object")
                    .map(|x| node_text(x, src).trim())
                    .unwrap_or("");
                let fld = n
                    .child_by_field_name("field")
                    .or_else(|| n.child_by_field_name("property"))
                    .map(|x| node_text(x, src).trim())
                    .unwrap_or("");
                if !obj.is_empty() && !fld.is_empty() && obj.chars().all(|c| c.is_alphanumeric() || c == '_') {
                    let fk = format!("{obj}.{fld}");
                    if seen.insert(fk.clone()) {
                        out.push(fk);
                    }
                    if obj != "this" && seen.insert(obj.to_string()) {
                        out.push(obj.to_string());
                    }
                    continue;
                }
            }
            "method_invocation" => {
                // JavaBean / Lombok getter `policy.getDueDate()` -> `policy.dueDate` + `policy`
                if let (Some(obj), Some(name)) = (n.child_by_field_name("object"), n.child_by_field_name("name")) {
                    let obj_t = node_text(obj, src).trim();
                    let mname = node_text(name, src).trim();
                    let argc = n
                        .child_by_field_name("arguments")
                        .map(|a| {
                            let mut c = a.walk();
                            a.named_children(&mut c).count()
                        })
                        .unwrap_or(0);
                    if argc == 0 && obj_t.chars().all(|c| c.is_alphanumeric() || c == '_') && !obj_t.is_empty() {
                        if let Some(rest) = mname.strip_prefix("get").or_else(|| mname.strip_prefix("is")) {
                            if let Some(first) = rest.chars().next() {
                                if first.is_ascii_uppercase() {
                                    let prop = format!("{}{}", first.to_ascii_lowercase(), &rest[first.len_utf8()..]);
                                    let fk = format!("{obj_t}.{prop}");
                                    if seen.insert(fk.clone()) {
                                        out.push(fk);
                                    }
                                    if seen.insert(obj_t.to_string()) {
                                        out.push(obj_t.to_string());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            "identifier" => {
                let id = node_text(n, src);
                if !id.is_empty() && seen.insert(id.to_string()) {
                    out.push(id.to_string());
                }
                continue;
            }
            _ => {}
        }
        let mut c = n.walk();
        for ch in n.named_children(&mut c) {
            stack.push(ch);
        }
    }
}

fn extract_root_ident(node: Node<'_>, src: &[u8]) -> String {
    match node.kind() {
        "identifier" => node_text(node, src).to_string(),
        "field_access" | "member_expression" => {
            if let Some(obj) = node.child_by_field_name("object") {
                if node_text(obj, src) == "this" {
                    return node
                        .child_by_field_name("field")
                        .or_else(|| node.child_by_field_name("property"))
                        .map(|f| format!("this.{}", node_text(f, src)))
                        .unwrap_or_default();
                }
                return extract_root_ident(obj, src);
            }
            String::new()
        }
        "array_access" | "subscript_expression" => node
            .child_by_field_name("array")
            .or_else(|| node.child_by_field_name("object"))
            .map(|x| extract_root_ident(x, src))
            .unwrap_or_default(),
        _ => {
            let mut v = Vec::new();
            collect_field_sensitive_uses(node, src, &mut v);
            v.into_iter().next().unwrap_or_default()
        }
    }
}

fn extract_field_lhs(node: Node<'_>, src: &[u8]) -> Option<(String, Option<String>)> {
    match node.kind() {
        "identifier" => Some((node_text(node, src).to_string(), None)),
        "field_access" | "member_expression" => {
            let obj = node.child_by_field_name("object").map(|x| node_text(x, src).trim()).unwrap_or("");
            let fld = node
                .child_by_field_name("field")
                .or_else(|| node.child_by_field_name("property"))
                .map(|x| node_text(x, src).trim())
                .unwrap_or("");
            if !obj.is_empty() && !fld.is_empty() && obj.chars().all(|c| c.is_alphanumeric() || c == '_') {
                let root_use = if obj == "this" { None } else { Some(obj.to_string()) };
                Some((format!("{obj}.{fld}"), root_use))
            } else {
                let r = extract_root_ident(node, src);
                if r.is_empty() { None } else { Some((r, None)) }
            }
        }
        _ => {
            let r = extract_root_ident(node, src);
            if r.is_empty() { None } else { Some((r, None)) }
        }
    }
}

fn collect_call_sites_ts(
    node: Node<'_>,
    src: &[u8],
    assigned_to: Option<&str>,
    calls_by_line: &FxHashMap<u32, Vec<(String, String)>>,
    out: &mut Vec<SliceCallSite>,
) {
    let mut stack = vec![node];
    while let Some(n) = stack.pop() {
        if matches!(n.kind(), "method_invocation" | "call_expression" | "call" | "object_creation_expression") {
            let line = n.start_position().row as u32 + 1;
            let callee_name = match n.kind() {
                "method_invocation" => {
                    let m = n.child_by_field_name("name").map(|x| node_text(x, src)).unwrap_or("");
                    if let Some(o) = n.child_by_field_name("object") {
                        let ot = node_text(o, src);
                        let short = if ot.len() > 40 { &ot[..ot.floor_char_boundary(40)] } else { ot };
                        format!("{short}.{m}")
                    } else {
                        m.to_string()
                    }
                }
                "object_creation_expression" => n
                    .child_by_field_name("type")
                    .map(|t| format!("new {}", node_text(t, src)))
                    .unwrap_or_default(),
                _ => n
                    .child_by_field_name("function")
                    .map(|f| node_text(f, src).to_string())
                    .unwrap_or_default(),
            };
            let m_tail = callee_name.rsplit('.').next().unwrap_or(&callee_name);
            let mut arg_vars = Vec::new();
            if let Some(args) = n.child_by_field_name("arguments") {
                let mut c = args.walk();
                for a in args.named_children(&mut c) {
                    arg_vars.push(extract_root_ident(a, src));
                }
            }
            let cands = calls_by_line.get(&line).cloned().unwrap_or_default();
            let matched: Vec<(String, String)> = cands
                .into_iter()
                .filter(|(_, ct)| {
                    ct == &callee_name
                        || ct.ends_with(&format!(".{m_tail}"))
                        || ct == m_tail
                        || callee_name.ends_with(ct.as_str())
                })
                .take(3)
                .collect();
            if matched.is_empty() {
                out.push(SliceCallSite {
                    callee_id: None,
                    callee_name,
                    arg_vars,
                    assigned_to: assigned_to.map(|s| s.to_string()),
                });
            } else {
                for (cid, _) in matched {
                    out.push(SliceCallSite {
                        callee_id: Some(cid),
                        callee_name: callee_name.clone(),
                        arg_vars: arg_vars.clone(),
                        assigned_to: assigned_to.map(|s| s.to_string()),
                    });
                }
            }
        }
        // Do not descend into nested anonymous lambdas/functions for outer call sites?
        // Actually for Java `scheduleAfterCommit(key, () -> self.commitManualFieldChangeAsync(...))`,
        // descending into lambdas IS critical so inter-procedural chopping bridges through `() -> ...`!
        let mut c = n.walk();
        for ch in n.named_children(&mut c) {
            stack.push(ch);
        }
    }
}

struct CfgBuilder<'a> {
    src: &'a [u8],
    calls_by_line: &'a FxHashMap<u32, Vec<(String, String)>>,
    stmts: Vec<StmtNode>,
    edges: Vec<(usize, usize)>,
    exit_nodes: Vec<usize>, // stmts that return/throw directly to EXIT
}

impl<'a> CfgBuilder<'a> {
    fn add_stmt(&mut self, stmt: StmtNode) -> usize {
        let idx = self.stmts.len();
        self.stmts.push(StmtNode { index: idx, ..stmt });
        idx
    }

    fn add_edge(&mut self, from: usize, to: usize) {
        if !self.edges.contains(&(from, to)) {
            self.edges.push((from, to));
        }
    }

    /// Recursively builds CFG statements & returns `(entry_node, dangling_exit_nodes)`
    fn build_node(&mut self, node: Node<'_>, ctrl_parents: &[usize]) -> (Option<usize>, Vec<usize>) {
        let kind = node.kind();
        if matches!(kind, "block" | "statement_block" | "compound_statement" | "suite") {
            let mut c = node.walk();
            let children: Vec<Node<'_>> = node.named_children(&mut c).collect();
            return self.build_seq(&children, ctrl_parents);
        }

        let line = node.start_position().row as u32 + 1;
        let end_line = node.end_position().row as u32 + 1;
        let text = first_line_trim(node_text(node, self.src));
        let mut defs = Vec::new();
        let mut uses = Vec::new();
        let mut calls = Vec::new();
        let mut is_return = false;
        let mut is_throw = false;

        match kind {
            "local_variable_declaration" | "lexical_declaration" | "variable_declaration" => {
                let mut c = node.walk();
                for ch in node.named_children(&mut c) {
                    if ch.kind() == "variable_declarator" {
                        let vname = ch.child_by_field_name("name").map(|n| node_text(n, self.src).to_string());
                        if let Some(ref vn) = vname {
                            defs.push(vn.clone());
                        }
                        if let Some(val) = ch.child_by_field_name("value") {
                            collect_field_sensitive_uses(val, self.src, &mut uses);
                            collect_call_sites_ts(val, self.src, vname.as_deref(), self.calls_by_line, &mut calls);
                        }
                    }
                }
                let idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return, is_throw,
                });
                return (Some(idx), vec![idx]);
            }
            "let_declaration" => {
                let vname = node
                    .child_by_field_name("pattern")
                    .map(|p| extract_root_ident(p, self.src))
                    .filter(|s| !s.is_empty());
                if let Some(ref vn) = vname {
                    defs.push(vn.clone());
                }
                if let Some(val) = node.child_by_field_name("value") {
                    if matches!(val.kind(), "if_expression" | "match_expression") {
                        if let Some(cond) = val.child_by_field_name("condition").or_else(|| val.child_by_field_name("value")) {
                            collect_field_sensitive_uses(cond, self.src, &mut uses);
                        }
                        let cond_idx = self.add_stmt(StmtNode {
                            index: 0, line, end_line, text, defs, uses,
                            ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return: false, is_throw: false,
                        });
                        let mut next_cp = ctrl_parents.to_vec();
                        next_cp.push(cond_idx);
                        let mut exits = Vec::new();
                        if val.kind() == "if_expression" {
                            if let Some(cons) = val.child_by_field_name("consequence") {
                                let (te, tx) = self.build_node(cons, &next_cp);
                                if let Some(e) = te {
                                    self.add_edge(cond_idx, e);
                                    exits.extend(tx);
                                }
                            }
                            if let Some(alt) = val.child_by_field_name("alternative") {
                                let target = if alt.kind() == "else_clause" { alt.named_child(0).unwrap_or(alt) } else { alt };
                                let (ae, ax) = self.build_node(target, &next_cp);
                                if let Some(e) = ae {
                                    self.add_edge(cond_idx, e);
                                    exits.extend(ax);
                                }
                            } else {
                                exits.push(cond_idx);
                            }
                        } else if let Some(body) = val.child_by_field_name("body") {
                            let mut c = body.walk();
                            for arm in body.named_children(&mut c) {
                                if let Some(v) = arm.child_by_field_name("value") {
                                    let (ae, ax) = self.build_node(v, &next_cp);
                                    if let Some(e) = ae {
                                        self.add_edge(cond_idx, e);
                                        exits.extend(ax);
                                    }
                                }
                            }
                            if exits.is_empty() {
                                exits.push(cond_idx);
                            }
                        }
                        return (Some(cond_idx), exits);
                    }
                    collect_field_sensitive_uses(val, self.src, &mut uses);
                    collect_call_sites_ts(val, self.src, vname.as_deref(), self.calls_by_line, &mut calls);
                }
                let idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return, is_throw,
                });
                return (Some(idx), vec![idx]);
            }
            "expression_statement" => {
                let expr = node.named_child(0).unwrap_or(node);
                if matches!(
                    expr.kind(),
                    "if_expression"
                        | "match_expression"
                        | "while_expression"
                        | "for_expression"
                        | "loop_expression"
                        | "return_expression"
                ) {
                    return self.build_node(expr, ctrl_parents);
                }
                if expr.kind() == "assignment_expression" || expr.kind() == "augmented_assignment_expression" {
                    let lhs = expr.child_by_field_name("left");
                    let rhs = expr.child_by_field_name("right");
                    let assigned = lhs.and_then(|l| extract_field_lhs(l, self.src));
                    let assigned_name = assigned.as_ref().map(|(d, _)| d.clone());
                    if let Some((d, root_u)) = assigned {
                        defs.push(d);
                        if let Some(ru) = root_u {
                            uses.push(ru);
                        }
                    }
                    if let Some(r) = rhs {
                        collect_field_sensitive_uses(r, self.src, &mut uses);
                        collect_call_sites_ts(r, self.src, assigned_name.as_deref(), self.calls_by_line, &mut calls);
                    }
                } else {
                    // Field-sensitive Java setter (`policy.setDueDate(x)`) & collection mutator (`list.add(x)`)
                    if expr.kind() == "method_invocation" {
                        if let (Some(obj), Some(mn)) = (expr.child_by_field_name("object"), expr.child_by_field_name("name")) {
                            let mname = node_text(mn, self.src);
                            let root = extract_root_ident(obj, self.src);
                            if !root.is_empty() {
                                if let Some(rest) = mname.strip_prefix("set") {
                                    if let Some(first) = rest.chars().next() {
                                        if first.is_ascii_uppercase() {
                                            let prop = format!("{}{}", first.to_ascii_lowercase(), &rest[first.len_utf8()..]);
                                            defs.push(format!("{root}.{prop}"));
                                            uses.push(root.clone());
                                        }
                                    }
                                } else if matches!(mname, "add" | "addAll" | "put" | "putAll" | "remove" | "clear" | "push" | "pop" | "splice" | "append") {
                                    defs.push(root);
                                }
                            }
                        }
                    }
                    collect_field_sensitive_uses(expr, self.src, &mut uses);
                    collect_call_sites_ts(expr, self.src, None, self.calls_by_line, &mut calls);
                }
                let idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return, is_throw,
                });
                return (Some(idx), vec![idx]);
            }
            "return_statement" | "return_expression" => {
                is_return = true;
                collect_field_sensitive_uses(node, self.src, &mut uses);
                collect_call_sites_ts(node, self.src, None, self.calls_by_line, &mut calls);
                let idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return, is_throw,
                });
                self.exit_nodes.push(idx);
                return (Some(idx), Vec::new());
            }
            "throw_statement" | "raise_statement" | "throw_expression" => {
                is_throw = true;
                collect_field_sensitive_uses(node, self.src, &mut uses);
                collect_call_sites_ts(node, self.src, None, self.calls_by_line, &mut calls);
                let idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return, is_throw,
                });
                self.exit_nodes.push(idx);
                return (Some(idx), Vec::new());
            }
            "if_statement" | "if_expression" => {
                if let Some(cond) = node.child_by_field_name("condition") {
                    collect_field_sensitive_uses(cond, self.src, &mut uses);
                    collect_call_sites_ts(cond, self.src, None, self.calls_by_line, &mut calls);
                }
                let cond_idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return: false, is_throw: false,
                });
                let mut next_cp = ctrl_parents.to_vec();
                next_cp.push(cond_idx);
                let mut exits = Vec::new();
                if let Some(cons) = node.child_by_field_name("consequence") {
                    let (t_entry, t_exits) = self.build_node(cons, &next_cp);
                    if let Some(te) = t_entry {
                        self.add_edge(cond_idx, te);
                        exits.extend(t_exits);
                    } else {
                        exits.push(cond_idx);
                    }
                } else {
                    exits.push(cond_idx);
                }
                if let Some(alt) = node.child_by_field_name("alternative") {
                    let target = if alt.kind() == "else_clause" {
                        alt.named_child(0).unwrap_or(alt)
                    } else {
                        alt
                    };
                    let (e_entry, e_exits) = self.build_node(target, &next_cp);
                    if let Some(ee) = e_entry {
                        self.add_edge(cond_idx, ee);
                        exits.extend(e_exits);
                    } else {
                        exits.push(cond_idx);
                    }
                } else {
                    exits.push(cond_idx);
                }
                return (Some(cond_idx), exits);
            }
            "while_statement"
            | "for_statement"
            | "enhanced_for_statement"
            | "for_in_statement"
            | "for_of_statement"
            | "while_expression"
            | "for_expression"
            | "loop_expression" => {
                if let Some(cond) = node
                    .child_by_field_name("condition")
                    .or_else(|| node.child_by_field_name("value"))
                    .or_else(|| node.child_by_field_name("right"))
                {
                    collect_field_sensitive_uses(cond, self.src, &mut uses);
                    collect_call_sites_ts(cond, self.src, None, self.calls_by_line, &mut calls);
                }
                if let Some(name) = node
                    .child_by_field_name("name")
                    .or_else(|| node.child_by_field_name("pattern"))
                    .or_else(|| node.child_by_field_name("left"))
                {
                    let dn = extract_root_ident(name, self.src);
                    if !dn.is_empty() {
                        defs.push(dn);
                    }
                }
                let hdr_idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return: false, is_throw: false,
                });
                let mut next_cp = ctrl_parents.to_vec();
                next_cp.push(hdr_idx);
                if let Some(body) = node.child_by_field_name("body") {
                    let (b_entry, b_exits) = self.build_node(body, &next_cp);
                    if let Some(be) = b_entry {
                        self.add_edge(hdr_idx, be);
                        for bx in b_exits {
                            self.add_edge(bx, hdr_idx); // loop back-edge!
                        }
                    }
                }
                return (Some(hdr_idx), vec![hdr_idx]);
            }
            "try_statement" | "try_with_resources_statement" => {
                let try_idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return: false, is_throw: false,
                });
                let mut next_cp = ctrl_parents.to_vec();
                next_cp.push(try_idx);
                let mut exits = Vec::new();
                if let Some(body) = node.child_by_field_name("body") {
                    let (b_entry, b_exits) = self.build_node(body, &next_cp);
                    if let Some(be) = b_entry {
                        self.add_edge(try_idx, be);
                        exits.extend(b_exits);
                    }
                }
                let mut c = node.walk();
                let children: Vec<Node<'_>> = node.named_children(&mut c).collect();
                let mut finally_node = None;
                for ch in children {
                    if ch.kind() == "catch_clause" {
                        let cl = ch.start_position().row as u32 + 1;
                        let ce = ch.end_position().row as u32 + 1;
                        let ct = first_line_trim(node_text(ch, self.src));
                        let mut cdefs = Vec::new();
                        let mut cc = ch.walk();
                        let mut catch_body = None;
                        for part in ch.named_children(&mut cc) {
                            if part.kind() == "catch_formal_parameter" || part.kind() == "identifier" {
                                if let Some(pn) = part.child_by_field_name("name") {
                                    cdefs.push(node_text(pn, self.src).to_string());
                                } else {
                                    let tok = node_text(part, self.src).split_whitespace().last().unwrap_or("");
                                    if !tok.is_empty() {
                                        cdefs.push(tok.to_string());
                                    }
                                }
                            } else if part.kind() == "block" || part.kind() == "statement_block" {
                                catch_body = Some(part);
                            }
                        }
                        let catch_idx = self.add_stmt(StmtNode {
                            index: 0, line: cl, end_line: ce, text: ct, defs: cdefs, uses: Vec::new(),
                            ast_ctrl_parents: next_cp.clone(), calls: Vec::new(), is_return: false, is_throw: false,
                        });
                        self.add_edge(try_idx, catch_idx);
                        let mut c_cp = next_cp.clone();
                        c_cp.push(catch_idx);
                        if let Some(cb) = catch_body {
                            let (cb_entry, cb_exits) = self.build_node(cb, &c_cp);
                            if let Some(cbe) = cb_entry {
                                self.add_edge(catch_idx, cbe);
                                exits.extend(cb_exits);
                            } else {
                                exits.push(catch_idx);
                            }
                        } else {
                            exits.push(catch_idx);
                        }
                    } else if ch.kind() == "finally_clause" {
                        finally_node = Some(ch);
                    }
                }
                if let Some(fin) = finally_node {
                    if let Some(fb) = fin.named_child(0) {
                        let (f_entry, f_exits) = self.build_node(fb, &next_cp);
                        if let Some(fe) = f_entry {
                            for ex_n in exits {
                                self.add_edge(ex_n, fe);
                            }
                            return (Some(try_idx), f_exits);
                        }
                    }
                }
                return (Some(try_idx), exits);
            }
            "switch_expression" | "switch_statement" | "match_expression" => {
                if let Some(cond) = node.child_by_field_name("condition").or_else(|| node.child_by_field_name("value")) {
                    collect_field_sensitive_uses(cond, self.src, &mut uses);
                }
                let sw_idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return: false, is_throw: false,
                });
                let mut next_cp = ctrl_parents.to_vec();
                next_cp.push(sw_idx);
                let mut exits = vec![sw_idx];
                if let Some(body) = node.child_by_field_name("body") {
                    let mut c = body.walk();
                    for grp in body.named_children(&mut c) {
                        if grp.kind() == "match_arm" {
                            if let Some(v) = grp.child_by_field_name("value") {
                                let (ge, gx) = self.build_node(v, &next_cp);
                                if let Some(entry) = ge {
                                    self.add_edge(sw_idx, entry);
                                    exits.extend(gx);
                                }
                            }
                            continue;
                        }
                        let mut gc = grp.walk();
                        let stmts: Vec<Node<'_>> = grp
                            .named_children(&mut gc)
                            .filter(|n| !n.kind().contains("label") && n.kind() != "switch_label")
                            .collect();
                        let (ge, gx) = self.build_seq(&stmts, &next_cp);
                        if let Some(entry) = ge {
                            self.add_edge(sw_idx, entry);
                            exits.extend(gx);
                        }
                    }
                }
                return (Some(sw_idx), exits);
            }
            _ => {
                if kind.contains("comment") {
                    return (None, Vec::new());
                }
                collect_field_sensitive_uses(node, self.src, &mut uses);
                collect_call_sites_ts(node, self.src, None, self.calls_by_line, &mut calls);
                let idx = self.add_stmt(StmtNode {
                    index: 0, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl_parents.to_vec(), calls, is_return, is_throw,
                });
                return (Some(idx), vec![idx]);
            }
        }
    }

    fn build_seq(&mut self, nodes: &[Node<'_>], ctrl_parents: &[usize]) -> (Option<usize>, Vec<usize>) {
        let mut first_entry: Option<usize> = None;
        let mut prev_exits: Vec<usize> = Vec::new();
        for &n in nodes {
            let (entry, exits) = self.build_node(n, ctrl_parents);
            if let Some(e) = entry {
                if first_entry.is_none() {
                    first_entry = Some(e);
                }
                for pe in prev_exits {
                    self.add_edge(pe, e);
                }
                prev_exits = exits;
            }
        }
        (first_entry, prev_exits)
    }

    fn finalize(self, meta: (String, String, String, LanguageId, u32, u32, String, Vec<String>), dangling: Vec<usize>) -> CallablePdg {
        let n = self.stmts.len();
        let exit = n;
        let mut cfg_succ: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
        for (u, v) in self.edges {
            if u < n && v <= n && !cfg_succ[u].contains(&v) {
                cfg_succ[u].push(v);
            }
        }
        for ex in dangling.into_iter().chain(self.exit_nodes.into_iter()) {
            if ex < n && !cfg_succ[ex].contains(&exit) {
                cfg_succ[ex].push(exit);
            }
        }
        // Ensure every node without outgoing edges connects to EXIT so post-dominator tree is well-rooted
        for u in 0..n {
            if cfg_succ[u].is_empty() {
                cfg_succ[u].push(exit);
            }
        }
        let cdg_parents = compute_cdg_from_cfg(n, &cfg_succ, &self.stmts);
        CallablePdg {
            symbol_id: meta.0,
            qualified_name: meta.1,
            file: meta.2,
            language: meta.3,
            start_line: meta.4,
            end_line: meta.5,
            header_text: meta.6,
            params: meta.7,
            stmts: self.stmts,
            cfg_succ,
            cdg_parents,
        }
    }
}

fn tree_sitter_language_for(lang: LanguageId) -> Option<tree_sitter::Language> {
    match lang {
        LanguageId::Java => Some(tree_sitter_java::LANGUAGE.into()),
        LanguageId::Python => Some(tree_sitter_python::LANGUAGE.into()),
        LanguageId::Go => Some(tree_sitter_go::LANGUAGE.into()),
        LanguageId::Rust => Some(tree_sitter_rust::LANGUAGE.into()),
        LanguageId::Csharp => Some(tree_sitter_c_sharp::LANGUAGE.into()),
        LanguageId::Kotlin => Some(tree_sitter_kotlin_ng::LANGUAGE.into()),
        LanguageId::Cpp => Some(tree_sitter_cpp::LANGUAGE.into()),
        LanguageId::C => Some(tree_sitter_c::LANGUAGE.into()),
        LanguageId::Php => Some(tree_sitter_php::LANGUAGE_PHP.into()),
        LanguageId::Ruby => Some(tree_sitter_ruby::LANGUAGE.into()),
        LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue => None,
    }
}

/// Extracts native Rust CFG+CDG+PDG for every callable in `rel_file` from disk.
pub fn extract_file_pdgs(root: &Path, rel_file: &str, graph: &ProjectGraph) -> Vec<CallablePdg> {
    let abs = root.join(rel_file);
    let Ok(raw_bytes) = fs::read(&abs) else {
        return Vec::new();
    };
    extract_file_pdgs_from_bytes(rel_file, &raw_bytes, None, graph)
}

/// Extracts native Rust CFG+CDG+PDG directly from in-memory bytes (used for both disk files and historical `gix` blobs!).
pub fn extract_file_pdgs_from_bytes(
    rel_file: &str,
    raw_bytes: &[u8],
    override_syms: Option<&[SymbolNode]>,
    graph: &ProjectGraph,
) -> Vec<CallablePdg> {
    let lang = graph
        .file_languages
        .get(rel_file)
        .copied()
        .or_else(|| LanguageId::from_extension(rel_file))
        .unwrap_or(LanguageId::Java);

    // Pre-index calls from graph for this file
    let mut calls_by_line: FxHashMap<u32, Vec<(String, String)>> = FxHashMap::default();
    if override_syms.is_none() {
        for edge in &graph.calls {
            if edge.file == rel_file {
                let entry = calls_by_line.entry(edge.line).or_default();
                if edge.confidence == "exact" || edge.confidence == "bytecode" {
                    entry.insert(0, (edge.to_id.clone(), edge.callee_text.clone()));
                } else {
                    entry.push((edge.to_id.clone(), edge.callee_text.clone()));
                }
            }
        }
    }

    let file_syms: Vec<&SymbolNode> = if let Some(ov) = override_syms {
        ov.iter()
            .filter(|s| s.kind == "callable" || s.kind == "test")
            .collect()
    } else {
        graph
            .symbols
            .iter()
            .filter(|s| s.file == rel_file && (s.kind == "callable" || s.kind == "test"))
            .collect()
    };

    if matches!(lang, LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue) {
        return crate::lang::ts_vue::extract_ts_vue_pdgs(rel_file, &raw_bytes, lang, &file_syms, &calls_by_line);
    }

    let Some(ts_lang) = tree_sitter_language_for(lang) else {
        return Vec::new();
    };
    let mut parser = Parser::new();
    if parser.set_language(&ts_lang).is_err() {
        return Vec::new();
    }
    let Some(tree) = parser.parse(&raw_bytes, None) else {
        return Vec::new();
    };

    let mut out = Vec::new();
    let mut stack = vec![(tree.root_node(), Option::<String>::None)];
    while let Some((node, owner_cls)) = stack.pop() {
        let kind = node.kind();
        let next_owner = if matches!(
            kind,
            "class_declaration" | "interface_declaration" | "enum_declaration" | "record_declaration"
                | "class_definition" | "struct_item" | "impl_item"
        ) {
            node.child_by_field_name("name")
                .or_else(|| node.child_by_field_name("type"))
                .map(|n| node_text(n, &raw_bytes).to_string())
                .or(owner_cls.clone())
        } else {
            owner_cls.clone()
        };

        if matches!(
            kind,
            "method_declaration" | "constructor_declaration" | "function_definition"
                | "function_declaration" | "function_item" | "method_definition"
        ) {
            if let Some(body) = node.child_by_field_name("body") {
                let start = node.start_position().row as u32 + 1;
                let end = node.end_position().row as u32 + 1;
                let raw_name = if kind == "constructor_declaration" {
                    "constructor".to_string()
                } else {
                    node.child_by_field_name("name")
                        .map(|n| node_text(n, &raw_bytes).to_string())
                        .unwrap_or_else(|| "<anon>".to_string())
                };
                let qname = match &owner_cls {
                    Some(c) if kind != "function_declaration" && kind != "function_item" => {
                        format!("{c}.{raw_name}")
                    }
                    _ => raw_name.clone(),
                };
                let matched_sym = file_syms
                    .iter()
                    .find(|s| s.start_line == start && s.end_line == end)
                    .or_else(|| {
                        file_syms.iter().find(|s| {
                            s.qualified_name == qname
                                && (s.start_line as i64 - start as i64).abs() <= 2
                        })
                    })
                    .or_else(|| file_syms.iter().find(|s| (s.start_line as i64 - start as i64).abs() <= 1));

                let sym_id = matched_sym
                    .map(|s| s.id.clone())
                    .unwrap_or_else(|| format!("{rel_file}::{qname}@{start}"));
                let final_qname = matched_sym
                    .map(|s| s.qualified_name.clone())
                    .unwrap_or(qname);

                let mut params = Vec::new();
                if let Some(ps) = node.child_by_field_name("parameters") {
                    let mut pc = ps.walk();
                    for p in ps.named_children(&mut pc) {
                        if let Some(pn) = p.child_by_field_name("name") {
                            params.push(node_text(pn, &raw_bytes).to_string());
                        } else if p.kind() == "identifier" {
                            params.push(node_text(p, &raw_bytes).to_string());
                        }
                    }
                }
                let header_text = node_text(node, &raw_bytes)
                    .lines()
                    .find(|l| !l.trim().starts_with('@'))
                    .unwrap_or("")
                    .trim()
                    .trim_end_matches('{')
                    .trim()
                    .to_string();

                let mut builder = CfgBuilder {
                    src: &raw_bytes,
                    calls_by_line: &calls_by_line,
                    stmts: Vec::new(),
                    edges: Vec::new(),
                    exit_nodes: Vec::new(),
                };
                let (_, dangling) = builder.build_node(body, &[]);
                let pdg = builder.finalize(
                    (sym_id, final_qname, rel_file.to_string(), lang, start, end, header_text, params),
                    dangling,
                );
                out.push(pdg);
            }
        }

        let mut c = node.walk();
        let children: Vec<Node<'_>> = node.named_children(&mut c).collect();
        for ch in children.into_iter().rev() {
            stack.push((ch, next_owner.clone()));
        }
    }
    out
}

/// Exposed helper so `ts_vue.rs` can share the exact same Cooper-Harvey-Kennedy CDG engine!
pub fn build_pdg_from_stmts(
    symbol_id: String,
    qualified_name: String,
    file: String,
    language: LanguageId,
    start_line: u32,
    end_line: u32,
    header_text: String,
    params: Vec<String>,
    stmts: Vec<StmtNode>,
) -> CallablePdg {
    let n = stmts.len();
    let exit = n;
    let mut cfg_succ: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    for i in 0..n {
        if stmts[i].is_return || stmts[i].is_throw {
            cfg_succ[i].push(exit);
        } else if i + 1 < n {
            cfg_succ[i].push(i + 1);
            // If statement has children under it, also allow skip edge for post-dominator CDG accuracy
            if stmts[i + 1].ast_ctrl_parents.contains(&i) {
                let mut after = i + 1;
                while after < n && stmts[after].ast_ctrl_parents.contains(&i) {
                    after += 1;
                }
                let target = if after < n { after } else { exit };
                if !cfg_succ[i].contains(&target) {
                    cfg_succ[i].push(target);
                }
            }
        } else {
            cfg_succ[i].push(exit);
        }
    }
    let cdg_parents = compute_cdg_from_cfg(n, &cfg_succ, &stmts);
    CallablePdg {
        symbol_id,
        qualified_name,
        file,
        language,
        start_line,
        end_line,
        header_text,
        params,
        stmts,
        cfg_succ,
        cdg_parents,
    }
}

// =========================================================================
// Field-Sensitive Intra-Procedural PDG Slicing & HRB 2-Pass Inter-Procedural
// =========================================================================

fn def_matches_tracked(def_var: &str, tracked: &FxHashSet<String>) -> bool {
    if tracked.contains(def_var) {
        return true;
    }
    if let Some((root, _)) = def_var.split_once('.') {
        if tracked.contains(root) {
            let prefix = format!("{root}.");
            let has_sibling = tracked.iter().any(|t| t.starts_with(&prefix));
            return !has_sibling;
        }
    }
    false
}

fn use_matches_forward(st: &StmtNode, fwd_vars: &FxHashSet<String>) -> bool {
    if st.uses.iter().any(|u| fwd_vars.contains(u)) {
        return true;
    }
    for fv in fwd_vars {
        if let Some((root, _)) = fv.split_once('.') {
            if root == "this" {
                continue;
            }
            let pref = format!("{root}.");
            if st.is_return && st.uses.iter().any(|u| u == root) && !st.uses.iter().any(|u| u.starts_with(&pref)) {
                return true;
            }
            if st.calls.iter().any(|c| c.arg_vars.iter().any(|a| a == root)) {
                return true;
            }
        }
    }
    false
}

struct IntraSlice {
    entries: Vec<SliceEntry>,
    tracked_vars: FxHashSet<String>,
    fwd_vars: FxHashSet<String>,
    included_indices: FxHashSet<usize>,
    touched_param_indices: FxHashSet<usize>,
    reached_return: bool,
}

fn run_intra_pdg(
    pdg: &CallablePdg,
    anchor_indices: &[usize],
    seed_vars: Option<&FxHashSet<String>>,
    direction: &str,
    hop: usize,
    reason_override: Option<&str>,
) -> IntraSlice {
    let mut included: FxHashMap<usize, String> = FxHashMap::default();
    let mut tracked_vars: FxHashSet<String> = seed_vars.cloned().unwrap_or_default();
    let mut fwd_vars: FxHashSet<String> = seed_vars.cloned().unwrap_or_default();

    if pdg.stmts.is_empty() {
        return IntraSlice {
            entries: Vec::new(),
            tracked_vars,
            fwd_vars,
            included_indices: FxHashSet::default(),
            touched_param_indices: FxHashSet::default(),
            reached_return: false,
        };
    }

    let add_cdg_parents = |idx: usize,
                           inc: &mut FxHashMap<usize, String>,
                           tv: &mut FxHashSet<String>,
                           ro: Option<&str>| {
        let mut q = vec![idx];
        while let Some(cur) = q.pop() {
            for &cp in &pdg.cdg_parents[cur] {
                if !inc.contains_key(&cp) {
                    inc.insert(cp, ro.unwrap_or("control").to_string());
                    for u in &pdg.stmts[cp].uses {
                        tv.insert(u.clone());
                    }
                    q.push(cp);
                }
            }
        }
    };

    for &idx in anchor_indices {
        if let Some(st) = pdg.stmts.get(idx) {
            included.insert(idx, reason_override.unwrap_or("anchor").to_string());
            if seed_vars.map(|s| s.is_empty()).unwrap_or(true) {
                for u in &st.uses {
                    tracked_vars.insert(u.clone());
                }
                for d in &st.defs {
                    tracked_vars.insert(d.clone());
                }
                if !st.defs.is_empty() {
                    for d in &st.defs {
                        fwd_vars.insert(d.clone());
                    }
                } else {
                    for u in &st.uses {
                        fwd_vars.insert(u.clone());
                    }
                }
            }
            add_cdg_parents(idx, &mut included, &mut tracked_vars, reason_override);
        }
    }

    let max_anchor = anchor_indices.iter().copied().max().unwrap_or(pdg.stmts.len() - 1);
    let min_anchor = anchor_indices.iter().copied().min().unwrap_or(0);

    if direction == "backward" || direction == "both" {
        let mut changed = true;
        let mut guard = 0;
        while changed && guard < 16 {
            changed = false;
            guard += 1;
            for i in (0..max_anchor).rev() {
                if included.contains_key(&i) {
                    continue;
                }
                let st = &pdg.stmts[i];
                if st.defs.iter().any(|d| def_matches_tracked(d, &tracked_vars)) {
                    included.insert(i, reason_override.unwrap_or("def").to_string());
                    for u in &st.uses {
                        tracked_vars.insert(u.clone());
                    }
                    add_cdg_parents(i, &mut included, &mut tracked_vars, reason_override);
                    changed = true;
                }
            }
        }
    }

    if direction == "forward" || direction == "both" {
        let mut changed = true;
        let mut guard = 0;
        while changed && guard < 16 {
            changed = false;
            guard += 1;
            for i in min_anchor..pdg.stmts.len() {
                if included.contains_key(&i) {
                    continue;
                }
                let st = &pdg.stmts[i];
                if use_matches_forward(st, &fwd_vars) {
                    included.insert(i, reason_override.unwrap_or("use").to_string());
                    for d in &st.defs {
                        fwd_vars.insert(d.clone());
                        tracked_vars.insert(d.clone());
                    }
                    add_cdg_parents(i, &mut included, &mut tracked_vars, reason_override);
                    changed = true;
                }
            }
        }
    }

    let mut touched_param_indices = FxHashSet::default();
    for (pidx, p) in pdg.params.iter().enumerate() {
        let pref = format!("{p}.");
        if tracked_vars.contains(p)
            || fwd_vars.contains(p)
            || tracked_vars.iter().any(|v| v.starts_with(&pref))
            || fwd_vars.iter().any(|v| v.starts_with(&pref))
        {
            touched_param_indices.insert(pidx);
        }
    }

    let mut entries = Vec::new();
    if !touched_param_indices.is_empty() || hop > 0 {
        entries.push(SliceEntry {
            file: pdg.file.clone(),
            symbol: pdg.qualified_name.clone(),
            line: pdg.start_line,
            end_line: pdg.start_line,
            text: pdg.header_text.clone(),
            reason: reason_override.unwrap_or("param").to_string(),
            hop,
        });
    }

    let mut sorted_idx: Vec<usize> = included.keys().copied().collect();
    sorted_idx.sort();
    let mut reached_return = false;
    for idx in &sorted_idx {
        let st = &pdg.stmts[*idx];
        if st.is_return {
            reached_return = true;
        }
        entries.push(SliceEntry {
            file: pdg.file.clone(),
            symbol: pdg.qualified_name.clone(),
            line: st.line,
            end_line: st.end_line,
            text: st.text.clone(),
            reason: included[idx].clone(),
            hop,
        });
    }

    IntraSlice {
        entries,
        tracked_vars,
        fwd_vars,
        included_indices: sorted_idx.into_iter().collect(),
        touched_param_indices,
        reached_return,
    }
}

fn find_stmt_at_line(pdg: &CallablePdg, line: Option<u32>, fallback_last: bool) -> usize {
    if pdg.stmts.is_empty() {
        return 0;
    }
    let Some(ln) = line else {
        return if fallback_last { pdg.stmts.len() - 1 } else { 0 };
    };
    let mut best_dist = u64::MAX;
    let mut best = 0;
    for s in &pdg.stmts {
        let inside = s.line <= ln && ln <= s.end_line;
        let dist = if inside {
            (s.end_line - s.line) as u64
        } else {
            (s.line as i64 - ln as i64).unsigned_abs() + 1000
        };
        if dist < best_dist {
            best_dist = dist;
            best = s.index;
        }
    }
    best
}

struct PdgFileCache<'a> {
    root: &'a Path,
    graph: &'a ProjectGraph,
    cache: FxHashMap<String, Vec<CallablePdg>>,
    sym_by_id: FxHashMap<String, SymbolNode>,
}

impl<'a> PdgFileCache<'a> {
    fn new(root: &'a Path, graph: &'a ProjectGraph) -> Self {
        let sym_by_id = graph
            .symbols
            .iter()
            .map(|s| (s.id.clone(), s.clone()))
            .collect();
        Self {
            root,
            graph,
            cache: FxHashMap::default(),
            sym_by_id,
        }
    }

    fn get_file(&mut self, rel: &str) -> &[CallablePdg] {
        if !self.cache.contains_key(rel) {
            let pdgs = extract_file_pdgs(self.root, rel, self.graph);
            self.cache.insert(rel.to_string(), pdgs);
        }
        &self.cache[rel]
    }

    fn get_by_id(&mut self, sym_id: &str) -> Option<CallablePdg> {
        let sym = self.sym_by_id.get(sym_id)?.clone();
        let list = self.get_file(&sym.file);
        list.iter()
            .find(|c| c.symbol_id == sym_id)
            .or_else(|| {
                list.iter()
                    .find(|c| c.qualified_name == sym.qualified_name && c.start_line == sym.start_line)
            })
            .cloned()
    }
}

/// HRB 2-Pass Context-Sensitive Inter-Procedural Slicing (`srcproof_slice`).
/// Pass 1 ascends into callers without descending into sibling callees (no unrealizable paths);
/// Pass 2 descends into callees without ascending back into callers.
pub fn run_hrb_slice(
    root: &Path,
    graph: &ProjectGraph,
    rel_file: &str,
    line: Option<u32>,
    lines: Option<&[u32]>,
    symbol: Option<&str>,
    direction: &str,
    interprocedural_depth: usize,
    max_lines: usize,
) -> Result<UnifiedSliceResult> {
    let max_depth = interprocedural_depth.min(3);
    let max_lines = max_lines.clamp(10, 250);
    let mut loader = PdgFileCache::new(root, graph);

    let resolved_file: String = if rel_file.is_empty() {
        if let Some(sym_q) = symbol {
            graph
                .symbols
                .iter()
                .find(|s| {
                    s.kind == "callable"
                        && (s.id == sym_q
                            || s.qualified_name == sym_q
                            || s.qualified_name.ends_with(&format!(".{sym_q}"))
                            || s.name == sym_q)
                })
                .map(|s| s.file.clone())
                .ok_or_else(|| anyhow::anyhow!("Could not resolve symbol '{sym_q}' to a file"))?
        } else {
            bail!("srcproof_slice requires 'file' or 'symbol'");
        }
    } else {
        rel_file.to_string()
    };

    let file_pdgs = loader.get_file(&resolved_file).to_vec();
    let anchor_pdg = if let Some(sym_q) = symbol {
        file_pdgs
            .iter()
            .find(|c| c.symbol_id == sym_q || c.qualified_name == sym_q || c.qualified_name.ends_with(&format!(".{sym_q}")))
            .cloned()
    } else {
        None
    }
    .or_else(|| {
        line.and_then(|ln| {
            file_pdgs
                .iter()
                .filter(|c| c.start_line <= ln && ln <= c.end_line)
                .min_by_key(|c| c.end_line - c.start_line)
                .cloned()
        })
    });

    let Some(anchor) = anchor_pdg else {
        bail!("No sliceable callable found in {resolved_file} (line={line:?}, symbol={symbol:?})");
    };

    let mut anchor_indices = Vec::new();
    if let Some(lns) = lines {
        let mut matched = FxHashSet::default();
        for &ln in lns {
            for s in &anchor.stmts {
                if s.line <= ln && ln <= s.end_line {
                    matched.insert(s.index);
                }
            }
        }
        anchor_indices = matched.into_iter().collect();
        anchor_indices.sort();
    }
    if anchor_indices.is_empty() && line.is_some() {
        anchor_indices.push(find_stmt_at_line(&anchor, line, false));
    } else if anchor_indices.is_empty() && !anchor.stmts.is_empty() {
        if direction == "backward" {
            let terms: Vec<usize> = anchor
                .stmts
                .iter()
                .filter(|s| s.is_return || s.is_throw)
                .map(|s| s.index)
                .collect();
            if !terms.is_empty() {
                anchor_indices = terms;
            } else {
                anchor_indices.push(anchor.stmts.len() - 1);
            }
        } else {
            anchor_indices.push(0);
        }
    }

    let mut all_entries: Vec<SliceEntry> = Vec::new();
    let mut seen_keys: FxHashSet<(String, u32, String, usize)> = FxHashSet::default();
    fn push_slice_entries(
        all_entries: &mut Vec<SliceEntry>,
        seen_keys: &mut FxHashSet<(String, u32, String, usize)>,
        list: &[SliceEntry],
    ) {
        for e in list {
            let k = (e.file.clone(), e.line, e.reason.clone(), e.hop);
            if seen_keys.insert(k) {
                all_entries.push(e.clone());
            }
        }
    }

    let root_intra = run_intra_pdg(&anchor, &anchor_indices, None, direction, 0, None);
    push_slice_entries(&mut all_entries, &mut seen_keys, &root_intra.entries);

    // HRB PASS 1: Ascend callers only (context-sensitive — never descends into sibling callees)
    let mut pass1_frontier: Vec<(CallablePdg, IntraSlice, usize)> = Vec::new();
    let mut visited_up: FxHashSet<String> = FxHashSet::default();
    visited_up.insert(anchor.symbol_id.clone());

    let mut up_queue: Vec<(CallablePdg, FxHashSet<usize>, bool, usize)> = vec![(
        anchor.clone(),
        root_intra.touched_param_indices.clone(),
        root_intra.reached_return,
        0,
    )];

    while let Some((cur_pdg, touched_params, reached_ret, hop)) = up_queue.pop() {
        if hop >= max_depth || all_entries.len() >= max_lines * 2 {
            continue;
        }
        let caller_edges: Vec<_> = graph
            .calls
            .iter()
            .filter(|e| e.to_id == cur_pdg.symbol_id)
            .take(3)
            .collect();
        for edge in caller_edges {
            if !visited_up.insert(edge.from_id.clone()) {
                continue;
            }
            let Some(caller_pdg) = loader.get_by_id(&edge.from_id) else { continue };
            let Some(call_stmt) = caller_pdg.stmts.iter().find(|s| {
                s.calls.iter().any(|c| c.callee_id.as_deref() == Some(cur_pdg.symbol_id.as_str()))
                    || (s.line <= edge.line && edge.line <= s.end_line)
            }) else {
                continue;
            };
            let call_site = call_stmt
                .calls
                .iter()
                .find(|c| c.callee_id.as_deref() == Some(cur_pdg.symbol_id.as_str()));

            if (direction == "backward" || direction == "both") && !touched_params.is_empty() {
                let mut arg_vars = FxHashSet::default();
                if let Some(cs) = call_site {
                    for &pidx in &touched_params {
                        if let Some(v) = cs.arg_vars.get(pidx) {
                            if !v.is_empty() {
                                arg_vars.insert(v.clone());
                            }
                        }
                    }
                }
                let sub = run_intra_pdg(
                    &caller_pdg,
                    &[call_stmt.index],
                    if arg_vars.is_empty() { None } else { Some(&arg_vars) },
                    "backward",
                    hop + 1,
                    Some("caller_arg"),
                );
                push_slice_entries(&mut all_entries, &mut seen_keys, &sub.entries);
                let tp = sub.touched_param_indices.clone();
                let rr = sub.reached_return;
                pass1_frontier.push((caller_pdg.clone(), sub, hop + 1));
                up_queue.push((caller_pdg, tp, rr, hop + 1));
            } else if (direction == "forward" || direction == "both") && reached_ret {
                let mut out_vars = FxHashSet::default();
                if let Some(a) = call_site.and_then(|cs| cs.assigned_to.as_ref()) {
                    out_vars.insert(a.clone());
                }
                let sub = run_intra_pdg(
                    &caller_pdg,
                    &[call_stmt.index],
                    if out_vars.is_empty() { None } else { Some(&out_vars) },
                    "forward",
                    hop + 1,
                    Some("caller_return"),
                );
                push_slice_entries(&mut all_entries, &mut seen_keys, &sub.entries);
                let tp = sub.touched_param_indices.clone();
                let rr = sub.reached_return;
                pass1_frontier.push((caller_pdg.clone(), sub, hop + 1));
                up_queue.push((caller_pdg, tp, rr, hop + 1));
            }
        }
    }

    // HRB PASS 2: Descend into callees only (never ascends back into unrelated callers!)
    let mut visited_down: FxHashSet<String> = FxHashSet::default();
    visited_down.insert(anchor.symbol_id.clone());
    let mut down_queue: Vec<(CallablePdg, FxHashSet<usize>, FxHashSet<String>, FxHashSet<String>, usize)> = vec![(
        anchor.clone(),
        root_intra.included_indices.clone(),
        root_intra.tracked_vars.clone(),
        root_intra.fwd_vars.clone(),
        0,
    )];
    for (cpdg, sub, h) in pass1_frontier {
        down_queue.push((cpdg, sub.included_indices, sub.tracked_vars, sub.fwd_vars, h));
    }

    while let Some((cur_pdg, inc_idx, tv, fv, hop)) = down_queue.pop() {
        if hop >= max_depth || all_entries.len() >= max_lines * 2 {
            continue;
        }
        for &idx in &inc_idx {
            let Some(st) = cur_pdg.stmts.get(idx) else { continue };
            for call in &st.calls {
                let Some(ref cid) = call.callee_id else { continue };
                if !visited_down.insert(cid.clone()) {
                    continue;
                }
                let Some(callee_pdg) = loader.get_by_id(cid) else { continue };
                if callee_pdg.stmts.is_empty() {
                    continue;
                }
                if direction == "backward" || direction == "both" {
                    let prod = call.assigned_to.as_ref().map(|a| tv.contains(a)).unwrap_or(true)
                        || anchor_indices.contains(&idx);
                    if prod {
                        let rets: Vec<usize> = callee_pdg
                            .stmts
                            .iter()
                            .filter(|s| s.is_return)
                            .map(|s| s.index)
                            .collect();
                        let seeds = if rets.is_empty() {
                            vec![callee_pdg.stmts.len() - 1]
                        } else {
                            rets
                        };
                        let sub = run_intra_pdg(&callee_pdg, &seeds, None, "backward", hop + 1, Some("callee_slice"));
                        push_slice_entries(&mut all_entries, &mut seen_keys, &sub.entries);
                        down_queue.push((callee_pdg, sub.included_indices, sub.tracked_vars, sub.fwd_vars, hop + 1));
                        continue;
                    }
                }
                if direction == "forward" || direction == "both" {
                    let mut matched_params = FxHashSet::default();
                    for (aidx, av) in call.arg_vars.iter().enumerate() {
                        if fv.contains(av) {
                            if let Some(p) = callee_pdg.params.get(aidx) {
                                matched_params.insert(p.clone());
                            }
                        }
                    }
                    if !matched_params.is_empty() {
                        let sub = run_intra_pdg(
                            &callee_pdg,
                            &[],
                            Some(&matched_params),
                            "forward",
                            hop + 1,
                            Some("callee_slice"),
                        );
                        push_slice_entries(&mut all_entries, &mut seen_keys, &sub.entries);
                        down_queue.push((callee_pdg, sub.included_indices, sub.tracked_vars, sub.fwd_vars, hop + 1));
                    }
                }
            }
        }
    }

    let truncated = all_entries.len() > max_lines;
    all_entries.truncate(max_lines);

    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let direct_callers = graph
        .calls
        .iter()
        .filter(|c| c.to_id == anchor.symbol_id)
        .take(10)
        .map(|c| SliceCallerCallee {
            id: c.from_id.clone(),
            symbol: sym_map.get(c.from_id.as_str()).map(|s| s.qualified_name.clone()).unwrap_or_else(|| c.from_id.clone()),
            file: c.file.clone(),
            line: c.line,
            confidence: c.confidence.clone(),
        })
        .collect();
    let direct_callees = graph
        .calls
        .iter()
        .filter(|c| c.from_id == anchor.symbol_id)
        .take(10)
        .map(|c| SliceCallerCallee {
            id: c.to_id.clone(),
            symbol: sym_map.get(c.to_id.as_str()).map(|s| s.qualified_name.clone()).unwrap_or_else(|| c.to_id.clone()),
            file: c.file.clone(),
            line: c.line,
            confidence: c.confidence.clone(),
        })
        .collect();

    let mut tv_sorted: Vec<String> = root_intra.tracked_vars.into_iter().collect();
    tv_sorted.sort();

    let cfg_edges: usize = anchor.cfg_succ.iter().map(|v| v.len()).sum();
    let cdg_edges: usize = anchor.cdg_parents.iter().map(|v| v.len()).sum();

    Ok(UnifiedSliceResult {
        anchor: AnchorInfo {
            file: anchor.file.clone(),
            symbol: anchor.qualified_name.clone(),
            symbol_id: anchor.symbol_id.clone(),
            language: anchor.language,
            line: line
                .or_else(|| anchor_indices.first().and_then(|&i| anchor.stmts.get(i)).map(|s| s.line))
                .unwrap_or(anchor.start_line),
            container_range: [anchor.start_line, anchor.end_line],
        },
        direction: direction.to_string(),
        interprocedural_depth: max_depth,
        tracked_vars: tv_sorted,
        slice_lines: all_entries,
        direct_callers,
        direct_callees,
        pdg_stats: PdgStats {
            cfg_nodes: anchor.stmts.len(),
            cfg_edges,
            cdg_edges,
            algorithm: "HRB-2pass-CFG-PostDom-FieldSensitive".to_string(),
        },
        truncated,
        limitations: vec![
            format!("Context-sensitive HRB 2-pass PDG slice (depth={max_depth}, max 3 callers/hop) using Cooper-Harvey-Kennedy post-dominator CDG + field-sensitive def/use."),
            "Heap aliasing across reflection or dynamically dispatched lambdas may require direct source confirmation.".to_string(),
        ],
    })
}

/// Native Rust Program Chopping (`srcproof_chop`: `forward(source) ∩ backward(sink)`) in < 5ms!
pub fn run_program_chop(
    root: &Path,
    graph: &ProjectGraph,
    source_file: Option<&str>,
    source_symbol: Option<&str>,
    source_line: Option<u32>,
    sink_file: Option<&str>,
    sink_symbol: Option<&str>,
    sink_line: Option<u32>,
    max_depth: usize,
    max_lines: usize,
) -> Result<ProgramChopResult> {
    let max_depth = max_depth.clamp(1, 8);
    let max_lines = max_lines.clamp(15, 250);
    let mut loader = PdgFileCache::new(root, graph);

    let resolve_ep = |loader: &mut PdgFileCache<'_>,
                      file: Option<&str>,
                      symbol: Option<&str>,
                      line: Option<u32>,
                      label: &str|
     -> Result<CallablePdg> {
        let sym_match = symbol.and_then(|sq| {
            graph.symbols.iter().find(|s| {
                s.kind == "callable"
                    && file.map(|f| s.file == f).unwrap_or(true)
                    && (s.id == sq || s.qualified_name == sq || s.name == sq || s.qualified_name.ends_with(&format!(".{sq}")))
            })
        });
        let target_file = file
            .map(|s| s.to_string())
            .or_else(|| sym_match.map(|s| s.file.clone()))
            .ok_or_else(|| anyhow::anyhow!("Could not resolve {label} (symbol={symbol:?}, file={file:?})"))?;
        let list = loader.get_file(&target_file).to_vec();
        let found = sym_match
            .and_then(|sm| {
                list.iter()
                    .find(|c| c.symbol_id == sm.id)
                    .or_else(|| list.iter().find(|c| c.qualified_name == sm.qualified_name))
            })
            .or_else(|| {
                symbol.and_then(|sq| {
                    list.iter().find(|c| {
                        c.symbol_id == sq || c.qualified_name == sq || c.qualified_name.ends_with(&format!(".{sq}"))
                    })
                })
            })
            .or_else(|| {
                line.and_then(|ln| {
                    list.iter()
                        .filter(|c| c.start_line <= ln && ln <= c.end_line)
                        .min_by_key(|c| c.end_line - c.start_line)
                })
            })
            .cloned();
        found.ok_or_else(|| anyhow::anyhow!("No sliceable callable found for {label} in {target_file}"))
    };

    let src_pdg = resolve_ep(&mut loader, source_file, source_symbol, source_line, "source")?;
    let sink_pdg = resolve_ep(
        &mut loader,
        sink_file.or(source_file),
        sink_symbol.or(source_symbol),
        sink_line,
        "sink",
    )?;

    let src_idx = find_stmt_at_line(&src_pdg, source_line, false);
    let sink_idx = find_stmt_at_line(&sink_pdg, sink_line, true);

    let collect_bounds = |ids: &FxHashSet<String>| -> Vec<BoundaryOnPath> {
        let mut out = Vec::new();
        let mut seen = FxHashSet::default();
        for eb in &graph.exec_boundaries {
            if ids.contains(&eb.callable_id) && seen.insert((eb.kind.clone(), eb.callable_id.clone(), eb.line)) {
                out.push(BoundaryOnPath {
                    kind: eb.kind.clone(),
                    callable_name: eb.callable_name.clone(),
                    file: eb.file.clone(),
                    line: eb.line,
                    detail: eb.detail.clone(),
                });
            }
        }
        out
    };

    let src_ep = ChopEndpoint {
        file: src_pdg.file.clone(),
        symbol: src_pdg.qualified_name.clone(),
        symbol_id: src_pdg.symbol_id.clone(),
        line: src_pdg.stmts.get(src_idx).map(|s| s.line).unwrap_or(src_pdg.start_line),
    };
    let sink_ep = ChopEndpoint {
        file: sink_pdg.file.clone(),
        symbol: sink_pdg.qualified_name.clone(),
        symbol_id: sink_pdg.symbol_id.clone(),
        line: sink_pdg.stmts.get(sink_idx).map(|s| s.line).unwrap_or(sink_pdg.end_line),
    };

    // Case A: Intra-procedural chop inside one callable
    if src_pdg.symbol_id == sink_pdg.symbol_id {
        let fwd = run_intra_pdg(&src_pdg, &[src_idx], None, "forward", 0, Some("chop_flow"));
        let bwd = run_intra_pdg(&sink_pdg, &[sink_idx], None, "backward", 0, Some("chop_flow"));
        let inter: FxHashSet<usize> = fwd
            .included_indices
            .intersection(&bwd.included_indices)
            .copied()
            .collect();
        let connected = inter.contains(&src_idx) && inter.contains(&sink_idx);
        let mut entries = Vec::new();
        if connected {
            let mut with_ctrl = inter.clone();
            for &idx in &inter {
                for &cp in &src_pdg.cdg_parents[idx] {
                    with_ctrl.insert(cp);
                }
            }
            entries.push(SliceEntry {
                file: src_pdg.file.clone(),
                symbol: src_pdg.qualified_name.clone(),
                line: src_pdg.start_line,
                end_line: src_pdg.start_line,
                text: src_pdg.header_text.clone(),
                reason: "param".to_string(),
                hop: 0,
            });
            let mut sorted: Vec<usize> = with_ctrl.into_iter().collect();
            sorted.sort();
            for idx in sorted {
                let st = &src_pdg.stmts[idx];
                let reason = if idx == src_idx {
                    "chop_source"
                } else if idx == sink_idx {
                    "chop_sink"
                } else if inter.contains(&idx) {
                    "chop_flow"
                } else {
                    "control"
                };
                entries.push(SliceEntry {
                    file: src_pdg.file.clone(),
                    symbol: src_pdg.qualified_name.clone(),
                    line: st.line,
                    end_line: st.end_line,
                    text: st.text.clone(),
                    reason: reason.to_string(),
                    hop: 0,
                });
            }
        }
        let truncated = entries.len() > max_lines;
        entries.truncate(max_lines);
        let mut id_set = FxHashSet::default();
        id_set.insert(src_pdg.symbol_id.clone());
        return Ok(ProgramChopResult {
            connected,
            source: src_ep,
            sink: sink_ep,
            call_chains: if connected { vec![vec![src_pdg.qualified_name.clone()]] } else { Vec::new() },
            chop_lines: entries,
            execution_boundaries_on_path: collect_bounds(&id_set),
            truncated,
            limitations: vec!["Intra-procedural PDG chop = forward(source) ∩ backward(sink) with post-dominator CDG.".to_string()],
        });
    }

    // Case B: Inter-procedural chop along shortest call chains!
    let paths = shortest_call_paths(graph, &src_pdg.symbol_id, &sink_pdg.symbol_id, max_depth, 3);
    if paths.is_empty() {
        return Ok(ProgramChopResult {
            connected: false,
            source: src_ep,
            sink: sink_ep,
            call_chains: Vec::new(),
            chop_lines: Vec::new(),
            execution_boundaries_on_path: Vec::new(),
            truncated: false,
            limitations: vec![format!(
                "No static call path found from {} to {} within max_depth={max_depth}.",
                src_pdg.qualified_name, sink_pdg.qualified_name
            )],
        });
    }

    let sym_map: FxHashMap<&str, &SymbolNode> = graph.symbols.iter().map(|s| (s.id.as_str(), s)).collect();
    let primary = &paths[0];
    let all_ids: FxHashSet<String> = paths.iter().flat_map(|p| p.iter().cloned()).collect();
    let mut chop_entries = Vec::new();
    let mut seen_keys = FxHashSet::default();
    let mut incoming_params: Option<FxHashSet<usize>> = None;

    for (hop, sym_id) in primary.iter().enumerate() {
        let Some(pdg) = loader.get_by_id(sym_id) else { continue };
        if pdg.stmts.is_empty() {
            continue;
        }
        let is_first = hop == 0;
        let is_last = hop == primary.len() - 1;
        let next_id = if is_last { None } else { Some(primary[hop + 1].as_str()) };
        let next_sym = next_id.and_then(|nid| sym_map.get(nid).copied());

        let exit_indices: Vec<usize> = if is_last {
            if sink_line.is_some() {
                vec![sink_idx]
            } else {
                let terms: Vec<usize> = pdg.stmts.iter().filter(|s| s.is_return || s.is_throw).map(|s| s.index).collect();
                if terms.is_empty() { vec![pdg.stmts.len() - 1] } else { terms }
            }
        } else if let Some(nid) = next_id {
            let call_edges: Vec<_> = graph.calls.iter().filter(|e| e.from_id == *sym_id && e.to_id == nid).collect();
            let matched: Vec<usize> = pdg
                .stmts
                .iter()
                .filter(|s| {
                    s.calls.iter().any(|c| {
                        c.callee_id.as_deref() == Some(nid)
                            || next_sym.map(|ns| c.callee_name.ends_with(&ns.name)).unwrap_or(false)
                    }) || call_edges.iter().any(|e| s.line <= e.line && e.line <= s.end_line)
                })
                .map(|s| s.index)
                .collect();
            if matched.is_empty() { vec![pdg.stmts.len() - 1] } else { matched }
        } else {
            vec![pdg.stmts.len() - 1]
        };

        let bwd = run_intra_pdg(&pdg, &exit_indices, None, "backward", hop, Some("chop_flow"));
        let mut chosen: FxHashSet<usize> = if is_first && source_line.is_some() {
            let fwd = run_intra_pdg(&pdg, &[src_idx], None, "forward", hop, Some("chop_flow"));
            let inter: FxHashSet<usize> = fwd.included_indices.intersection(&bwd.included_indices).copied().collect();
            if inter.is_empty() { bwd.included_indices.clone() } else { inter }
        } else if let Some(ref in_p) = incoming_params {
            let seed_p: FxHashSet<String> = in_p
                .iter()
                .filter_map(|&pi| pdg.params.get(pi).cloned())
                .collect();
            if !seed_p.is_empty() {
                let fwd = run_intra_pdg(&pdg, &[], Some(&seed_p), "forward", hop, Some("chop_flow"));
                let inter: FxHashSet<usize> = fwd.included_indices.intersection(&bwd.included_indices).copied().collect();
                if inter.is_empty() { bwd.included_indices.clone() } else { inter }
            } else {
                bwd.included_indices.clone()
            }
        } else {
            bwd.included_indices.clone()
        };

        for &ei in &exit_indices {
            chosen.insert(ei);
        }
        let mut with_ctrl = chosen.clone();
        for &idx in &chosen {
            for &cp in &pdg.cdg_parents[idx] {
                with_ctrl.insert(cp);
            }
        }

        if seen_keys.insert((pdg.file.clone(), pdg.start_line, hop)) {
            chop_entries.push(SliceEntry {
                file: pdg.file.clone(),
                symbol: pdg.qualified_name.clone(),
                line: pdg.start_line,
                end_line: pdg.start_line,
                text: pdg.header_text.clone(),
                reason: "param".to_string(),
                hop,
            });
        }
        let mut sorted: Vec<usize> = with_ctrl.into_iter().collect();
        sorted.sort();
        for idx in sorted {
            let st = &pdg.stmts[idx];
            if seen_keys.insert((pdg.file.clone(), st.line, hop)) {
                let reason = if is_first && idx == src_idx {
                    "chop_source"
                } else if is_last && exit_indices.contains(&idx) {
                    "chop_sink"
                } else if chosen.contains(&idx) {
                    "chop_flow"
                } else {
                    "control"
                };
                chop_entries.push(SliceEntry {
                    file: pdg.file.clone(),
                    symbol: pdg.qualified_name.clone(),
                    line: st.line,
                    end_line: st.end_line,
                    text: st.text.clone(),
                    reason: reason.to_string(),
                    hop,
                });
            }
        }

        incoming_params = None;
        if let Some(nid) = next_id {
            let mut fed = FxHashSet::default();
            for &ei in &exit_indices {
                if let Some(st) = pdg.stmts.get(ei) {
                    for call in &st.calls {
                        if call.callee_id.as_deref() == Some(nid)
                            || next_sym.map(|ns| call.callee_name.ends_with(&ns.name)).unwrap_or(false)
                        {
                            for (aidx, av) in call.arg_vars.iter().enumerate() {
                                let pref = format!("{av}.");
                                if av.is_empty()
                                    || bwd.tracked_vars.contains(av)
                                    || bwd.tracked_vars.iter().any(|v| v.starts_with(&pref))
                                {
                                    fed.insert(aidx);
                                }
                            }
                        }
                    }
                }
            }
            if !fed.is_empty() {
                incoming_params = Some(fed);
            }
        }
    }

    let primary_len = primary.len();
    let truncated = chop_entries.len() > max_lines;
    chop_entries.truncate(max_lines);

    Ok(ProgramChopResult {
        connected: true,
        source: src_ep,
        sink: sink_ep,
        call_chains: paths
            .into_iter()
            .map(|p| {
                p.into_iter()
                    .map(|id| sym_map.get(id.as_str()).map(|s| s.qualified_name.clone()).unwrap_or(id))
                    .collect()
            })
            .collect(),
        chop_lines: chop_entries,
        execution_boundaries_on_path: collect_bounds(&all_ids),
        truncated,
        limitations: vec![format!(
            "Native Rust inter-procedural PDG program chop across {} callables (max_depth={max_depth}).",
            primary_len
        )],
    })
}
