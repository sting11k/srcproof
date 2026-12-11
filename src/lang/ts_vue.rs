use crate::pdg::{CallablePdg, SliceCallSite, StmtNode, build_pdg_from_stmts};
use crate::snapshot::to_posix_rel;
use crate::types::{
    AdapterReport, CallEdge, DiscoveredFile, EntrypointMeta, ExecBoundaryFact, HttpClientCall,
    ImportEdge, LanguageId, MockEdge, ProjectGraph, SymbolNode, TestAssertionFact, UnresolvedCall,
};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BindingPattern, CallExpression, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, FunctionBody, Statement, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_resolver::{AliasValue, ResolveOptions, Resolver, TsconfigDiscovery};
use oxc_span::{GetSpan, SourceType};
use rayon::prelude::*;
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

/// Extracts `<script>` / `<script setup>` blocks from a Vue 3 SFC while preserving exact 1:1 line numbers!
pub fn extract_vue_virtual_ts(raw: &str) -> String {
    static SCRIPT_RE: OnceLock<Regex> = OnceLock::new();
    let re = SCRIPT_RE.get_or_init(|| Regex::new(r"(?is)<script\b[^>]*>([\s\S]*?)</script>").unwrap());
    let mut blocks: Vec<(usize, &str)> = Vec::new();
    for cap in re.captures_iter(raw) {
        if let Some(m) = cap.get(1) {
            let start_line = raw[..m.start()].bytes().filter(|&b| b == b'\n').count();
            blocks.push((start_line, m.as_str()));
        }
    }
    if blocks.is_empty() {
        return String::new();
    }
    let mut out = String::with_capacity(raw.len());
    let mut cur_line = 0usize;
    for (start_line, body) in blocks {
        while cur_line < start_line {
            out.push('\n');
            cur_line += 1;
        }
        out.push_str(body);
        cur_line += body.bytes().filter(|&b| b == b'\n').count();
        if !body.ends_with('\n') {
            out.push('\n');
            cur_line += 1;
        }
    }
    out
}

fn line_at_offset(src: &str, offset: u32) -> u32 {
    let idx = (offset as usize).min(src.len());
    src.as_bytes()[..idx].iter().filter(|&&b| b == b'\n').count() as u32 + 1
}

fn slice_text(src: &str, start: u32, end: u32) -> &str {
    let s = src.floor_char_boundary((start as usize).min(src.len()));
    let e = src.floor_char_boundary((end as usize).min(src.len())).max(s);
    &src[s..e]
}

fn first_line(text: &str) -> String {
    let l = text.lines().next().unwrap_or(text).trim();
    if l.len() > 140 {
        format!("{}...", &l[..l.floor_char_boundary(137)])
    } else {
        l.to_string()
    }
}

fn nuxt_page_route(rel_path: &str) -> Option<String> {
    let lower = rel_path.to_ascii_lowercase();
    if !lower.ends_with(".vue") {
        return None;
    }
    let tail = if let Some(i) = rel_path.find("/pages/") {
        &rel_path[i + 7..]
    } else if let Some(rest) = rel_path.strip_prefix("pages/") {
        rest
    } else {
        return None;
    };
    let no_ext = tail.strip_suffix(".vue").unwrap_or(tail);
    let mut parts: Vec<String> = no_ext
        .split('/')
        .filter(|s| !s.is_empty() && *s != "index")
        .map(|s| {
            if s.starts_with('[') && s.ends_with(']') {
                format!("{{{}}}", s.trim_matches(|c| c == '[' || c == ']' || c == '.'))
            } else {
                s.to_string()
            }
        })
        .collect();
    if parts.is_empty() {
        parts.push(String::new());
    }
    Some(format!("/{}", parts.join("/")))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawTsImport {
    specifier: String,
    local_to_imported: Vec<(String, String)>, // (local_alias, imported_name)
    line: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawTsCall {
    from_id: String,
    file: String,
    line: u32,
    callee_root: String, // e.g. `useAuth` or `api`
    callee_prop: Option<String>, // e.g. `login` in `api.login`
    callee_text: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawTsMock {
    test_file: String,
    test_id: Option<String>,
    specifier: String,
    mechanism: String,
    line: u32,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct TsFileExtract {
    rel_path: String,
    abs_path: String,
    language: LanguageId,
    is_test: bool,
    symbols: Vec<SymbolNode>,
    imports: Vec<RawTsImport>,
    calls: Vec<RawTsCall>,
    mocks: Vec<RawTsMock>,
    exec_boundaries: Vec<ExecBoundaryFact>,
    test_assertions: Vec<TestAssertionFact>,
    http_client_calls: Vec<HttpClientCall>,
    string_consts: FxHashMap<String, String>,
    deferred_http_calls: Vec<(String, String, u32, String, String, Option<String>)>,
    is_auto_import_source: bool, // composables/, utils/, stores/
}

fn callee_parts(expr: &Expression<'_>, src: &str) -> (String, Option<String>, String) {
    match expr {
        Expression::Identifier(id) => (id.name.to_string(), None, id.name.to_string()),
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.to_string();
            let full = first_line(slice_text(src, m.span.start, m.span.end));
            match &m.object {
                Expression::Identifier(id) => (id.name.to_string(), Some(prop), full),
                Expression::ThisExpression(_) => ("this".to_string(), Some(prop), full),
                _ => (String::new(), Some(prop), full),
            }
        }
        _ => {
            let full = first_line(slice_text(src, expr.span().start, expr.span().end));
            (String::new(), None, full)
        }
    }
}

fn extract_str_arg_with_consts(
    arg_expr: &Expression<'_>,
    src: &str,
    consts: &FxHashMap<String, String>,
) -> Option<String> {
    match arg_expr {
        Expression::StringLiteral(s) => Some(s.value.display().to_string()),
        Expression::TemplateLiteral(tl) => {
            let mut out = String::new();
            for (i, q) in tl.quasis.iter().enumerate() {
                out.push_str(q.value.raw.as_str());
                if let Some(expr) = tl.expressions.get(i) {
                    if let Expression::Identifier(id) = expr {
                        if let Some(val) = consts.get(id.name.as_str()) {
                            out.push_str(val);
                            continue;
                        }
                    }
                    out.push_str("{_}");
                }
            }
            Some(out)
        }
        Expression::BinaryExpression(b) => {
            let l = extract_str_arg_with_consts(&b.left, src, consts)?;
            let r = extract_str_arg_with_consts(&b.right, src, consts).unwrap_or_else(|| "{_}".to_string());
            Some(format!("{l}{r}"))
        }
        Expression::Identifier(id) => consts.get(id.name.as_str()).cloned(),
        _ => {
            let raw = slice_text(src, arg_expr.span().start, arg_expr.span().end).trim();
            if raw.starts_with('\'') || raw.starts_with('"') {
                Some(raw.trim_matches(|c| c == '\'' || c == '"').to_string())
            } else {
                None
            }
        }
    }
}

fn extract_str_arg(arg_expr: &Expression<'_>, src: &str) -> Option<String> {
    extract_str_arg_with_consts(arg_expr, src, &FxHashMap::default())
}

fn inspect_expr_calls(
    expr: &Expression<'_>,
    src: &str,
    from_id: &str,
    from_name: &str,
    ex: &mut TsFileExtract,
    real_asserts: &mut u32,
    mock_verifies: &mut u32,
) {
    match expr {
        Expression::CallExpression(call) => {
            let line = line_at_offset(src, call.span.start);
            let (root, prop, text) = callee_parts(&call.callee, src);

            // Outbound HTTP client calls (`useFetch`, `$fetch`, `useTcFetch`, `*Fetch`, `fetch`, `axios.get/post/put/patch/delete`, `$api.post`, `httpClient.*`)
            let root_lower = root.to_ascii_lowercase();
            let is_fetch_fn = prop.is_none()
                && (matches!(root.as_str(), "useFetch" | "$fetch" | "fetch" | "useLazyFetch" | "ofetch")
                    || root_lower.ends_with("fetch")
                    || root_lower.ends_with("request") && root_lower != "requestanimationframe");
            let http_method_opt = if is_fetch_fn {
                let mut m = "GET".to_string();
                if let Some(opt_arg) = call.arguments.get(1) {
                    let ot = slice_text(src, opt_arg.span().start, opt_arg.span().end);
                    for cand in ["POST", "PUT", "PATCH", "DELETE", "GET"] {
                        if ot.contains(cand) || ot.contains(&cand.to_ascii_lowercase()) {
                            m = cand.to_string();
                            break;
                        }
                    }
                }
                Some(m)
            } else if let Some(ref p) = prop {
                if (root_lower.contains("axios")
                    || root_lower.contains("http")
                    || root_lower.contains("api")
                    || root_lower.contains("client")
                    || root_lower.contains("fetch"))
                    && matches!(p.as_str(), "get" | "post" | "put" | "patch" | "delete" | "request")
                {
                    Some(if p == "request" { "ANY".to_string() } else { p.to_ascii_uppercase() })
                } else {
                    None
                }
            } else {
                None
            };

            if let Some(http_m) = http_method_opt {
                if let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression()) {
                    if let Some(route) = extract_str_arg_with_consts(first_arg, src, &ex.string_consts) {
                        if route.contains('/') && (route.starts_with('/') || route.starts_with("http") || route.contains("/api/")) {
                            ex.http_client_calls.push(HttpClientCall {
                                callable_id: from_id.to_string(),
                                callable_name: from_name.to_string(),
                                file: ex.rel_path.clone(),
                                line,
                                method: http_m,
                                route,
                            });
                        }
                    } else {
                        // Symbolic route constant or route-builder call, e.g. `SC_ROUTES.PARTNERS` or `SC_ROUTES.PARTNER_DETAIL(id)`
                        let sym_ref = match first_arg {
                            Expression::StaticMemberExpression(m) => {
                                if let Expression::Identifier(id) = &m.object {
                                    Some((id.name.to_string(), Some(m.property.name.to_string())))
                                } else {
                                    None
                                }
                            }
                            Expression::CallExpression(inner_c) => match &inner_c.callee {
                                Expression::StaticMemberExpression(m) => {
                                    if let Expression::Identifier(id) = &m.object {
                                        Some((id.name.to_string(), Some(m.property.name.to_string())))
                                    } else {
                                        None
                                    }
                                }
                                Expression::Identifier(id) => Some((id.name.to_string(), None)),
                                _ => None,
                            },
                            Expression::Identifier(id) => Some((id.name.to_string(), None)),
                            _ => None,
                        };
                        if let Some((r_root, r_prop)) = sym_ref {
                            ex.deferred_http_calls.push((
                                from_id.to_string(),
                                from_name.to_string(),
                                line,
                                http_m,
                                r_root,
                                r_prop,
                            ));
                        }
                    }
                }
            }

            // Mock detection in test files (`vi.mock`, `jest.mock`, `mock.module`, `vi.spyOn`, `jest.spyOn`)
            if ex.is_test {
                if matches!(root.as_str(), "vi" | "jest" | "mock")
                    && matches!(prop.as_deref(), Some("mock" | "doMock" | "module" | "spyOn"))
                {
                    if let Some(first) = call.arguments.first().and_then(|a| a.as_expression()) {
                        let spec = extract_str_arg(first, src)
                            .unwrap_or_else(|| slice_text(src, first.span().start, first.span().end).to_string());
                        ex.mocks.push(RawTsMock {
                            test_file: ex.rel_path.clone(),
                            test_id: Some(from_id.to_string()),
                            specifier: spec,
                            mechanism: format!("{root}.{}", prop.as_deref().unwrap_or("mock")),
                            line,
                        });
                    }
                }
                // Assertion Reality in Vitest/Jest/Node tests
                if let Some(ref p) = prop {
                    if matches!(
                        p.as_str(),
                        "toHaveBeenCalled" | "toHaveBeenCalledWith" | "toHaveBeenCalledTimes"
                            | "toHaveBeenLastCalledWith" | "toHaveBeenNthCalledWith"
                    ) {
                        *mock_verifies += 1;
                    } else if p.starts_with("toBe")
                        || p.starts_with("toEqual")
                        || p.starts_with("toStrictEqual")
                        || p.starts_with("toContain")
                        || p.starts_with("toMatch")
                        || p.starts_with("toThrow")
                        || p.starts_with("toHaveLength")
                        || p.starts_with("toHaveProperty")
                        || matches!(p.as_str(), "equal" | "deepEqual" | "strictEqual" | "ok" | "rejects" | "throws")
                    {
                        *real_asserts += 1;
                    }
                } else if root.starts_with("assert") {
                    *real_asserts += 1;
                }
            }

            // Record general call edge candidate
            if !root.is_empty() || prop.is_some() {
                ex.calls.push(RawTsCall {
                    from_id: from_id.to_string(),
                    file: ex.rel_path.clone(),
                    line,
                    callee_root: root,
                    callee_prop: prop,
                    callee_text: text,
                });
            }

            // Recurse into callee object and arguments
            inspect_expr_calls(&call.callee, src, from_id, from_name, ex, real_asserts, mock_verifies);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    inspect_expr_calls(e, src, from_id, from_name, ex, real_asserts, mock_verifies);
                }
            }
        }
        Expression::AwaitExpression(a) => {
            inspect_expr_calls(&a.argument, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::ParenthesizedExpression(p) => {
            inspect_expr_calls(&p.expression, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::BinaryExpression(b) => {
            inspect_expr_calls(&b.left, src, from_id, from_name, ex, real_asserts, mock_verifies);
            inspect_expr_calls(&b.right, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::LogicalExpression(b) => {
            inspect_expr_calls(&b.left, src, from_id, from_name, ex, real_asserts, mock_verifies);
            inspect_expr_calls(&b.right, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::ConditionalExpression(c) => {
            inspect_expr_calls(&c.test, src, from_id, from_name, ex, real_asserts, mock_verifies);
            inspect_expr_calls(&c.consequent, src, from_id, from_name, ex, real_asserts, mock_verifies);
            inspect_expr_calls(&c.alternate, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::AssignmentExpression(a) => {
            inspect_expr_calls(&a.right, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::StaticMemberExpression(m) => {
            inspect_expr_calls(&m.object, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::ComputedMemberExpression(m) => {
            inspect_expr_calls(&m.object, src, from_id, from_name, ex, real_asserts, mock_verifies);
            inspect_expr_calls(&m.expression, src, from_id, from_name, ex, real_asserts, mock_verifies);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    inspect_expr_calls(e, src, from_id, from_name, ex, real_asserts, mock_verifies);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for p in &obj.properties {
                match p {
                    oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) => {
                        inspect_expr_calls(&op.value, src, from_id, from_name, ex, real_asserts, mock_verifies);
                    }
                    oxc_ast::ast::ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(ref b) = mp.value.body {
                            inspect_stmts(&b.statements, src, from_id, from_name, ex, real_asserts, mock_verifies, false);
                        }
                    }
                    oxc_ast::ast::ObjectPropertyKind::SpreadProperty(sp) => {
                        inspect_expr_calls(&sp.argument, src, from_id, from_name, ex, real_asserts, mock_verifies);
                    }
                }
            }
        }
        Expression::ArrowFunctionExpression(af) => {
            if let Some(fb) = af.body.as_function_body() {
                inspect_stmts(&fb.statements, src, from_id, from_name, ex, real_asserts, mock_verifies, false);
            } else if let Some(expr) = af.body.as_expression() {
                inspect_expr_calls(expr, src, from_id, from_name, ex, real_asserts, mock_verifies);
            }
        }
        Expression::FunctionExpression(fe) => {
            if let Some(ref b) = fe.body {
                inspect_stmts(&b.statements, src, from_id, from_name, ex, real_asserts, mock_verifies, false);
            }
        }
        Expression::NewExpression(ne) => {
            inspect_expr_calls(&ne.callee, src, from_id, from_name, ex, real_asserts, mock_verifies);
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    inspect_expr_calls(e, src, from_id, from_name, ex, real_asserts, mock_verifies);
                }
            }
        }
        Expression::TSAsExpression(t) => inspect_expr_calls(&t.expression, src, from_id, from_name, ex, real_asserts, mock_verifies),
        Expression::TSNonNullExpression(t) => inspect_expr_calls(&t.expression, src, from_id, from_name, ex, real_asserts, mock_verifies),
        _ => {}
    }
}

fn inspect_stmts(
    stmts: &[Statement<'_>],
    src: &str,
    from_id: &str,
    from_name: &str,
    ex: &mut TsFileExtract,
    real_asserts: &mut u32,
    mock_verifies: &mut u32,
    detect_test_blocks: bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                // Detect Vitest/Jest/Node `it("...", () => ...)` / `test("...", () => ...)`
                if detect_test_blocks && ex.is_test {
                    if let Expression::CallExpression(call) = &es.expression {
                        let (root, _, _) = callee_parts(&call.callee, src);
                        if matches!(root.as_str(), "it" | "test") && call.arguments.len() >= 2 {
                            let test_name = call
                                .arguments
                                .first()
                                .and_then(|a| a.as_expression())
                                .and_then(|e| extract_str_arg(e, src))
                                .unwrap_or_else(|| "test".to_string());
                            let line = line_at_offset(src, call.span.start);
                            let end_line = line_at_offset(src, call.span.end);
                            let tid = format!("{}::test:{}@{}", ex.rel_path, test_name, line);
                            ex.symbols.push(SymbolNode {
                                id: tid.clone(),
                                name: test_name.clone(),
                                qualified_name: test_name.clone(),
                                kind: "test".to_string(),
                                language: ex.language,
                                file: ex.rel_path.clone(),
                                start_line: line,
                                end_line,
                                exported: false,
                                container: None,
                                signature: None,
                                annotations: Vec::new(),
                                guards: Vec::new(),
                                entrypoint: None,
                            });
                            let mut ra = 0u32;
                            let mut mv = 0u32;
                            if let Some(fn_arg) = call.arguments.get(1).and_then(|a| a.as_expression()) {
                                inspect_expr_calls(fn_arg, src, &tid, &test_name, ex, &mut ra, &mut mv);
                            }
                            let cls = if ra > 0 {
                                "real_value_assert"
                            } else if mv > 0 {
                                "mock_verify_only"
                            } else {
                                "no_assertion_found"
                            };
                            ex.test_assertions.push(TestAssertionFact {
                                test_id: tid,
                                test_name,
                                file: ex.rel_path.clone(),
                                line,
                                real_assert_count: ra,
                                mock_verify_count: mv,
                                classification: cls.to_string(),
                            });
                            continue;
                        } else if root == "describe" && call.arguments.len() >= 2 {
                            if let Some(fn_arg) = call.arguments.get(1).and_then(|a| a.as_expression()) {
                                match fn_arg {
                                    Expression::ArrowFunctionExpression(af) => {
                                        if let Some(fb) = af.body.as_function_body() {
                                            inspect_stmts(&fb.statements, src, from_id, from_name, ex, real_asserts, mock_verifies, true);
                                        } else if let Some(expr) = af.body.as_expression() {
                                            inspect_expr_calls(expr, src, from_id, from_name, ex, real_asserts, mock_verifies);
                                        }
                                        continue;
                                    }
                                    Expression::FunctionExpression(fe) => {
                                        if let Some(ref b) = fe.body {
                                            inspect_stmts(&b.statements, src, from_id, from_name, ex, real_asserts, mock_verifies, true);
                                            continue;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                inspect_expr_calls(&es.expression, src, from_id, from_name, ex, real_asserts, mock_verifies);
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(ref init) = decl.init {
                        inspect_expr_calls(init, src, from_id, from_name, ex, real_asserts, mock_verifies);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(ref arg) = r.argument {
                    inspect_expr_calls(arg, src, from_id, from_name, ex, real_asserts, mock_verifies);
                }
            }
            Statement::IfStatement(ifs) => {
                inspect_expr_calls(&ifs.test, src, from_id, from_name, ex, real_asserts, mock_verifies);
                inspect_stmts(std::slice::from_ref(&ifs.consequent), src, from_id, from_name, ex, real_asserts, mock_verifies, detect_test_blocks);
                if let Some(ref alt) = ifs.alternate {
                    inspect_stmts(std::slice::from_ref(alt), src, from_id, from_name, ex, real_asserts, mock_verifies, detect_test_blocks);
                }
            }
            Statement::BlockStatement(b) => {
                inspect_stmts(&b.body, src, from_id, from_name, ex, real_asserts, mock_verifies, detect_test_blocks);
            }
            Statement::TryStatement(tr) => {
                inspect_stmts(&tr.block.body, src, from_id, from_name, ex, real_asserts, mock_verifies, false);
                if let Some(ref handler) = tr.handler {
                    let body_txt = slice_text(src, handler.body.span.start, handler.body.span.end);
                    let empty_or_swallow = !ex.is_test
                        && !body_txt.contains("throw ")
                        && !body_txt.contains("reject(")
                        && (handler.body.body.is_empty() || body_txt.len() < 120);
                    if empty_or_swallow {
                        ex.exec_boundaries.push(ExecBoundaryFact {
                            kind: "unbounded_catch_swallow".to_string(),
                            callable_id: from_id.to_string(),
                            callable_name: from_name.to_string(),
                            file: ex.rel_path.clone(),
                            line: line_at_offset(src, handler.span.start),
                            detail: "Catches error without rethrow (errors silently swallowed)".to_string(),
                            confidence: "exact".to_string(),
                        });
                    }
                    inspect_stmts(&handler.body.body, src, from_id, from_name, ex, real_asserts, mock_verifies, false);
                }
                if let Some(ref fin) = tr.finalizer {
                    inspect_stmts(&fin.body, src, from_id, from_name, ex, real_asserts, mock_verifies, false);
                }
            }
            Statement::ForStatement(f) => {
                inspect_stmts(std::slice::from_ref(&f.body), src, from_id, from_name, ex, real_asserts, mock_verifies, false);
            }
            Statement::ForOfStatement(f) => {
                inspect_expr_calls(&f.right, src, from_id, from_name, ex, real_asserts, mock_verifies);
                inspect_stmts(std::slice::from_ref(&f.body), src, from_id, from_name, ex, real_asserts, mock_verifies, false);
            }
            Statement::ForInStatement(f) => {
                inspect_stmts(std::slice::from_ref(&f.body), src, from_id, from_name, ex, real_asserts, mock_verifies, false);
            }
            Statement::WhileStatement(w) => {
                inspect_expr_calls(&w.test, src, from_id, from_name, ex, real_asserts, mock_verifies);
                inspect_stmts(std::slice::from_ref(&w.body), src, from_id, from_name, ex, real_asserts, mock_verifies, false);
            }
            _ => {}
        }
    }
}

fn extract_object_methods(
    container_name: &str,
    obj: &oxc_ast::ast::ObjectExpression<'_>,
    exported: bool,
    src: &str,
    ex: &mut TsFileExtract,
) {
    for prop_kind in &obj.properties {
        match prop_kind {
            oxc_ast::ast::ObjectPropertyKind::MethodProperty(mp) => {
                let Some(mname) = mp.key.static_name().map(|s| s.display().to_string()) else {
                    continue;
                };
                let line = line_at_offset(src, mp.span.start);
                let end_line = line_at_offset(src, mp.span.end);
                let qname = format!("{container_name}.{mname}");
                let sid = format!("{}::{}@{}", ex.rel_path, qname, line);
                ex.symbols.push(SymbolNode {
                    id: sid.clone(),
                    name: mname,
                    qualified_name: qname.clone(),
                    kind: "callable".to_string(),
                    language: ex.language,
                    file: ex.rel_path.clone(),
                    start_line: line,
                    end_line,
                    exported,
                    container: Some(container_name.to_string()),
                    signature: Some(first_line(slice_text(src, mp.span.start, mp.span.end))),
                    annotations: Vec::new(),
                    guards: Vec::new(),
                    entrypoint: None,
                });
                if let Some(ref b) = mp.value.body {
                    let mut ra = 0;
                    let mut mv = 0;
                    inspect_stmts(&b.statements, src, &sid, &qname, ex, &mut ra, &mut mv, false);
                }
            }
            oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) => {
                let Some(mname) = op.key.static_name().map(|s| s.display().to_string()) else {
                    continue;
                };
                let line = line_at_offset(src, op.span.start);
                let end_line = line_at_offset(src, op.span.end);
                let qname = format!("{container_name}.{mname}");
                let sid = format!("{}::{}@{}", ex.rel_path, qname, line);

                match &op.value {
                    Expression::StringLiteral(_)
                    | Expression::TemplateLiteral(_)
                    | Expression::BinaryExpression(_)
                    | Expression::Identifier(_) => {
                        if let Some(val) = extract_str_arg_with_consts(&op.value, src, &ex.string_consts) {
                            if val.starts_with('/') || val.starts_with("http") {
                                ex.string_consts.insert(format!("{container_name}.{mname}"), val);
                            }
                        }
                    }
                    Expression::ArrowFunctionExpression(af) => {
                        if let Some(expr) = af.body.as_expression() {
                            if let Some(val) = extract_str_arg_with_consts(expr, src, &ex.string_consts) {
                                if val.starts_with('/') || val.starts_with("http") {
                                    ex.string_consts.insert(format!("{container_name}.{mname}"), val);
                                }
                            }
                        }
                        ex.symbols.push(SymbolNode {
                            id: sid.clone(),
                            name: mname,
                            qualified_name: qname.clone(),
                            kind: "callable".to_string(),
                            language: ex.language,
                            file: ex.rel_path.clone(),
                            start_line: line,
                            end_line,
                            exported,
                            container: Some(container_name.to_string()),
                            signature: Some(first_line(slice_text(src, op.span.start, op.span.end))),
                            annotations: Vec::new(),
                            guards: Vec::new(),
                            entrypoint: None,
                        });
                        let mut ra = 0;
                        let mut mv = 0;
                        if let Some(fb) = af.body.as_function_body() {
                            inspect_stmts(&fb.statements, src, &sid, &qname, ex, &mut ra, &mut mv, false);
                        } else if let Some(expr) = af.body.as_expression() {
                            inspect_expr_calls(expr, src, &sid, &qname, ex, &mut ra, &mut mv);
                        }
                    }
                    Expression::FunctionExpression(fe) => {
                        ex.symbols.push(SymbolNode {
                            id: sid.clone(),
                            name: mname,
                            qualified_name: qname.clone(),
                            kind: "callable".to_string(),
                            language: ex.language,
                            file: ex.rel_path.clone(),
                            start_line: line,
                            end_line,
                            exported,
                            container: Some(container_name.to_string()),
                            signature: Some(first_line(slice_text(src, op.span.start, op.span.end))),
                            annotations: Vec::new(),
                            guards: Vec::new(),
                            entrypoint: None,
                        });
                        if let Some(ref b) = fe.body {
                            let mut ra = 0;
                            let mut mv = 0;
                            inspect_stmts(&b.statements, src, &sid, &qname, ex, &mut ra, &mut mv, false);
                        }
                    }
                    _ => {}
                }
            }
            oxc_ast::ast::ObjectPropertyKind::SpreadProperty(_) => {}
        }
    }
}

fn handle_var_decl(
    vd: &VariableDeclaration<'_>,
    exported: bool,
    src: &str,
    owner_id: &str,
    owner_name: &str,
    ex: &mut TsFileExtract,
) {
    for decl in &vd.declarations {
        let Some(raw_init) = decl.init.as_ref() else { continue };
        let init = match raw_init {
            Expression::TSAsExpression(t) => &t.expression,
            Expression::TSSatisfiesExpression(t) => &t.expression,
            other => other,
        };
        let BindingPattern::BindingIdentifier(bi) = &decl.id else {
            // Destructured declaration (e.g. `const { data } = await useFetch('/api/...')` in Vue `<script setup>`)
            let mut ra = 0;
            let mut mv = 0;
            inspect_expr_calls(init, src, owner_id, owner_name, ex, &mut ra, &mut mv);
            continue;
        };
        let name = bi.name.to_string();
        let line = line_at_offset(src, decl.span.start);
        let end_line = line_at_offset(src, decl.span.end);
        let mut is_callable = false;
        let mut body_stmts: Option<&[Statement<'_>]> = None;
        let mut body_expr: Option<&Expression<'_>> = None;

        match init {
            Expression::StringLiteral(_) | Expression::TemplateLiteral(_) | Expression::BinaryExpression(_) => {
                if let Some(val) = extract_str_arg_with_consts(init, src, &ex.string_consts) {
                    if val.starts_with('/') || val.starts_with("http") {
                        ex.string_consts.insert(name.clone(), val);
                    }
                }
            }
            Expression::ArrowFunctionExpression(af) => {
                if let Some(expr) = af.body.as_expression() {
                    if let Some(val) = extract_str_arg_with_consts(expr, src, &ex.string_consts) {
                        if val.starts_with('/') || val.starts_with("http") {
                            ex.string_consts.insert(name.clone(), val);
                        }
                    }
                }
                is_callable = true;
                if let Some(fb) = af.body.as_function_body() {
                    body_stmts = Some(&fb.statements);
                } else if let Some(expr) = af.body.as_expression() {
                    body_expr = Some(expr);
                }
            }
            Expression::FunctionExpression(fe) => {
                is_callable = true;
                if let Some(ref b) = fe.body {
                    body_stmts = Some(&b.statements);
                }
            }
            Expression::CallExpression(call) => {
                let (root, _, _) = callee_parts(&call.callee, src);
                if root == "defineStore" {
                    is_callable = true;
                }
            }
            Expression::ObjectExpression(obj) => {
                // Service / API singleton objects (`export const fooService = { getBar: async () => ... }`)
                extract_object_methods(&name, obj, exported, src, ex);
            }
            _ => {}
        }

        if is_callable {
            let sid = format!("{}::{}@{}", ex.rel_path, name, line);
            ex.symbols.push(SymbolNode {
                id: sid.clone(),
                name: name.clone(),
                qualified_name: name.clone(),
                kind: "callable".to_string(),
                language: ex.language,
                file: ex.rel_path.clone(),
                start_line: line,
                end_line,
                exported,
                container: None,
                signature: Some(first_line(slice_text(src, vd.span.start, vd.span.end))),
                annotations: Vec::new(),
                guards: Vec::new(),
                entrypoint: None,
            });
            let mut ra = 0;
            let mut mv = 0;
            if let Some(stmts) = body_stmts {
                inspect_stmts(stmts, src, &sid, &name, ex, &mut ra, &mut mv, false);
            } else if let Some(expr) = body_expr {
                inspect_expr_calls(expr, src, &sid, &name, ex, &mut ra, &mut mv);
            } else {
                inspect_expr_calls(init, src, &sid, &name, ex, &mut ra, &mut mv);
            }
        } else if !matches!(init, Expression::ObjectExpression(_)) {
            let mut ra = 0;
            let mut mv = 0;
            inspect_expr_calls(init, src, owner_id, owner_name, ex, &mut ra, &mut mv);
        }
    }
}

fn handle_declaration(
    decl: &Declaration<'_>,
    exported: bool,
    src: &str,
    owner_id: &str,
    owner_name: &str,
    ex: &mut TsFileExtract,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            let Some(ref id) = f.id else { return };
            let name = id.name.to_string();
            let line = line_at_offset(src, f.span.start);
            let end_line = line_at_offset(src, f.span.end);
            let sid = format!("{}::{}@{}", ex.rel_path, name, line);
            ex.symbols.push(SymbolNode {
                id: sid.clone(),
                name: name.clone(),
                qualified_name: name.clone(),
                kind: "callable".to_string(),
                language: ex.language,
                file: ex.rel_path.clone(),
                start_line: line,
                end_line,
                exported,
                container: None,
                signature: Some(first_line(slice_text(src, f.span.start, f.span.end))),
                annotations: Vec::new(),
                guards: Vec::new(),
                entrypoint: None,
            });
            if let Some(ref b) = f.body {
                let mut ra = 0;
                let mut mv = 0;
                inspect_stmts(&b.statements, src, &sid, &name, ex, &mut ra, &mut mv, false);
            }
        }
        Declaration::VariableDeclaration(vd) => handle_var_decl(vd, exported, src, owner_id, owner_name, ex),
        Declaration::ClassDeclaration(cls) => {
            let Some(ref id) = cls.id else { return };
            let cname = id.name.to_string();
            let line = line_at_offset(src, cls.span.start);
            let end_line = line_at_offset(src, cls.span.end);
            let cid = format!("{}::{}@{}", ex.rel_path, cname, line);
            let cls_anns: Vec<String> = cls
                .decorators
                .iter()
                .map(|d| first_line(slice_text(src, d.span.start, d.span.end)))
                .collect();
            ex.symbols.push(SymbolNode {
                id: cid,
                name: cname.clone(),
                qualified_name: cname.clone(),
                kind: "type".to_string(),
                language: ex.language,
                file: ex.rel_path.clone(),
                start_line: line,
                end_line,
                exported,
                container: None,
                signature: None,
                annotations: cls_anns,
                guards: Vec::new(),
                entrypoint: None,
            });
            for el in &cls.body.body {
                if let ClassElement::MethodDefinition(md) = el {
                    let mname = md
                        .key
                        .static_name()
                        .map(|s| s.display().to_string())
                        .unwrap_or_else(|| "method".to_string());
                    let ml = line_at_offset(src, md.span.start);
                    let me = line_at_offset(src, md.span.end);
                    let qname = format!("{cname}.{mname}");
                    let mid = format!("{}::{}@{}", ex.rel_path, qname, ml);
                    let manns: Vec<String> = md
                        .decorators
                        .iter()
                        .map(|d| first_line(slice_text(src, d.span.start, d.span.end)))
                        .collect();
                    let mguards: Vec<String> = manns
                        .iter()
                        .filter(|a| {
                            let l = a.to_ascii_lowercase();
                            l.contains("guard") || l.contains("auth") || l.contains("role") || l.contains("perm")
                        })
                        .cloned()
                        .collect();
                    ex.symbols.push(SymbolNode {
                        id: mid.clone(),
                        name: mname,
                        qualified_name: qname.clone(),
                        kind: "callable".to_string(),
                        language: ex.language,
                        file: ex.rel_path.clone(),
                        start_line: ml,
                        end_line: me,
                        exported,
                        container: Some(cname.clone()),
                        signature: Some(first_line(slice_text(src, md.span.start, md.span.end))),
                        annotations: manns,
                        guards: mguards,
                        entrypoint: None,
                    });
                    if let Some(ref b) = md.value.body {
                        let mut ra = 0;
                        let mut mv = 0;
                        inspect_stmts(&b.statements, src, &mid, &qname, ex, &mut ra, &mut mv, false);
                    }
                }
            }
        }
        _ => {}
    }
}

pub fn parse_ts_vue_bytes_symbols(rel_path: &str, raw: &str, lang: LanguageId, is_test: bool) -> Vec<SymbolNode> {
    parse_ts_vue_str_extract(rel_path, "", lang, is_test, raw).symbols
}

pub(crate) fn parse_ts_vue_str_extract(
    rel_path: &str,
    abs_path: &str,
    lang: LanguageId,
    is_test: bool,
    raw: &str,
) -> TsFileExtract {
    let mut ex = TsFileExtract {
        rel_path: rel_path.to_string(),
        abs_path: abs_path.to_string(),
        language: lang,
        is_test,
        is_auto_import_source: rel_path.contains("/composables/")
            || rel_path.starts_with("composables/")
            || rel_path.contains("/utils/")
            || rel_path.starts_with("utils/")
            || rel_path.contains("/stores/")
            || rel_path.starts_with("stores/"),
        ..Default::default()
    };

    let virtual_src;
    let src: &str = if lang == LanguageId::Vue {
        virtual_src = extract_vue_virtual_ts(raw);
        &virtual_src
    } else {
        raw
    };
    if src.trim().is_empty() {
        return ex;
    }

    let allocator = Allocator::default();
    let stype = match lang {
        LanguageId::Javascript => SourceType::jsx(),
        _ => SourceType::tsx(),
    };
    let parsed = Parser::new(&allocator, src, stype).parse();
    let prog = &parsed.program;

    // For Vue SFC `<script setup>`, create a synthetic `<setup>` callable with Nuxt page route/middleware guards!
    let setup_id = if lang == LanguageId::Vue {
        let page_route = nuxt_page_route(rel_path);
        let mut guards = Vec::new();
        static META_RE: OnceLock<Regex> = OnceLock::new();
        let re = META_RE.get_or_init(|| Regex::new(r#"(?s)definePageMeta\s*\(\s*\{([^}]*)\}"#).unwrap());
        if let Some(cap) = re.captures(src) {
            if cap[1].contains("middleware") {
                guards.push(format!("definePageMeta({})", first_line(&cap[1])));
            }
        }
        let sid = format!("{rel_path}::<setup>@1");
        let end_line = src.lines().count().max(1) as u32;
        ex.symbols.push(SymbolNode {
            id: sid.clone(),
            name: "<setup>".to_string(),
            qualified_name: "<setup>".to_string(),
            kind: "callable".to_string(),
            language: LanguageId::Vue,
            file: rel_path.to_string(),
            start_line: 1,
            end_line,
            exported: true,
            container: None,
            signature: Some("<script setup>".to_string()),
            annotations: Vec::new(),
            guards,
            entrypoint: page_route.map(|r| EntrypointMeta {
                kind: "page".to_string(),
                method: Some("PAGE".to_string()),
                route: Some(r),
            }),
        });
        sid
    } else {
        format!("{rel_path}::<module>@1")
    };

    let mut top_ra = 0;
    let mut top_mv = 0;

    for stmt in &prog.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let spec = imp.source.value.display().to_string();
                let mut pairs = Vec::new();
                if let Some(ref specs) = imp.specifiers {
                    for sp in specs {
                        match sp {
                            oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                pairs.push((s.local.name.to_string(), s.imported.name().to_string()));
                            }
                            oxc_ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                pairs.push((s.local.name.to_string(), "default".to_string()));
                            }
                            oxc_ast::ast::ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                pairs.push((s.local.name.to_string(), "*".to_string()));
                            }
                        }
                    }
                }
                ex.imports.push(RawTsImport {
                    specifier: spec,
                    local_to_imported: pairs,
                    line: line_at_offset(src, imp.span.start),
                });
            }
            Statement::ExportDeclaration(exp) => {
                let owner_name = if lang == LanguageId::Vue { "<setup>" } else { "<module>" };
                handle_declaration(&exp.declaration, true, src, &setup_id, owner_name, &mut ex);
            }
            Statement::ExportFromDeclaration(exp) => {
                ex.imports.push(RawTsImport {
                    specifier: exp.source.value.display().to_string(),
                    local_to_imported: Vec::new(),
                    line: line_at_offset(src, exp.span.start),
                });
            }
            Statement::ExportNamedDeclaration(_) => {}
            Statement::ExportAllDeclaration(exp) => {
                ex.imports.push(RawTsImport {
                    specifier: exp.source.value.display().to_string(),
                    local_to_imported: Vec::new(),
                    line: line_at_offset(src, exp.span.start),
                });
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "default".to_string());
                    let line = line_at_offset(src, f.span.start);
                    let end_line = line_at_offset(src, f.span.end);
                    let sid = format!("{}::{}@{}", ex.rel_path, name, line);
                    ex.symbols.push(SymbolNode {
                        id: sid.clone(),
                        name: name.clone(),
                        qualified_name: name.clone(),
                        kind: "callable".to_string(),
                        language: ex.language,
                        file: ex.rel_path.clone(),
                        start_line: line,
                        end_line,
                        exported: true,
                        container: None,
                        signature: Some(first_line(slice_text(src, f.span.start, f.span.end))),
                        annotations: Vec::new(),
                        guards: Vec::new(),
                        entrypoint: None,
                    });
                    if let Some(ref b) = f.body {
                        let mut ra = 0;
                        let mut mv = 0;
                        inspect_stmts(&b.statements, src, &sid, &name, &mut ex, &mut ra, &mut mv, false);
                    }
                }
                ExportDefaultDeclarationKind::ObjectExpression(obj) => {
                    let stem = Path::new(&ex.rel_path)
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("default")
                        .to_string();
                    extract_object_methods(&stem, obj, true, src, &mut ex);
                }
                _ => {}
            },
            Statement::FunctionDeclaration(_) | Statement::ClassDeclaration(_) | Statement::VariableDeclaration(_) => {
                if let Some(decl) = stmt.as_declaration() {
                    let owner_name = if lang == LanguageId::Vue { "<setup>" } else { "<module>" };
                    handle_declaration(decl, lang == LanguageId::Vue, src, &setup_id, owner_name, &mut ex);
                }
            }
            _ => {
                inspect_stmts(
                    std::slice::from_ref(stmt),
                    src,
                    &setup_id,
                    if lang == LanguageId::Vue { "<setup>" } else { "<module>" },
                    &mut ex,
                    &mut top_ra,
                    &mut top_mv,
                    true,
                );
            }
        }
    }

    ex
}

fn parse_single_ts_vue_file(fi: &DiscoveredFile) -> TsFileExtract {
    let Ok(raw) = fs::read_to_string(&fi.abs_path) else {
        return TsFileExtract {
            rel_path: fi.rel_path.clone(),
            abs_path: fi.abs_path.clone(),
            language: fi.language,
            is_test: fi.is_test,
            ..Default::default()
        };
    };
    parse_ts_vue_str_extract(&fi.rel_path, &fi.abs_path, fi.language, fi.is_test, &raw)
}

/// Full native Rust TypeScript / JavaScript / Vue 3 / Nuxt 3 analyzer powered by VoidZero `oxc_parser` + `oxc_resolver` + incremental blake3 cache!
pub fn analyze_ts_vue_files(
    root: &Path,
    files: &[DiscoveredFile],
    graph: &mut ProjectGraph,
    mut cache: Option<&mut crate::cache::SrcproofCache>,
) {
    if files.is_empty() {
        return;
    }

    let needed_keys: Vec<(String, String)> = files
        .iter()
        .map(|fi| (fi.rel_path.clone(), fi.blob_sha.clone()))
        .collect();
    let cached_map = cache
        .as_ref()
        .map(|c| c.load_file_extracts_for("ts_vue", &needed_keys))
        .unwrap_or_default();

    let mut extracts_opt: Vec<Option<TsFileExtract>> = files
        .par_iter()
        .map(|fi| {
            cached_map
                .get(&(fi.rel_path.clone(), fi.blob_sha.clone()))
                .and_then(|raw_json| serde_json::from_str::<TsFileExtract>(raw_json).ok())
                .map(|mut ex| {
                    ex.abs_path = fi.abs_path.clone();
                    ex
                })
        })
        .collect();

    let mut to_parse: Vec<(usize, &DiscoveredFile)> = Vec::new();
    for (i, fi) in files.iter().enumerate() {
        if extracts_opt[i].is_none() {
            to_parse.push((i, fi));
        }
    }

    let newly_parsed: Vec<(usize, String, String, TsFileExtract)> = to_parse
        .par_iter()
        .map(|&(i, fi)| (i, fi.rel_path.clone(), fi.blob_sha.clone(), parse_single_ts_vue_file(fi)))
        .collect();

    if let Some(ref mut c) = cache {
        if !newly_parsed.is_empty() {
            let serialized: Vec<(String, String, String)> = newly_parsed
                .par_iter()
                .filter_map(|(_, rp, sha, ex)| {
                    serde_json::to_string(ex).ok().map(|j| (rp.clone(), sha.clone(), j))
                })
                .collect();
            let _ = c.save_file_extracts("ts_vue", &serialized);
        }
    }

    for (i, _, _, ex) in newly_parsed {
        extracts_opt[i] = Some(ex);
    }
    let extracts: Vec<TsFileExtract> = extracts_opt.into_iter().flatten().collect();

    // Configure `oxc_resolver` with automatic `tsconfig.json` discovery + Nuxt `~/`/`@/`/`@app/` aliases!
    let app_dir = if root.join("app").is_dir() {
        root.join("app")
    } else if root.join("src").is_dir() {
        root.join("src")
    } else {
        root.to_path_buf()
    };
    let root_str = root.to_string_lossy().to_string();
    let app_str = app_dir.to_string_lossy().to_string();

    let resolver = Resolver::new(ResolveOptions {
        tsconfig: Some(TsconfigDiscovery::Auto),
        extensions: vec![
            ".ts".into(),
            ".tsx".into(),
            ".vue".into(),
            ".mts".into(),
            ".js".into(),
            ".jsx".into(),
            ".mjs".into(),
            ".cjs".into(),
        ],
        extension_alias: vec![
            (".js".into(), vec![".ts".into(), ".tsx".into(), ".js".into()]),
            (".mjs".into(), vec![".mts".into(), ".mjs".into()]),
        ],
        alias: vec![
            ("~".into(), vec![AliasValue::from(app_str.clone()), AliasValue::from(root_str.clone())]),
            ("@".into(), vec![AliasValue::from(app_str.clone()), AliasValue::from(root_str.clone())]),
            ("@app".into(), vec![AliasValue::from(app_str)]),
            ("~~".into(), vec![AliasValue::from(root_str.clone())]),
            ("@@".into(), vec![AliasValue::from(root_str)]),
        ],
        ..ResolveOptions::default()
    });

    // Index exported callables by (file, name) AND Nuxt auto-imported globals (composables/utils/stores)
    let mut syms_by_file_name: FxHashMap<(&str, &str), Vec<&SymbolNode>> = FxHashMap::default();
    let mut auto_imports_by_name: FxHashMap<&str, Vec<&SymbolNode>> = FxHashMap::default();
    let mut syms_by_name_global: FxHashMap<&str, Vec<&SymbolNode>> = FxHashMap::default();

    for ex in &extracts {
        for s in &ex.symbols {
            if s.kind == "callable" {
                syms_by_file_name
                    .entry((ex.rel_path.as_str(), s.name.as_str()))
                    .or_default()
                    .push(s);
                syms_by_name_global.entry(s.name.as_str()).or_default().push(s);
                if ex.is_auto_import_source && s.exported {
                    auto_imports_by_name.entry(s.name.as_str()).or_default().push(s);
                }
            }
        }
    }

    let resolve_spec = |from_abs: &str, spec: &str| -> Option<String> {
        let dir = Path::new(from_abs).parent()?;
        let res = resolver.resolve(dir, spec).ok()?;
        let p = res.path();
        if p.starts_with(root) && !p.to_string_lossy().contains("node_modules") {
            Some(to_posix_rel(root, p))
        } else {
            None
        }
    };

    let file_consts: FxHashMap<&str, &FxHashMap<String, String>> = extracts
        .iter()
        .map(|ex| (ex.rel_path.as_str(), &ex.string_consts))
        .collect();

    let mut emitted_calls: FxHashSet<(String, String, u32)> = FxHashSet::default();
    let mut langs_seen = FxHashSet::default();

    for ex in &extracts {
        langs_seen.insert(ex.language);
        graph.symbols.extend(ex.symbols.iter().cloned());
        graph.exec_boundaries.extend(ex.exec_boundaries.iter().cloned());
        graph.test_assertions.extend(ex.test_assertions.iter().cloned());
        graph.http_client_calls.extend(ex.http_client_calls.iter().cloned());

        let mut local_sym_targets: FxHashMap<String, (String, String)> = FxHashMap::default(); // local -> (target_file, imported_name)
        let mut emitted_imp = FxHashSet::default();

        for imp in &ex.imports {
            if let Some(tf) = resolve_spec(&ex.abs_path, &imp.specifier) {
                if tf != ex.rel_path && emitted_imp.insert(tf.clone()) {
                    graph.imports.push(ImportEdge {
                        from_file: ex.rel_path.clone(),
                        to_file: tf.clone(),
                        specifier: imp.specifier.clone(),
                        line: imp.line,
                        language: ex.language,
                    });
                }
                for (loc, imp_name) in &imp.local_to_imported {
                    local_sym_targets.insert(loc.clone(), (tf.clone(), imp_name.clone()));
                }
            }
        }

        // Resolve deferred symbolic HTTP calls (e.g. `useTcFetch(SC_ROUTES.PARTNERS)` / `COLLECTION_ROUTES.EXPENSE_CAPS`)
        for (cid, cname, line, method, r_root, r_prop) in &ex.deferred_http_calls {
            let local_key = match r_prop {
                Some(p) => format!("{r_root}.{p}"),
                None => r_root.clone(),
            };
            let resolved_route = ex.string_consts.get(&local_key).cloned().or_else(|| {
                local_sym_targets.get(r_root).and_then(|(tf, imp_name)| {
                    let tconsts = file_consts.get(tf.as_str())?;
                    let target_key = match r_prop {
                        Some(p) => format!("{imp_name}.{p}"),
                        None => imp_name.clone(),
                    };
                    tconsts.get(&target_key).cloned()
                })
            });
            if let Some(route) = resolved_route {
                if route.contains('/') && (route.starts_with('/') || route.starts_with("http") || route.contains("/api/")) {
                    graph.http_client_calls.push(HttpClientCall {
                        callable_id: cid.clone(),
                        callable_name: cname.clone(),
                        file: ex.rel_path.clone(),
                        line: *line,
                        method: method.clone(),
                        route,
                    });
                }
            }
        }

        // Resolve mocks
        for mk in &ex.mocks {
            let tf = resolve_spec(&ex.abs_path, &mk.specifier);
            graph.mocks.push(MockEdge {
                test_file: mk.test_file.clone(),
                test_id: mk.test_id.clone(),
                target_file: tf,
                target_symbol_id: None,
                target_name: mk.specifier.clone(),
                mechanism: mk.mechanism.clone(),
                line: mk.line,
                confidence: "exact".to_string(),
            });
        }

        // Resolve calls: (1) local same-file symbol, (2) explicit import, (3) Nuxt auto-import!
        for rc in &ex.calls {
            let mut resolved = false;
            if rc.callee_prop.is_none() && !rc.callee_root.is_empty() {
                // 1) Same file
                if let Some(cands) = syms_by_file_name.get(&(ex.rel_path.as_str(), rc.callee_root.as_str())) {
                    for s in cands {
                        if s.id != rc.from_id && emitted_calls.insert((rc.from_id.clone(), s.id.clone(), rc.line)) {
                            graph.calls.push(CallEdge {
                                from_id: rc.from_id.clone(),
                                to_id: s.id.clone(),
                                file: rc.file.clone(),
                                line: rc.line,
                                confidence: "exact".to_string(),
                                callee_text: rc.callee_text.clone(),
                            });
                            resolved = true;
                        }
                    }
                }
                // 2) Explicit import
                if !resolved {
                    if let Some((tf, imp_name)) = local_sym_targets.get(&rc.callee_root) {
                        if let Some(cands) = syms_by_file_name.get(&(tf.as_str(), imp_name.as_str())) {
                            for s in cands {
                                if emitted_calls.insert((rc.from_id.clone(), s.id.clone(), rc.line)) {
                                    graph.calls.push(CallEdge {
                                        from_id: rc.from_id.clone(),
                                        to_id: s.id.clone(),
                                        file: rc.file.clone(),
                                        line: rc.line,
                                        confidence: "exact".to_string(),
                                        callee_text: rc.callee_text.clone(),
                                    });
                                    resolved = true;
                                }
                            }
                        }
                    }
                }
                // 3) Nuxt auto-import (`composables/`, `utils/`, `stores/`)
                if !resolved {
                    if let Some(cands) = auto_imports_by_name.get(rc.callee_root.as_str()) {
                        for s in cands.iter().take(2) {
                            if emitted_calls.insert((rc.from_id.clone(), s.id.clone(), rc.line)) {
                                graph.calls.push(CallEdge {
                                    from_id: rc.from_id.clone(),
                                    to_id: s.id.clone(),
                                    file: rc.file.clone(),
                                    line: rc.line,
                                    confidence: "exact".to_string(),
                                    callee_text: rc.callee_text.clone(),
                                });
                                resolved = true;
                            }
                        }
                    }
                }
            } else if let Some(ref prop) = rc.callee_prop {
                // Namespace import `ns.fn()` or `this.method()`
                if let Some((tf, imp_name)) = local_sym_targets.get(&rc.callee_root) {
                    if imp_name == "*" {
                        if let Some(cands) = syms_by_file_name.get(&(tf.as_str(), prop.as_str())) {
                            for s in cands {
                                if emitted_calls.insert((rc.from_id.clone(), s.id.clone(), rc.line)) {
                                    graph.calls.push(CallEdge {
                                        from_id: rc.from_id.clone(),
                                        to_id: s.id.clone(),
                                        file: rc.file.clone(),
                                        line: rc.line,
                                        confidence: "exact".to_string(),
                                        callee_text: rc.callee_text.clone(),
                                    });
                                    resolved = true;
                                }
                            }
                        }
                    }
                } else if rc.callee_root == "this" {
                    if let Some(cands) = syms_by_file_name.get(&(ex.rel_path.as_str(), prop.as_str())) {
                        for s in cands {
                            if s.id != rc.from_id && emitted_calls.insert((rc.from_id.clone(), s.id.clone(), rc.line)) {
                                graph.calls.push(CallEdge {
                                    from_id: rc.from_id.clone(),
                                    to_id: s.id.clone(),
                                    file: rc.file.clone(),
                                    line: rc.line,
                                    confidence: "exact".to_string(),
                                    callee_text: rc.callee_text.clone(),
                                });
                                resolved = true;
                            }
                        }
                    }
                }
            }

            if !resolved
                && !ex.is_test
                && !rc.callee_root.is_empty()
                && !matches!(
                    rc.callee_root.as_str(),
                    "console" | "Object" | "Array" | "Math" | "JSON" | "Promise" | "Date"
                        | "Number" | "String" | "Boolean" | "Map" | "Set" | "Error" | "RegExp"
                        | "ref" | "reactive" | "computed" | "watch" | "watchEffect" | "onMounted"
                        | "onUnmounted" | "defineProps" | "defineEmits" | "definePageMeta"
                        | "useRoute" | "useRouter" | "useRuntimeConfig" | "navigateTo"
                        | "useFetch" | "$fetch" | "fetch" | "setTimeout" | "clearTimeout"
                        | "parseInt" | "parseFloat" | "isNaN" | "encodeURIComponent"
                )
                && syms_by_name_global.contains_key(rc.callee_prop.as_deref().unwrap_or(&rc.callee_root))
            {
                graph.unresolved_calls.push(UnresolvedCall {
                    from_id: rc.from_id.clone(),
                    file: rc.file.clone(),
                    line: rc.line,
                    callee_text: rc.callee_text.clone(),
                    reason: "dynamic receiver or cross-module method call".to_string(),
                });
            }
        }
    }

    let mut lang_vec: Vec<LanguageId> = langs_seen.into_iter().collect();
    lang_vec.sort();
    graph.adapters.push(AdapterReport {
        adapter_id: "rust-oxc-vue".to_string(),
        languages: lang_vec,
        tier: "native-compiler".to_string(),
        files_analyzed: files.len(),
        notes: vec![format!(
            "VoidZero oxc_parser + oxc_resolver (tsconfig + Vue SFC + Nuxt auto-imports, {} threads)",
            rayon::current_num_threads()
        )],
    });
}

// =========================================================================
// Native Oxc Field-Sensitive PDG Extractor for TS / JS / Vue 3 Slicing!
// =========================================================================

fn oxc_collect_uses(expr: &Expression<'_>, src: &str, out: &mut Vec<String>) {
    let mut seen: FxHashSet<String> = out.iter().cloned().collect();
    fn walk(e: &Expression<'_>, src: &str, out: &mut Vec<String>, seen: &mut FxHashSet<String>) {
        match e {
            Expression::Identifier(id) => {
                if seen.insert(id.name.to_string()) {
                    out.push(id.name.to_string());
                }
            }
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                match &m.object {
                    Expression::Identifier(id) => {
                        let fk = format!("{}.{prop}", id.name);
                        if seen.insert(fk.clone()) { out.push(fk); }
                        if seen.insert(id.name.to_string()) { out.push(id.name.to_string()); }
                    }
                    Expression::ThisExpression(_) => {
                        let fk = format!("this.{prop}");
                        if seen.insert(fk.clone()) { out.push(fk); }
                    }
                    _ => walk(&m.object, src, out, seen),
                }
            }
            Expression::CallExpression(c) => {
                walk(&c.callee, src, out, seen);
                for a in &c.arguments {
                    if let Some(ae) = a.as_expression() { walk(ae, src, out, seen); }
                }
            }
            Expression::BinaryExpression(b) => { walk(&b.left, src, out, seen); walk(&b.right, src, out, seen); }
            Expression::LogicalExpression(b) => { walk(&b.left, src, out, seen); walk(&b.right, src, out, seen); }
            Expression::ConditionalExpression(c) => {
                walk(&c.test, src, out, seen);
                walk(&c.consequent, src, out, seen);
                walk(&c.alternate, src, out, seen);
            }
            Expression::UnaryExpression(u) => walk(&u.argument, src, out, seen),
            Expression::AwaitExpression(a) => walk(&a.argument, src, out, seen),
            Expression::ParenthesizedExpression(p) => walk(&p.expression, src, out, seen),
            Expression::AssignmentExpression(a) => walk(&a.right, src, out, seen),
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(ae) = el.as_expression() { walk(ae, src, out, seen); }
                }
            }
            Expression::ObjectExpression(obj) => {
                for p in &obj.properties {
                    if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) = p {
                        walk(&op.value, src, out, seen);
                    }
                }
            }
            Expression::TemplateLiteral(tl) => {
                for ex in &tl.expressions { walk(ex, src, out, seen); }
            }
            Expression::TSAsExpression(t) => walk(&t.expression, src, out, seen),
            Expression::TSNonNullExpression(t) => walk(&t.expression, src, out, seen),
            _ => {}
        }
    }
    walk(expr, src, out, &mut seen);
}

fn oxc_collect_calls(
    expr: &Expression<'_>,
    src: &str,
    assigned_to: Option<&str>,
    calls_by_line: &FxHashMap<u32, Vec<(String, String)>>,
    out: &mut Vec<SliceCallSite>,
) {
    fn walk_call(
        c: &CallExpression<'_>,
        src: &str,
        assigned_to: Option<&str>,
        calls_by_line: &FxHashMap<u32, Vec<(String, String)>>,
        out: &mut Vec<SliceCallSite>,
    ) {
        let line = line_at_offset(src, c.span.start);
        let (_, _, cname) = callee_parts(&c.callee, src);
        let arg_vars: Vec<String> = c
            .arguments
            .iter()
            .map(|a| {
                a.as_expression()
                    .map(|e| {
                        let mut v = Vec::new();
                        oxc_collect_uses(e, src, &mut v);
                        v.into_iter().next().unwrap_or_default()
                    })
                    .unwrap_or_default()
            })
            .collect();
        let cands = calls_by_line.get(&line).cloned().unwrap_or_default();
        let matched: Vec<(String, String)> = cands
            .into_iter()
            .filter(|(_, ct)| ct == &cname || cname.ends_with(ct.as_str()) || ct.ends_with(&cname))
            .take(3)
            .collect();
        if matched.is_empty() {
            out.push(SliceCallSite {
                callee_id: None,
                callee_name: cname,
                arg_vars,
                assigned_to: assigned_to.map(|s| s.to_string()),
            });
        } else {
            for (cid, _) in matched {
                out.push(SliceCallSite {
                    callee_id: Some(cid),
                    callee_name: cname.clone(),
                    arg_vars: arg_vars.clone(),
                    assigned_to: assigned_to.map(|s| s.to_string()),
                });
            }
        }
    }
    match expr {
        Expression::CallExpression(c) => walk_call(c, src, assigned_to, calls_by_line, out),
        Expression::AwaitExpression(a) => oxc_collect_calls(&a.argument, src, assigned_to, calls_by_line, out),
        Expression::ParenthesizedExpression(p) => oxc_collect_calls(&p.expression, src, assigned_to, calls_by_line, out),
        Expression::ConditionalExpression(c) => {
            oxc_collect_calls(&c.consequent, src, assigned_to, calls_by_line, out);
            oxc_collect_calls(&c.alternate, src, assigned_to, calls_by_line, out);
        }
        _ => {}
    }
}

fn oxc_collect_body_stmts(
    stmts: &[Statement<'_>],
    src: &str,
    ctrl: &[usize],
    calls_by_line: &FxHashMap<u32, Vec<(String, String)>>,
    out: &mut Vec<StmtNode>,
) {
    for st in stmts {
        let line = line_at_offset(src, st.span().start);
        let end_line = line_at_offset(src, st.span().end);
        let text = first_line(slice_text(src, st.span().start, st.span().end));
        let mut defs = Vec::new();
        let mut uses = Vec::new();
        let mut calls = Vec::new();
        let mut is_return = false;
        let mut is_throw = false;

        match st {
            Statement::BlockStatement(b) => {
                oxc_collect_body_stmts(&b.body, src, ctrl, calls_by_line, out);
                continue;
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let mut bound = None;
                    if let BindingPattern::BindingIdentifier(bi) = &decl.id {
                        bound = Some(bi.name.to_string());
                        defs.push(bi.name.to_string());
                    }
                    if let Some(ref init) = decl.init {
                        oxc_collect_uses(init, src, &mut uses);
                        oxc_collect_calls(init, src, bound.as_deref(), calls_by_line, &mut calls);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(ae) = &es.expression {
                    let lhs_txt = slice_text(src, ae.left.span().start, ae.left.span().end).trim();
                    if let Some((obj, prop)) = lhs_txt.split_once('.') {
                        defs.push(format!("{obj}.{prop}"));
                        if obj != "this" {
                            uses.push(obj.to_string());
                        }
                    } else if !lhs_txt.is_empty() {
                        defs.push(lhs_txt.to_string());
                    }
                    oxc_collect_uses(&ae.right, src, &mut uses);
                    oxc_collect_calls(&ae.right, src, Some(lhs_txt), calls_by_line, &mut calls);
                } else {
                    oxc_collect_uses(&es.expression, src, &mut uses);
                    oxc_collect_calls(&es.expression, src, None, calls_by_line, &mut calls);
                }
            }
            Statement::ReturnStatement(r) => {
                is_return = true;
                if let Some(ref arg) = r.argument {
                    oxc_collect_uses(arg, src, &mut uses);
                    oxc_collect_calls(arg, src, None, calls_by_line, &mut calls);
                }
            }
            Statement::ThrowStatement(t) => {
                is_throw = true;
                oxc_collect_uses(&t.argument, src, &mut uses);
            }
            Statement::IfStatement(ifs) => {
                oxc_collect_uses(&ifs.test, src, &mut uses);
                let idx = out.len();
                out.push(StmtNode {
                    index: idx, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl.to_vec(), calls, is_return: false, is_throw: false,
                });
                let mut next = ctrl.to_vec();
                next.push(idx);
                oxc_collect_body_stmts(std::slice::from_ref(&ifs.consequent), src, &next, calls_by_line, out);
                if let Some(ref alt) = ifs.alternate {
                    oxc_collect_body_stmts(std::slice::from_ref(alt), src, &next, calls_by_line, out);
                }
                continue;
            }
            Statement::TryStatement(tr) => {
                let idx = out.len();
                out.push(StmtNode {
                    index: idx, line, end_line, text, defs, uses,
                    ast_ctrl_parents: ctrl.to_vec(), calls, is_return: false, is_throw: false,
                });
                let mut next = ctrl.to_vec();
                next.push(idx);
                oxc_collect_body_stmts(&tr.block.body, src, &next, calls_by_line, out);
                if let Some(ref h) = tr.handler {
                    let c_idx = out.len();
                    let mut cdefs = Vec::new();
                    if let Some(ref p) = h.param {
                        if let BindingPattern::BindingIdentifier(bi) = &p.pattern {
                            cdefs.push(bi.name.to_string());
                        }
                    }
                    out.push(StmtNode {
                        index: c_idx,
                        line: line_at_offset(src, h.span.start),
                        end_line: line_at_offset(src, h.span.end),
                        text: first_line(slice_text(src, h.span.start, h.span.end)),
                        defs: cdefs,
                        uses: Vec::new(),
                        ast_ctrl_parents: next.clone(),
                        calls: Vec::new(),
                        is_return: false,
                        is_throw: false,
                    });
                    let mut cnext = next.clone();
                    cnext.push(c_idx);
                    oxc_collect_body_stmts(&h.body.body, src, &cnext, calls_by_line, out);
                }
                if let Some(ref f) = tr.finalizer {
                    oxc_collect_body_stmts(&f.body, src, &next, calls_by_line, out);
                }
                continue;
            }
            _ => {}
        }

        let idx = out.len();
        out.push(StmtNode {
            index: idx,
            line,
            end_line,
            text,
            defs,
            uses,
            ast_ctrl_parents: ctrl.to_vec(),
            calls,
            is_return,
            is_throw,
        });
    }
}

pub fn extract_ts_vue_pdgs(
    rel_file: &str,
    raw_bytes: &[u8],
    lang: LanguageId,
    file_syms: &[&SymbolNode],
    calls_by_line: &FxHashMap<u32, Vec<(String, String)>>,
) -> Vec<CallablePdg> {
    let raw = String::from_utf8_lossy(raw_bytes);
    let virtual_src;
    let src: &str = if lang == LanguageId::Vue {
        virtual_src = extract_vue_virtual_ts(&raw);
        &virtual_src
    } else {
        &raw
    };
    if src.trim().is_empty() {
        return Vec::new();
    }
    let allocator = Allocator::default();
    let stype = if lang == LanguageId::Javascript { SourceType::jsx() } else { SourceType::tsx() };
    let parsed = Parser::new(&allocator, src, stype).parse();
    let mut out = Vec::new();

    let mut build_fn = |name: String, start: u32, end: u32, header: String, params: Vec<String>, body: &FunctionBody<'_>| {
        let matched = file_syms
            .iter()
            .find(|s| s.start_line == start && s.end_line == end)
            .or_else(|| file_syms.iter().find(|s| s.qualified_name == name && (s.start_line as i64 - start as i64).abs() <= 2));
        let sid = matched
            .map(|s| s.id.clone())
            .unwrap_or_else(|| format!("{rel_file}::{name}@{start}"));
        let qname = matched.map(|s| s.qualified_name.clone()).unwrap_or(name);
        let mut stmts = Vec::new();
        oxc_collect_body_stmts(&body.statements, src, &[], calls_by_line, &mut stmts);
        out.push(build_pdg_from_stmts(sid, qname, rel_file.to_string(), lang, start, end, header, params, stmts));
    };

    for st in &parsed.program.body {
        let decl = match st {
            Statement::ExportDeclaration(e) => Some(&e.declaration),
            Statement::FunctionDeclaration(_) | Statement::VariableDeclaration(_) | Statement::ClassDeclaration(_) => st.as_declaration(),
            _ => None,
        };
        if let Some(d) = decl {
            match d {
                Declaration::FunctionDeclaration(f) => {
                    if let (Some(id), Some(body)) = (&f.id, &f.body) {
                        let params = f
                            .params
                            .items
                            .iter()
                            .filter_map(|p| match &p.pattern {
                                BindingPattern::BindingIdentifier(bi) => Some(bi.name.to_string()),
                                _ => None,
                            })
                            .collect();
                        build_fn(
                            id.name.to_string(),
                            line_at_offset(src, f.span.start),
                            line_at_offset(src, f.span.end),
                            first_line(slice_text(src, f.span.start, f.span.end)),
                            params,
                            body,
                        );
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for decl in &vd.declarations {
                        let BindingPattern::BindingIdentifier(bi) = &decl.id else { continue };
                        if let Some(Expression::ArrowFunctionExpression(af)) = &decl.init {
                            let params = af
                                .params
                                .items
                                .iter()
                                .filter_map(|p| match &p.pattern {
                                    BindingPattern::BindingIdentifier(bi) => Some(bi.name.to_string()),
                                    _ => None,
                                })
                                .collect();
                            if let Some(fb) = af.body.as_function_body() {
                                build_fn(
                                    bi.name.to_string(),
                                    line_at_offset(src, decl.span.start),
                                    line_at_offset(src, decl.span.end),
                                    first_line(slice_text(src, vd.span.start, vd.span.end)),
                                    params,
                                    fb,
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // For Vue `<script setup>`, also build a `<setup>` PDG covering top-level statements
    if lang == LanguageId::Vue {
        let mut stmts = Vec::new();
        oxc_collect_body_stmts(&parsed.program.body, src, &[], calls_by_line, &mut stmts);
        let sid = format!("{rel_file}::<setup>@1");
        let end_line = src.lines().count().max(1) as u32;
        out.push(build_pdg_from_stmts(
            sid,
            "<setup>".to_string(),
            rel_file.to_string(),
            LanguageId::Vue,
            1,
            end_line,
            "<script setup>".to_string(),
            Vec::new(),
            stmts,
        ));
    }

    out
}
