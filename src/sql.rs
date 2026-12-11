use crate::types::{ProjectGraph, SymbolNode, normalize_route_pattern};
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use sqlparser::ast::{
    Expr, FromTable, ObjectName, Query, SetExpr, Statement, TableFactor, TableWithJoins, Value,
};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinkedEntity {
    pub entity: String,
    pub file: String,
    pub line: u32,
    pub table: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinkedGuardOrEndpoint {
    pub symbol: String,
    pub file: String,
    pub line: u32,
    pub matched_token: String,
    pub via: String, // "guard" | "route" | "code_ref"
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlImpactEntry {
    pub sql_file: String,
    pub parsed_with_ast: bool,
    pub categories: Vec<String>,
    pub tables: Vec<String>,
    pub permission_or_route_tokens: Vec<String>,
    pub linked_entities: Vec<LinkedEntity>,
    pub linked_guards_or_endpoints: Vec<LinkedGuardOrEndpoint>,
}

fn clean_ident(raw: &str) -> String {
    let stripped = raw.trim().trim_matches(|c| matches!(c, '"' | '`' | '[' | ']'));
    let tail = stripped.rsplit('.').next().unwrap_or(stripped);
    tail.trim_matches(|c| matches!(c, '"' | '`' | '[' | ']'))
        .to_ascii_lowercase()
}

fn obj_name_table(name: &ObjectName) -> String {
    clean_ident(&name.to_string())
}

fn pascal_to_snake(name: &str) -> String {
    let trimmed = name.strip_suffix("Entity").unwrap_or(name);
    let mut out = String::with_capacity(trimmed.len() + 8);
    for (i, ch) in trimmed.chars().enumerate() {
        if ch.is_ascii_uppercase() && i > 0 {
            out.push('_');
        }
        out.push(ch.to_ascii_lowercase());
    }
    out
}

fn extract_entity_table(sym: &SymbolNode) -> Option<String> {
    static TABLE_ANN_RE: OnceLock<Regex> = OnceLock::new();
    let re = TABLE_ANN_RE
        .get_or_init(|| Regex::new(r#"(?i)@Table\s*\([^)]*name\s*=\s*["']([^"']+)["']"#).unwrap());
    for ann in &sym.annotations {
        if let Some(cap) = re.captures(ann) {
            return Some(clean_ident(&cap[1]));
        }
    }
    let is_entity = sym.annotations.iter().any(|a| a.starts_with("@Entity"))
        || (sym.kind == "type" && sym.name.ends_with("Entity"));
    if is_entity {
        Some(pascal_to_snake(&sym.name))
    } else {
        None
    }
}

fn is_noise_token(val: &str) -> bool {
    matches!(
        val,
        "PRIMARY_KEY"
            | "FOREIGN_KEY"
            | "NOT_NULL"
            | "CURRENT_TIMESTAMP"
            | "CURRENT_DATE"
            | "DOUBLE_PRECISION"
            | "TIMESTAMP_WITH"
            | "IF_EXISTS"
            | "IF_NOT_EXISTS"
    )
}

fn maybe_record_token(val: &str, tokens: &mut FxHashSet<String>) {
    let v = val.trim();
    if v.len() < 4 || v.len() > 120 {
        return;
    }
    let is_upper_snake = v.contains('_')
        && v.bytes().next().map(|b| b.is_ascii_uppercase()).unwrap_or(false)
        && v.bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_');
    if is_upper_snake && !is_noise_token(v) {
        tokens.insert(v.to_string());
    } else if v.starts_with('/') && v[1..].contains('/') && !v.contains(' ') {
        tokens.insert(v.to_string());
    }
}

fn walk_table_factor(tf: &TableFactor, tables: &mut FxHashSet<String>, tokens: &mut FxHashSet<String>) {
    match tf {
        TableFactor::Table { name, .. } => {
            tables.insert(obj_name_table(name));
        }
        TableFactor::Derived { subquery, .. } => walk_query(subquery, tables, tokens),
        TableFactor::NestedJoin { table_with_joins, .. } => walk_twj(table_with_joins, tables, tokens),
        _ => {}
    }
}

fn walk_twj(twj: &TableWithJoins, tables: &mut FxHashSet<String>, tokens: &mut FxHashSet<String>) {
    walk_table_factor(&twj.relation, tables, tokens);
    for j in &twj.joins {
        walk_table_factor(&j.relation, tables, tokens);
    }
}

fn walk_expr(expr: &Expr, tables: &mut FxHashSet<String>, tokens: &mut FxHashSet<String>) {
    match expr {
        Expr::Value(v) => {
            if let Value::SingleQuotedString(s) | Value::DoubleQuotedString(s) = &v.value {
                maybe_record_token(s, tokens);
            }
        }
        Expr::BinaryOp { left, right, .. } => {
            walk_expr(left, tables, tokens);
            walk_expr(right, tables, tokens);
        }
        Expr::In { expr, target, .. } => {
            walk_expr(expr, tables, tokens);
            match target {
                sqlparser::ast::InTarget::List(list) => {
                    for item in list {
                        walk_expr(item, tables, tokens);
                    }
                }
                sqlparser::ast::InTarget::Subquery(subquery) => {
                    walk_query(subquery, tables, tokens);
                }
                sqlparser::ast::InTarget::Unnest(inner) => {
                    walk_expr(inner, tables, tokens);
                }
                sqlparser::ast::InTarget::Table { name, .. } => {
                    tables.insert(clean_ident(&name.to_string()));
                }
            }
        }
        Expr::Tuple(items) => {
            for item in items {
                walk_expr(item, tables, tokens);
            }
        }
        Expr::Nested(inner) | Expr::UnaryOp { expr: inner, .. } => walk_expr(inner, tables, tokens),
        Expr::Subquery(q) | Expr::Exists { subquery: q, .. } => walk_query(q, tables, tokens),
        Expr::Case {
            operand,
            conditions,
            else_result,
            ..
        } => {
            if let Some(op) = operand {
                walk_expr(op, tables, tokens);
            }
            for cw in conditions {
                walk_expr(&cw.condition, tables, tokens);
                walk_expr(&cw.result, tables, tokens);
            }
            if let Some(el) = else_result {
                walk_expr(el, tables, tokens);
            }
        }
        _ => {}
    }
}

fn walk_query(q: &Query, tables: &mut FxHashSet<String>, tokens: &mut FxHashSet<String>) {
    if let Some(with) = &q.with {
        for cte in &with.cte_tables {
            walk_query(&cte.query, tables, tokens);
        }
    }
    match q.body.as_ref() {
        SetExpr::Select(sel) => {
            for twj in &sel.from {
                walk_twj(twj, tables, tokens);
            }
            if let Some(w) = &sel.selection {
                walk_expr(w, tables, tokens);
            }
        }
        SetExpr::Values(vals) => {
            for row in &vals.rows {
                for e in &row.content {
                    walk_expr(e, tables, tokens);
                }
            }
        }
        SetExpr::SetOperation { left, right, .. } => {
            if let SetExpr::Select(s) = left.as_ref() {
                for twj in &s.from {
                    walk_twj(twj, tables, tokens);
                }
            }
            if let SetExpr::Select(s) = right.as_ref() {
                for twj in &s.from {
                    walk_twj(twj, tables, tokens);
                }
            }
        }
        SetExpr::Query(inner) => walk_query(inner, tables, tokens),
        _ => {}
    }
}

fn parse_sql_ast(
    raw_sql: &str,
    categories: &mut FxHashSet<String>,
    tables: &mut FxHashSet<String>,
    tokens: &mut FxHashSet<String>,
) -> bool {
    let dialect = PostgreSqlDialect {};
    let Ok(stmts) = Parser::parse_sql(&dialect, raw_sql) else {
        return false;
    };
    if stmts.is_empty() {
        return false;
    }
    for stmt in &stmts {
        match stmt {
            Statement::CreateTable(ct) => {
                categories.insert("create_table".to_string());
                tables.insert(obj_name_table(&ct.name));
            }
            Statement::AlterTable(at) => {
                categories.insert("alter_table".to_string());
                tables.insert(obj_name_table(&at.name));
            }
            Statement::Drop { names, .. } => {
                categories.insert("drop_table".to_string());
                for n in names {
                    tables.insert(obj_name_table(n));
                }
            }
            Statement::Delete(del) => {
                categories.insert("delete_rows".to_string());
                let from_twjs = match &del.from {
                    FromTable::WithFromKeyword(v) | FromTable::WithoutKeyword(v) => v,
                };
                for twj in from_twjs {
                    walk_twj(twj, tables, tokens);
                }
                if let Some(using) = &del.using {
                    for twj in using {
                        walk_twj(twj, tables, tokens);
                    }
                }
                if let Some(sel) = &del.selection {
                    walk_expr(sel, tables, tokens);
                }
            }
            Statement::Update(upd) => {
                categories.insert("update_rows".to_string());
                walk_twj(&upd.table, tables, tokens);
                if let Some(from) = &upd.from {
                    match from {
                        sqlparser::ast::UpdateTableFromKind::BeforeSet(v)
                        | sqlparser::ast::UpdateTableFromKind::AfterSet(v) => {
                            for twj in v {
                                walk_twj(twj, tables, tokens);
                            }
                        }
                    }
                }
                for a in &upd.assignments {
                    walk_expr(&a.value, tables, tokens);
                }
                if let Some(sel) = &upd.selection {
                    walk_expr(sel, tables, tokens);
                }
            }
            Statement::Insert(ins) => {
                categories.insert("insert_rows".to_string());
                if let sqlparser::ast::TableObject::TableName(name) = &ins.table {
                    tables.insert(obj_name_table(name));
                }
                if let Some(src) = &ins.source {
                    walk_query(src, tables, tokens);
                }
            }
            Statement::Grant { .. } => {
                categories.insert("grant_privilege".to_string());
            }
            Statement::Revoke { .. } => {
                categories.insert("permission_or_route_revocation".to_string());
            }
            _ => {}
        }
    }
    true
}

fn parse_sql_fallback(
    raw_sql: &str,
    categories: &mut FxHashSet<String>,
    tables: &mut FxHashSet<String>,
    tokens: &mut FxHashSet<String>,
) {
    static COMMENT_RE: OnceLock<Regex> = OnceLock::new();
    static TABLE_PATTERNS: OnceLock<Vec<(Regex, &'static str)>> = OnceLock::new();
    static USING_RE: OnceLock<Regex> = OnceLock::new();
    static STR_RE: OnceLock<Regex> = OnceLock::new();

    let clean = COMMENT_RE
        .get_or_init(|| Regex::new(r"(?s)/\*.*?\*/|--[^\n]*").unwrap())
        .replace_all(raw_sql, " ");
    let pats = TABLE_PATTERNS.get_or_init(|| {
        vec![
            (Regex::new(r#"(?i)\bCREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?([A-Za-z0-9_."`\[\]]+)"#).unwrap(), "create_table"),
            (Regex::new(r#"(?i)\bALTER\s+TABLE\s+(?:IF\s+EXISTS\s+)?(?:ONLY\s+)?([A-Za-z0-9_."`\[\]]+)"#).unwrap(), "alter_table"),
            (Regex::new(r#"(?i)\bDROP\s+TABLE\s+(?:IF\s+EXISTS\s+)?([A-Za-z0-9_."`\[\]]+)"#).unwrap(), "drop_table"),
            (Regex::new(r#"(?i)\bDELETE\s+FROM\s+([A-Za-z0-9_."`\[\]]+)"#).unwrap(), "delete_rows"),
            (Regex::new(r#"(?i)\bUPDATE\s+([A-Za-z0-9_."`\[\]]+)\s+SET\b"#).unwrap(), "update_rows"),
            (Regex::new(r#"(?i)\bINSERT\s+INTO\s+([A-Za-z0-9_."`\[\]]+)"#).unwrap(), "insert_rows"),
        ]
    });
    for (re, cat) in pats {
        for cap in re.captures_iter(&clean) {
            tables.insert(clean_ident(&cap[1]));
            categories.insert((*cat).to_string());
        }
    }
    let using_re = USING_RE.get_or_init(|| Regex::new(r"(?i)\bUSING\s+([^;\n]+?)(?:\bWHERE\b|\bRETURNING\b|;|$)").unwrap());
    for cap in using_re.captures_iter(&clean) {
        for part in cap[1].split(',') {
            if let Some(ident) = part.split_whitespace().next() {
                let low = ident.to_ascii_lowercase();
                if !matches!(low.as_str(), "select" | "lateral" | "unnest" | "") {
                    tables.insert(clean_ident(ident));
                }
            }
        }
    }
    let str_re = STR_RE.get_or_init(|| Regex::new(r"'([^'\n]{4,120})'").unwrap());
    for cap in str_re.captures_iter(&clean) {
        maybe_record_token(&cap[1], tokens);
    }
}

/// Real SQL AST analyzer (`sqlparser` + vendor DDL fallback) cross-linking modified `.sql` migrations
/// to JPA `@Entity`/`@Table` classes, `@PermissionRequired`/`@PreAuthorize` guards, permission constants, and HTTP routes.
pub fn analyze_sql_diff_impact(
    root: &Path,
    changed_files: &[String],
    graph: &ProjectGraph,
) -> Vec<SqlImpactEntry> {
    let sql_files: Vec<&String> = changed_files
        .iter()
        .filter(|f| f.to_ascii_lowercase().ends_with(".sql"))
        .collect();
    if sql_files.is_empty() {
        return Vec::new();
    }

    let mut entities_by_table: FxHashMap<String, Vec<LinkedEntity>> = FxHashMap::default();
    for sym in &graph.symbols {
        if sym.kind != "type" {
            continue;
        }
        if let Some(tbl) = extract_entity_table(sym) {
            entities_by_table.entry(tbl.clone()).or_default().push(LinkedEntity {
                entity: sym.qualified_name.clone(),
                file: sym.file.clone(),
                line: sym.start_line,
                table: tbl,
            });
        }
    }

    let guarded_callables: Vec<&SymbolNode> = graph
        .symbols
        .iter()
        .filter(|s| s.kind == "callable" && !s.guards.is_empty())
        .collect();
    let http_endpoints: Vec<&SymbolNode> = graph
        .symbols
        .iter()
        .filter(|s| {
            s.kind == "callable"
                && s.entrypoint
                    .as_ref()
                    .map(|e| e.kind == "http" && e.route.is_some())
                    .unwrap_or(false)
        })
        .collect();

    // Lazy cache of permission/access/security files for resolving `static final String` permission constants
    let mut perm_files_cache: Option<Vec<(String, String)>> = None;
    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();

    let mut results = Vec::new();

    for rel in sql_files {
        let abs = root.join(rel);
        let Ok(raw_sql) = fs::read_to_string(&abs) else {
            continue;
        };

        let mut categories = FxHashSet::default();
        let mut tables = FxHashSet::default();
        let mut tokens = FxHashSet::default();

        let parsed_with_ast = parse_sql_ast(&raw_sql, &mut categories, &mut tables, &mut tokens);
        if !parsed_with_ast {
            parse_sql_fallback(&raw_sql, &mut categories, &mut tables, &mut tokens);
        } else {
            // Also catch any quoted tokens inside PostgreSQL dollar-quoted or vendor blocks
            static STR_RE2: OnceLock<Regex> = OnceLock::new();
            let re = STR_RE2.get_or_init(|| Regex::new(r"'([^'\n]{4,120})'").unwrap());
            for cap in re.captures_iter(&raw_sql) {
                maybe_record_token(&cap[1], &mut tokens);
            }
        }

        let lower_rel = rel.to_ascii_lowercase();
        if (lower_rel.contains("revoke") || lower_rel.contains("drop") || lower_rel.contains("delete"))
            && (lower_rel.contains("role")
                || lower_rel.contains("perm")
                || lower_rel.contains("route")
                || lower_rel.contains("auth")
                || lower_rel.contains("acl"))
        {
            categories.insert("permission_or_route_revocation".to_string());
        }

        let mut linked_entities = Vec::new();
        let mut seen_ent = FxHashSet::default();
        for tbl in &tables {
            if let Some(list) = entities_by_table.get(tbl) {
                for e in list {
                    if seen_ent.insert((e.file.clone(), e.entity.clone())) {
                        linked_entities.push(e.clone());
                    }
                }
            }
        }

        let mut linked_guards = Vec::new();
        let mut seen_link = FxHashSet::default();
        for tok in &tokens {
            if tok.starts_with('/') {
                let ntok = normalize_route_pattern(tok.trim_end_matches('*'));
                for ep in &http_endpoints {
                    if let Some(route) = ep.entrypoint.as_ref().and_then(|e| e.route.as_deref()) {
                        let ep_norm = normalize_route_pattern(route);
                        if ep_norm == ntok || (ntok.len() >= 10 && ep_norm.starts_with(&ntok)) {
                            if seen_link.insert((ep.id.clone(), tok.clone())) && linked_guards.len() < 20 {
                                linked_guards.push(LinkedGuardOrEndpoint {
                                    symbol: ep.qualified_name.clone(),
                                    file: ep.file.clone(),
                                    line: ep.start_line,
                                    matched_token: tok.clone(),
                                    via: "route".to_string(),
                                });
                            }
                        }
                    }
                }
            } else {
                let mut matched = false;
                for gs in &guarded_callables {
                    if gs.guards.iter().any(|g| g.contains(tok.as_str())) {
                        matched = true;
                        if seen_link.insert((gs.id.clone(), tok.clone())) && linked_guards.len() < 20 {
                            linked_guards.push(LinkedGuardOrEndpoint {
                                symbol: gs.qualified_name.clone(),
                                file: gs.file.clone(),
                                line: gs.start_line,
                                matched_token: tok.clone(),
                                via: "guard".to_string(),
                            });
                        }
                    }
                }
                if !matched && tok.len() >= 8 && linked_guards.len() < 20 {
                    let perm_files = perm_files_cache.get_or_insert_with(|| {
                        let mut list = Vec::new();
                        for f in &graph.files {
                            if test_set.contains(f.as_str()) {
                                continue;
                            }
                            let lf = f.to_ascii_lowercase();
                            if !(lf.contains("permission")
                                || lf.contains("access")
                                || lf.contains("security")
                                || lf.contains("hierarchy")
                                || lf.contains("role")
                                || lf.contains("auth"))
                            {
                                continue;
                            }
                            if let Ok(content) = fs::read_to_string(root.join(f)) {
                                if content.len() <= 200_000 {
                                    list.push((f.clone(), content));
                                }
                            }
                            if list.len() >= 250 {
                                break;
                            }
                        }
                        list
                    });
                    let needle = format!("\"{tok}\"");
                    for (pf, content) in perm_files.iter() {
                        if let Some(pos) = content.find(&needle) {
                            let line = content[..pos].bytes().filter(|&b| b == b'\n').count() as u32 + 1;
                            let sym_name = pf
                                .rsplit('/')
                                .next()
                                .unwrap_or(pf)
                                .split('.')
                                .next()
                                .unwrap_or(pf)
                                .to_string();
                            if seen_link.insert((pf.clone(), tok.clone())) && linked_guards.len() < 20 {
                                linked_guards.push(LinkedGuardOrEndpoint {
                                    symbol: sym_name,
                                    file: pf.clone(),
                                    line,
                                    matched_token: tok.clone(),
                                    via: "code_ref".to_string(),
                                });
                            }
                        }
                    }
                }
            }
        }

        let mut cats_v: Vec<String> = categories.into_iter().collect();
        cats_v.sort();
        let mut tbls_v: Vec<String> = tables.into_iter().collect();
        tbls_v.sort();
        tbls_v.truncate(15);
        let mut toks_v: Vec<String> = tokens.into_iter().collect();
        toks_v.sort();
        toks_v.truncate(15);
        linked_entities.truncate(15);

        results.push(SqlImpactEntry {
            sql_file: rel.clone(),
            parsed_with_ast,
            categories: cats_v,
            tables: tbls_v,
            permission_or_route_tokens: toks_v,
            linked_entities,
            linked_guards_or_endpoints: linked_guards,
        });
    }

    results
}
