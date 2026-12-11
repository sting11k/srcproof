use crate::types::{
    AdapterReport, CallEdge, DiscoveredFile, EntrypointMeta, ExecBoundaryFact, ImportEdge,
    LanguageId, MethodBoundaryHint, MockEdge, ProjectGraph, SecurityRuleFact, StateEdge,
    SymbolNode, TestAssertionFact, UnresolvedCall, normalize_route_pattern,
};
use cafebabe::attributes::AttributeData;
use cafebabe::bytecode::Opcode;
use rayon::prelude::*;
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use tree_sitter::{Node, Parser};

const EXTERNAL_PKG_PREFIXES: &[&str] = &[
    "java.", "javax.", "jakarta.", "org.springframework.", "org.junit.", "org.mockito.",
    "org.assertj.", "org.slf4j.", "org.apache.", "org.hibernate.", "com.fasterxml.",
    "lombok.", "io.swagger.", "io.micrometer.", "org.mapstruct.", "org.javers.",
    "org.testcontainers.", "net.bytebuddy.", "com.google.", "com.querydsl.",
    "org.hamcrest.", "io.jsonwebtoken.", "org.springdoc.", "com.zaxxer.",
];

fn is_external_type(name: &str) -> bool {
    matches!(
        name,
        "String" | "Integer" | "Long" | "Double" | "Float" | "Boolean" | "Byte" | "Short"
            | "Character" | "Object" | "Class" | "Void" | "Number" | "BigDecimal" | "BigInteger"
            | "List" | "ArrayList" | "LinkedList" | "Set" | "HashSet" | "LinkedHashSet"
            | "TreeSet" | "Map" | "HashMap" | "LinkedHashMap" | "ConcurrentHashMap" | "TreeMap"
            | "Collection" | "Collections" | "Arrays" | "Objects" | "Optional" | "Stream"
            | "Collectors" | "IntStream" | "LongStream" | "LocalDate" | "LocalDateTime"
            | "ZonedDateTime" | "Instant" | "Duration" | "Period" | "Date" | "UUID"
            | "StringBuilder" | "StringBuffer" | "Pattern" | "Matcher" | "Math" | "System"
            | "Thread" | "CompletableFuture" | "Future" | "Executor" | "ExecutorService"
            | "Function" | "BiFunction" | "Predicate" | "Consumer" | "Supplier" | "Runnable"
            | "Callable" | "Comparator" | "Iterator" | "Iterable" | "Exception"
            | "RuntimeException" | "Throwable" | "IllegalArgumentException"
            | "IllegalStateException" | "NullPointerException" | "IOException"
            | "Path" | "Paths" | "Files" | "File" | "InputStream" | "OutputStream"
            | "ByteArrayInputStream" | "ByteArrayOutputStream" | "BufferedReader"
            | "Logger" | "LoggerFactory" | "log" | "ResponseEntity" | "HttpHeaders"
            | "HttpStatus" | "MediaType" | "Page" | "Pageable" | "PageRequest" | "Sort"
            | "Slice" | "Specification" | "ObjectMapper" | "JsonNode" | "MockMvc"
            | "ResultActions" | "MvcResult" | "WebTestClient" | "Assertions" | "Mockito"
            | "BDDMockito" | "ArgumentCaptor" | "ArgumentMatchers" | "EntityManager"
            | "EntityManagerFactory" | "Query" | "TypedQuery" | "CriteriaBuilder"
            | "TransactionSynchronizationManager" | "MultipartFile" | "HttpServletRequest"
            | "HttpServletResponse" | "Authentication" | "SecurityContextHolder"
            | "SecurityFilterChain" | "HttpSecurity" | "ContentDisposition"
    )
}

fn is_fluent_test_root(name: &str) -> bool {
    matches!(
        name,
        "assertThat" | "assertThatThrownBy" | "assertThatCode" | "assertEquals" | "assertNotNull"
            | "assertNull" | "assertTrue" | "assertFalse" | "assertThrows" | "assertDoesNotThrow"
            | "assertAll" | "assertArrayEquals" | "assertIterableEquals" | "assertSame"
            | "assertNotEquals" | "fail" | "when" | "given" | "verify" | "doReturn" | "doThrow"
            | "doNothing" | "doAnswer" | "mock" | "spy" | "lenient" | "inOrder"
            | "verifyNoInteractions" | "verifyNoMoreInteractions" | "any" | "anyString"
            | "anyLong" | "anyInt" | "anyList" | "eq" | "isNull" | "notNull" | "argThat"
            | "get" | "post" | "put" | "patch" | "delete" | "multipart" | "status" | "jsonPath"
            | "content" | "header" | "print" | "expect"
    )
}

fn is_real_assert_call(name: &str) -> bool {
    name.starts_with("assert")
        || matches!(
            name,
            "fail" | "andExpect" | "andExpectAll" | "expectStatus" | "expectBody"
                | "expectHeader" | "expectJsonPath" | "isEqualTo" | "isNotNull" | "isNull"
                | "isTrue" | "isFalse" | "contains" | "containsExactly" | "hasSize"
                | "isEmpty" | "isNotEmpty" | "isInstanceOf" | "hasMessageContaining"
                | "isGreaterThan" | "isLessThan" | "isZero" | "isPositive"
        )
}

fn is_mock_verify_call(name: &str) -> bool {
    matches!(
        name,
        "verify" | "verifyNoInteractions" | "verifyNoMoreInteractions" | "inOrder"
    )
}

fn is_orm_listener_interface(name: &str) -> bool {
    matches!(
        name,
        "PostInsertEventListener" | "PostUpdateEventListener" | "PostDeleteEventListener"
            | "PreInsertEventListener" | "PreUpdateEventListener" | "PreDeleteEventListener"
            | "PostCommitInsertEventListener" | "PostCommitUpdateEventListener"
            | "PostCommitDeleteEventListener" | "SaveOrUpdateEventListener"
            | "FlushEventListener" | "LoadEventListener"
    )
}

fn is_guard_annotation(short_name: &str) -> bool {
    let l = short_name.to_ascii_lowercase();
    l.contains("preauthorize")
        || l.contains("postauthorize")
        || l.contains("secured")
        || l.contains("rolesallowed")
        || l.contains("transactional")
        || l.contains("permission")
        || l.contains("auth")
        || l.contains("role")
        || l.contains("guard")
        || l.contains("ratelimit")
}

fn is_test_annotation(short_name: &str) -> bool {
    matches!(
        short_name,
        "Test" | "ParameterizedTest" | "RepeatedTest" | "TestFactory" | "TestTemplate"
    )
}

fn spring_http_method(short_name: &str) -> Option<&'static str> {
    match short_name {
        "GetMapping" => Some("GET"),
        "PostMapping" => Some("POST"),
        "PutMapping" => Some("PUT"),
        "PatchMapping" => Some("PATCH"),
        "DeleteMapping" => Some("DELETE"),
        "RequestMapping" => Some("ANY"),
        _ => None,
    }
}

fn test_http_client_method(name: &str) -> Option<&'static str> {
    match name {
        "get" => Some("GET"),
        "post" | "multipart" => Some("POST"),
        "put" => Some("PUT"),
        "patch" => Some("PATCH"),
        "delete" => Some("DELETE"),
        "uri" | "request" => Some("ANY"),
        _ => None,
    }
}

fn clean_type_name(raw: &str) -> String {
    let mut s = raw.trim();
    if let Some(idx) = s.find('<') {
        s = &s[..idx];
    }
    s = s.trim_end_matches("[]").trim_end_matches("...").trim();
    if let Some(dot) = s.rfind('.') {
        s = &s[dot + 1..];
    }
    s.to_string()
}

fn join_route(prefix: &str, sub: &str) -> String {
    let combined = format!("{prefix}/{sub}");
    let mut out = String::with_capacity(combined.len() + 1);
    let mut prev_slash = false;
    for ch in combined.chars() {
        if ch == '/' {
            if !prev_slash {
                out.push('/');
                prev_slash = true;
            }
        } else {
            out.push(ch);
            prev_slash = false;
        }
    }
    if !out.starts_with('/') {
        out.insert(0, '/');
    }
    if out.len() > 1 && out.ends_with('/') {
        out.pop();
    }
    out
}

fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
}

fn short_ann_name(ann_text: &str) -> String {
    let body = ann_text.trim().trim_start_matches('@');
    let head = body.split('(').next().unwrap_or(body).trim();
    head.rsplit('.').next().unwrap_or(head).to_string()
}

fn extract_quoted_strings(text: &str) -> Vec<String> {
    static Q_RE: OnceLock<Regex> = OnceLock::new();
    let re = Q_RE.get_or_init(|| Regex::new(r#""([^"\\]*(?:\\.[^"\\]*)*)""#).unwrap());
    re.captures_iter(text).map(|c| c[1].to_string()).collect()
}

fn is_broad_caught_type(caught: &str) -> bool {
    for part in caught.split('|') {
        let t = clean_type_name(part);
        if matches!(
            t.as_str(),
            "Exception" | "RuntimeException" | "Throwable"
        ) || t.contains("DataAccessException")
            || t.contains("PersistenceException")
            || t.contains("SQLException")
            || t.contains("TransactionException")
        {
            return true;
        }
    }
    false
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawImport {
    specifier: String,
    wildcard: bool,
    is_static: bool,
    line: u32,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct RawTypeInfo {
    simple_name: String,
    fqn: String,
    file: String,
    parents: Vec<String>,
    lombok_getter: bool,
    lombok_setter: bool,
    lombok_builder: bool,
    is_record: bool,
    field_types: FxHashMap<String, String>,
    field_state_ids: FxHashMap<String, String>,
    string_constants: FxHashMap<String, String>,
    route_helpers: FxHashMap<String, String>,
    enum_route_values: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct MethodMeta {
    id: String,
    owner_fqn: String,
    owner_simple: String,
    name: String,
    qname: String,
    param_count: usize,
    return_type: String,
    file: String,
    line: u32,
    is_transactional: bool,
    has_method_transactional: bool,
    has_distinct_tx_propagation: bool,
    is_async: bool,
    swallows_exception: bool,
    swallow_line: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawCallSite {
    from_id: String,
    owner_fqn: String,
    owner_simple: String,
    file: String,
    line: u32,
    call_name: String,
    arg_count: usize,
    scope_kind: String, // "this" | "var" | "field" | "static" | "chain" | "other"
    scope_var_type: String,
    scope_raw_root: String,
    chained_base_type: String,
    chain_steps: Vec<String>,
    callee_text: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawMockRef {
    test_file: String,
    test_id: Option<String>,
    target_simple_type: String,
    mechanism: String,
    line: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct HttpEndpointMeta {
    symbol_id: String,
    method: String,
    route: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct RawHttpTestCall {
    from_id: String,
    file: String,
    line: u32,
    method: String,
    route_template: String,
    #[serde(default)]
    has_auth_403_assert: bool,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub(crate) struct JavaFileExtract {
    rel_path: String,
    is_test: bool,
    pkg: String,
    imports: Vec<RawImport>,
    types: Vec<RawTypeInfo>,
    methods: Vec<MethodMeta>,
    symbols: Vec<SymbolNode>,
    calls: Vec<RawCallSite>,
    state_edges: Vec<StateEdge>,
    mocks: Vec<RawMockRef>,
    http_endpoints: Vec<HttpEndpointMeta>,
    http_test_calls: Vec<RawHttpTestCall>,
    exec_boundaries: Vec<ExecBoundaryFact>,
    test_assertions: Vec<TestAssertionFact>,
    security_rules: Vec<SecurityRuleFact>,
}
type FileExtract = JavaFileExtract;

fn collect_annotations(node: Node<'_>, src: &[u8]) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut cursor = node.walk();
    for ch in node.children(&mut cursor) {
        if ch.kind() == "modifiers" {
            let mut mc = ch.walk();
            for m in ch.children(&mut mc) {
                if m.kind() == "marker_annotation" || m.kind() == "annotation" {
                    let raw = node_text(m, src).trim().replace('\n', " ");
                    let trimmed = if raw.len() > 110 {
                        format!("{}...", &raw[..raw.floor_char_boundary(107)])
                    } else {
                        raw
                    };
                    let sn = short_ann_name(&trimmed);
                    out.push((sn, trimmed));
                }
            }
        }
    }
    out
}

fn is_public_or_interface_member(node: Node<'_>, src: &[u8], in_interface: bool) -> bool {
    if in_interface {
        return true;
    }
    let mut cursor = node.walk();
    for ch in node.children(&mut cursor) {
        if ch.kind() == "modifiers" {
            let t = node_text(ch, src);
            return t.contains("public");
        }
    }
    false
}

fn is_static_final(node: Node<'_>, src: &[u8]) -> bool {
    let mut cursor = node.walk();
    for ch in node.children(&mut cursor) {
        if ch.kind() == "modifiers" {
            let t = node_text(ch, src);
            return t.contains("static") && t.contains("final");
        }
    }
    false
}

fn count_formal_params(node: Node<'_>) -> usize {
    if let Some(params) = node.child_by_field_name("parameters") {
        let mut c = params.walk();
        return params
            .named_children(&mut c)
            .filter(|n| n.kind() == "formal_parameter" || n.kind() == "spread_parameter")
            .count();
    }
    0
}

fn collect_param_types(node: Node<'_>, src: &[u8], locals: &mut FxHashMap<String, String>) {
    if let Some(params) = node.child_by_field_name("parameters") {
        let mut c = params.walk();
        for p in params.named_children(&mut c) {
            if p.kind() == "formal_parameter" || p.kind() == "spread_parameter" {
                let ptype = p
                    .child_by_field_name("type")
                    .map(|t| clean_type_name(node_text(t, src)))
                    .unwrap_or_default();
                let pname = p
                    .child_by_field_name("name")
                    .map(|n| node_text(n, src).to_string())
                    .or_else(|| {
                        let mut pc = p.walk();
                        p.named_children(&mut pc)
                            .find(|x| x.kind() == "variable_declarator")
                            .and_then(|vd| vd.child_by_field_name("name"))
                            .map(|n| node_text(n, src).to_string())
                    });
                if let (Some(name), false) = (pname, ptype.is_empty()) {
                    locals.insert(name, ptype);
                }
            }
        }
    }
}

fn extract_route_expr_ext(
    expr: Node<'_>,
    src: &[u8],
    consts: &FxHashMap<String, String>,
    helpers: &FxHashMap<String, String>,
) -> Option<String> {
    match expr.kind() {
        "string_literal" => {
            let raw = node_text(expr, src);
            Some(raw.trim_matches('"').to_string())
        }
        "identifier" => {
            let name = node_text(expr, src);
            Some(consts.get(name).cloned().unwrap_or_else(|| "{_}".to_string()))
        }
        "field_access" => {
            let field = expr
                .child_by_field_name("field")
                .map(|n| node_text(n, src))
                .unwrap_or("");
            Some(consts.get(field).cloned().unwrap_or_else(|| "{_}".to_string()))
        }
        "binary_expression" => {
            let l = expr.child_by_field_name("left").and_then(|n| extract_route_expr_ext(n, src, consts, helpers));
            let r = expr.child_by_field_name("right").and_then(|n| extract_route_expr_ext(n, src, consts, helpers));
            match (l, r) {
                (None, None) => None,
                (a, b) => Some(format!("{}{}", a.unwrap_or_else(|| "{_}".into()), b.unwrap_or_else(|| "{_}".into()))),
            }
        }
        "method_invocation" => {
            let mname = expr.child_by_field_name("name").map(|n| node_text(n, src)).unwrap_or("");
            if mname == "format" {
                if let Some(args) = expr.child_by_field_name("arguments") {
                    let mut c = args.walk();
                    if let Some(first) = args.named_children(&mut c).next() {
                        return extract_route_expr_ext(first, src, consts, helpers);
                    }
                }
            } else if mname == "formatted" {
                if let Some(obj) = expr.child_by_field_name("object") {
                    return extract_route_expr_ext(obj, src, consts, helpers);
                }
            } else if let Some(tmpl) = helpers.get(mname) {
                return Some(tmpl.clone());
            }
            Some("{_}".to_string())
        }
        "parenthesized_expression" => {
            let mut c = expr.walk();
            expr.named_children(&mut c)
                .next()
                .and_then(|inner| extract_route_expr_ext(inner, src, consts, helpers))
        }
        _ => Some("{_}".to_string()),
    }
}

fn extract_route_expr(expr: Node<'_>, src: &[u8], consts: &FxHashMap<String, String>) -> Option<String> {
    extract_route_expr_ext(expr, src, consts, &FxHashMap::default())
}

fn unwrap_call_chain(
    mut expr: Node<'_>,
    src: &[u8],
    locals: &FxHashMap<String, String>,
    fields: &FxHashMap<String, String>,
) -> (String, String, Vec<String>) {
    let mut steps = Vec::new();
    let mut guard = 0;
    while expr.kind() == "method_invocation" && guard < 12 {
        guard += 1;
        if let Some(name) = expr.child_by_field_name("name") {
            steps.push(node_text(name, src).to_string());
        }
        if let Some(obj) = expr.child_by_field_name("object") {
            expr = obj;
        } else {
            break;
        }
    }
    steps.reverse();
    let (base_type, raw_root) = match expr.kind() {
        "identifier" => {
            let id = node_text(expr, src);
            if let Some(t) = locals.get(id).or_else(|| fields.get(id)) {
                (t.clone(), id.to_string())
            } else if id.bytes().next().map(|b| b.is_ascii_uppercase()).unwrap_or(false) {
                (id.to_string(), id.to_string())
            } else {
                (String::new(), id.to_string())
            }
        }
        "field_access" => {
            let field = expr.child_by_field_name("field").map(|n| node_text(n, src)).unwrap_or("");
            let t = fields.get(field).cloned().unwrap_or_default();
            (t, field.to_string())
        }
        "object_creation_expression" => {
            let t = expr
                .child_by_field_name("type")
                .map(|n| clean_type_name(node_text(n, src)))
                .unwrap_or_default();
            (t, String::new())
        }
        _ => (String::new(), String::new()),
    };
    (base_type, raw_root, steps)
}

fn resolve_pattern_args(args: &str, string_constants: &FxHashMap<String, String>) -> Vec<String> {
    let mut out = Vec::new();
    for raw_part in args.split(',') {
        let tok = raw_part.trim();
        if tok.is_empty() {
            continue;
        }
        let quoted = extract_quoted_strings(tok);
        if !quoted.is_empty() {
            for pat in quoted {
                if pat.starts_with('/') {
                    out.push(pat);
                }
            }
            continue;
        }
        let key = tok.rsplit('.').next().unwrap_or(tok).trim();
        if let Some(val) = string_constants.get(key) {
            if val.starts_with('/') {
                out.push(val.clone());
            }
        }
    }
    out
}

fn is_auth_interceptor_name(raw: &str) -> bool {
    let l = raw.to_ascii_lowercase();
    if l.contains("logging")
        || l.contains("loginterceptor")
        || l.contains("timing")
        || l.contains("metric")
        || l.contains("locale")
        || l.contains("bodycache")
        || l.contains("cors")
    {
        return false;
    }
    l.contains("auth")
        || l.contains("access")
        || l.contains("permission")
        || l.contains("security")
        || l.contains("apikey")
        || l.contains("api_key")
        || l.contains("token")
        || l.contains("jwt")
        || l.contains("guard")
        || l.contains("role")
}

fn extract_interceptor_security_rules(
    body_text: &str,
    file: &str,
    base_line: u32,
    string_constants: &FxHashMap<String, String>,
    out: &mut Vec<SecurityRuleFact>,
) {
    static ADD_INT_RE: OnceLock<Regex> = OnceLock::new();
    static ADD_PATH_RE: OnceLock<Regex> = OnceLock::new();
    static EXCL_PATH_RE: OnceLock<Regex> = OnceLock::new();
    let add_int_re = ADD_INT_RE.get_or_init(|| {
        Regex::new(r#"\.addInterceptor\s*\(\s*([^)]{1,120})\s*\)"#).unwrap()
    });
    let add_path_re = ADD_PATH_RE.get_or_init(|| {
        Regex::new(r#"(?s)\.addPathPatterns\s*\(([^)]{1,400})\)"#).unwrap()
    });
    let excl_path_re = EXCL_PATH_RE.get_or_init(|| {
        Regex::new(r#"(?s)\.excludePathPatterns\s*\(([^)]{1,400})\)"#).unwrap()
    });

    // Strip single-line comments while preserving newlines so line numbers remain exact
    let stripped: String = body_text
        .lines()
        .map(|l| {
            if let Some(idx) = l.find("//") {
                &l[..idx]
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n");

    let mut cur_line = base_line;
    for stmt in stripped.split(';') {
        let stmt_lines = stmt.bytes().filter(|&b| b == b'\n').count() as u32;
        if let Some(cap) = add_int_re.captures(stmt) {
            let raw_expr = cap[1].trim();
            let clean_name = raw_expr
                .trim_start_matches("new ")
                .split('(')
                .next()
                .unwrap_or(raw_expr)
                .trim();
            if is_auth_interceptor_name(clean_name) {
                let offset = cap.get(0).map(|m| m.start()).unwrap_or(0);
                let line = cur_line + stmt[..offset].bytes().filter(|&b| b == b'\n').count() as u32;

                // Emit explicit exclusions FIRST so `match_security_filter_rule` hits exclusions before broader include patterns
                for ecap in excl_path_re.captures_iter(stmt) {
                    for pat in resolve_pattern_args(&ecap[1], string_constants) {
                        out.push(SecurityRuleFact {
                            file: file.to_string(),
                            line,
                            http_method: None,
                            pattern: pat,
                            rule: format!("permitAll(excluded:{clean_name})"),
                        });
                    }
                }

                let mut added_any = false;
                for pcap in add_path_re.captures_iter(stmt) {
                    for pat in resolve_pattern_args(&pcap[1], string_constants) {
                        added_any = true;
                        out.push(SecurityRuleFact {
                            file: file.to_string(),
                            line,
                            http_method: None,
                            pattern: pat,
                            rule: format!("interceptor:{clean_name}"),
                        });
                    }
                }
                if !added_any {
                    out.push(SecurityRuleFact {
                        file: file.to_string(),
                        line,
                        http_method: None,
                        pattern: "/**".to_string(),
                        rule: format!("global_interceptor:{clean_name}"),
                    });
                }
            }
        }
        cur_line += stmt_lines;
    }
}

fn extract_security_rules(body_text: &str, file: &str, base_line: u32, out: &mut Vec<SecurityRuleFact>) {
    static SEC_RE: OnceLock<Regex> = OnceLock::new();
    // Matches `.requestMatchers(HttpMethod.POST, "/api/...").hasAuthority("X")` or `.requestMatchers("/api/...").permitAll()`
    let re = SEC_RE.get_or_init(|| {
        Regex::new(
            r#"(?s)\.(?:requestMatchers|antMatchers|mvcMatchers)\s*\(([^)]{1,220})\)\s*\.(permitAll|authenticated|denyAll|hasAuthority|hasAnyAuthority|hasRole|hasAnyRole|access)\s*\(([^)]{0,160})\)"#,
        )
        .unwrap()
    });
    for cap in re.captures_iter(body_text) {
        let offset = cap.get(0).map(|m| m.start()).unwrap_or(0);
        let line = base_line + body_text[..offset].bytes().filter(|&b| b == b'\n').count() as u32;
        let args = &cap[1];
        let rule_fn = &cap[2];
        let rule_args = cap[3].trim();
        let http_method = if args.contains("HttpMethod.GET") {
            Some("GET".to_string())
        } else if args.contains("HttpMethod.POST") {
            Some("POST".to_string())
        } else if args.contains("HttpMethod.PUT") {
            Some("PUT".to_string())
        } else if args.contains("HttpMethod.PATCH") {
            Some("PATCH".to_string())
        } else if args.contains("HttpMethod.DELETE") {
            Some("DELETE".to_string())
        } else {
            None
        };
        let rule = if rule_args.is_empty() {
            rule_fn.to_string()
        } else {
            format!("{rule_fn}({rule_args})")
        };
        for pat in extract_quoted_strings(args) {
            if pat.starts_with('/') {
                out.push(SecurityRuleFact {
                    file: file.to_string(),
                    line,
                    http_method: http_method.clone(),
                    pattern: pat,
                    rule: rule.clone(),
                });
            }
        }
    }
}

fn extract_body_facts(
    callable_node: Node<'_>,
    body: Node<'_>,
    callable_id: &str,
    owner_fqn: &str,
    owner_simple: &str,
    ti: &RawTypeInfo,
    src: &[u8],
    ex: &mut FileExtract,
) -> (u32, u32, bool, bool, u32, bool, bool) {
    // Returns (real_asserts, mock_verifies, swallows_ex, calls_append_listener, swallow_line, calls_reg_sync, calls_create_em)
    let mut locals: FxHashMap<String, String> = FxHashMap::default();
    collect_param_types(callable_node, src, &mut locals);
    let mut route_consts = ti.string_constants.clone();
    let body_full_txt = node_text(body, src);
    let test_asserts_auth_403 = ex.is_test
        && (body_full_txt.contains("FORBIDDEN")
            || body_full_txt.contains("UNAUTHORIZED")
            || body_full_txt.contains("isForbidden")
            || body_full_txt.contains("isUnauthorized")
            || body_full_txt.contains(", 403)")
            || body_full_txt.contains(", 401)"));

    let mut real_asserts = 0u32;
    let mut mock_verifies = 0u32;
    let mut swallows_ex = false;
    let mut swallow_line = 0u32;
    let mut calls_append_listener = false;
    let mut calls_reg_sync = false;
    let mut calls_create_em = false;

    // Iterative DFS over body AST (fast, no stack overflow on deeply chained builders!)
    let mut stack = vec![body];
    while let Some(node) = stack.pop() {
        let kind = node.kind();
        match kind {
            "local_variable_declaration" => {
                let vtype = node
                    .child_by_field_name("type")
                    .map(|t| clean_type_name(node_text(t, src)))
                    .unwrap_or_default();
                let mut c = node.walk();
                for ch in node.named_children(&mut c) {
                    if ch.kind() == "variable_declarator" {
                        if let Some(vname) = ch.child_by_field_name("name") {
                            let vn = node_text(vname, src).to_string();
                            if ex.is_test && (vtype == "String" || vtype == "var") {
                                if let Some(val) = ch.child_by_field_name("value") {
                                    if let Some(rt) = extract_route_expr_ext(val, src, &route_consts, &ti.route_helpers) {
                                        if rt.starts_with('/') || rt.starts_with("{_}/") {
                                            route_consts.insert(vn.clone(), rt);
                                        }
                                    }
                                }
                            }
                            if !vtype.is_empty() && vtype != "var" {
                                locals.insert(vn, vtype.clone());
                            } else if let Some(val) = ch.child_by_field_name("value") {
                                if val.kind() == "object_creation_expression" {
                                    if let Some(ot) = val.child_by_field_name("type") {
                                        locals.insert(vn, clean_type_name(node_text(ot, src)));
                                    }
                                } else if val.kind() == "method_invocation" {
                                    if let Some(obj) = val.child_by_field_name("object") {
                                        let ot = node_text(obj, src).trim();
                                        if ot.bytes().next().map(|b| b.is_ascii_uppercase()).unwrap_or(false) && !ot.contains('(') {
                                            locals.insert(vn, clean_type_name(ot));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            "enhanced_for_statement" => {
                if let (Some(t), Some(n)) = (node.child_by_field_name("type"), node.child_by_field_name("name")) {
                    let vt = clean_type_name(node_text(t, src));
                    if !vt.is_empty() && vt != "var" {
                        locals.insert(node_text(n, src).to_string(), vt);
                    }
                }
            }
            "instanceof_expression" => {
                if let (Some(rt), Some(rn)) = (node.child_by_field_name("right"), node.child_by_field_name("name")) {
                    let vt = clean_type_name(node_text(rt, src));
                    if !vt.is_empty() {
                        locals.insert(node_text(rn, src).to_string(), vt);
                    }
                }
            }
            "catch_formal_parameter" => {
                if let Some(rn) = node.child_by_field_name("name") {
                    let full = node_text(node, src);
                    let ptype = full
                        .split_whitespace()
                        .rev()
                        .nth(1)
                        .map(clean_type_name)
                        .unwrap_or_default();
                    if !ptype.is_empty() {
                        locals.insert(node_text(rn, src).to_string(), ptype);
                    }
                }
            }
            "catch_clause" => {
                if !ex.is_test {
                    let mut c = node.walk();
                    let mut caught_str = String::new();
                    let mut has_throw = false;
                    for ch in node.named_children(&mut c) {
                        if ch.kind() == "catch_formal_parameter" {
                            caught_str = node_text(ch, src).to_string();
                        } else if ch.kind() == "block" {
                            let bt = node_text(ch, src);
                            if bt.contains("throw ") || bt.contains("throw\n") {
                                has_throw = true;
                            }
                        }
                    }
                    // Extract type part before parameter name
                    let type_part = caught_str
                        .split_whitespace()
                        .rev()
                        .skip(1)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .rev()
                        .collect::<Vec<_>>()
                        .join(" ");
                    if !has_throw && is_broad_caught_type(&type_part) && !swallows_ex {
                        swallows_ex = true;
                        swallow_line = node.start_position().row as u32 + 1;
                    }
                }
            }
            "assignment_expression" => {
                if let Some(left) = node.child_by_field_name("left") {
                    let line = node.start_position().row as u32 + 1;
                    let field_name = match left.kind() {
                        "field_access" => {
                            let obj = left.child_by_field_name("object").map(|n| node_text(n, src)).unwrap_or("");
                            if obj == "this" {
                                left.child_by_field_name("field").map(|n| node_text(n, src))
                            } else {
                                None
                            }
                        }
                        "identifier" => {
                            let id = node_text(left, src);
                            if !locals.contains_key(id) { Some(id) } else { None }
                        }
                        _ => None,
                    };
                    if let Some(fname) = field_name {
                        if let Some(st_id) = ti.field_state_ids.get(fname) {
                            ex.state_edges.push(StateEdge {
                                callable_id: callable_id.to_string(),
                                state_id: st_id.clone(),
                                access: "write".to_string(),
                                file: ex.rel_path.clone(),
                                line,
                                confidence: "exact".to_string(),
                            });
                        }
                    }
                }
            }
            "field_access" => {
                if let Some(obj) = node.child_by_field_name("object") {
                    if node_text(obj, src) == "this" {
                        if let Some(fld) = node.child_by_field_name("field") {
                            let fname = node_text(fld, src);
                            if let Some(st_id) = ti.field_state_ids.get(fname) {
                                let is_lhs = node
                                    .parent()
                                    .map(|p| p.kind() == "assignment_expression" && p.child_by_field_name("left") == Some(node))
                                    .unwrap_or(false);
                                if !is_lhs {
                                    ex.state_edges.push(StateEdge {
                                        callable_id: callable_id.to_string(),
                                        state_id: st_id.clone(),
                                        access: "read".to_string(),
                                        file: ex.rel_path.clone(),
                                        line: node.start_position().row as u32 + 1,
                                        confidence: "exact".to_string(),
                                    });
                                }
                            }
                        }
                    }
                }
            }
            "method_invocation" => {
                let mname = node.child_by_field_name("name").map(|n| node_text(n, src)).unwrap_or("");
                let line = node.start_position().row as u32 + 1;
                let arg_count = node
                    .child_by_field_name("arguments")
                    .map(|a| {
                        let mut c = a.walk();
                        a.named_children(&mut c).count()
                    })
                    .unwrap_or(0);

                if ex.is_test {
                    if is_real_assert_call(mname) {
                        real_asserts += 1;
                    } else if is_mock_verify_call(mname) {
                        mock_verifies += 1;
                    }
                    // Mockito.mock(Foo.class) / spy(Foo.class)
                    if (mname == "mock" || mname == "spy") && arg_count >= 1 {
                        if let Some(args) = node.child_by_field_name("arguments") {
                            let mut c = args.walk();
                            if let Some(first) = args.named_children(&mut c).next() {
                                let at = node_text(first, src).trim();
                                if let Some(cls) = at.strip_suffix(".class") {
                                    ex.mocks.push(RawMockRef {
                                        test_file: ex.rel_path.clone(),
                                        test_id: Some(callable_id.to_string()),
                                        target_simple_type: clean_type_name(cls),
                                        mechanism: format!("Mockito.{mname}"),
                                        line,
                                    });
                                }
                            }
                        }
                    }
                    // MockMvc / WebTestClient HTTP test route calls (`post("/api/...")`, `multipart(target.path)`, `post(reinsurance(id) + "/transfer")`)
                    if let Some(http_m) = test_http_client_method(mname) {
                        if arg_count >= 1 {
                            if let Some(args) = node.child_by_field_name("arguments") {
                                let mut c = args.walk();
                                if let Some(first) = args.named_children(&mut c).next() {
                                    if let Some(route) = extract_route_expr_ext(first, src, &route_consts, &ti.route_helpers) {
                                        if route.starts_with('/') || route.starts_with("{_}/") {
                                            ex.http_test_calls.push(RawHttpTestCall {
                                                from_id: callable_id.to_string(),
                                                file: ex.rel_path.clone(),
                                                line,
                                                method: http_m.to_string(),
                                                route_template: route,
                                                has_auth_403_assert: test_asserts_auth_403,
                                            });
                                        } else if route == "{_}" && !ti.enum_route_values.is_empty() {
                                            for er in &ti.enum_route_values {
                                                ex.http_test_calls.push(RawHttpTestCall {
                                                    from_id: callable_id.to_string(),
                                                    file: ex.rel_path.clone(),
                                                    line,
                                                    method: http_m.to_string(),
                                                    route_template: er.clone(),
                                                    has_auth_403_assert: test_asserts_auth_403,
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else {
                    if mname == "appendListener" || mname == "prependListener" {
                        calls_append_listener = true;
                    }
                    if mname == "registerSynchronization" {
                        calls_reg_sync = true;
                    }
                    if mname == "createEntityManager" {
                        calls_create_em = true;
                    }
                }

                // Build RawCallSite for semantic linking in Pass 2
                let mut rcs = RawCallSite {
                    from_id: callable_id.to_string(),
                    owner_fqn: owner_fqn.to_string(),
                    owner_simple: owner_simple.to_string(),
                    file: ex.rel_path.clone(),
                    line,
                    call_name: mname.to_string(),
                    arg_count,
                    scope_kind: "this".to_string(),
                    scope_var_type: String::new(),
                    scope_raw_root: String::new(),
                    chained_base_type: String::new(),
                    chain_steps: Vec::new(),
                    callee_text: mname.to_string(),
                };

                if let Some(obj) = node.child_by_field_name("object") {
                    let obj_txt = node_text(obj, src);
                    let short_obj = if obj_txt.len() > 60 { &obj_txt[..obj_txt.floor_char_boundary(60)] } else { obj_txt };
                    rcs.callee_text = format!("{short_obj}.{mname}");
                    match obj.kind() {
                        "this" | "super" => {
                            rcs.scope_kind = "this".to_string();
                        }
                        "identifier" => {
                            let id = obj_txt;
                            rcs.scope_raw_root = id.to_string();
                            if let Some(t) = locals.get(id) {
                                rcs.scope_kind = "var".to_string();
                                rcs.scope_var_type = t.clone();
                            } else if let Some(t) = ti.field_types.get(id) {
                                rcs.scope_kind = "field".to_string();
                                rcs.scope_var_type = t.clone();
                            } else if id.bytes().next().map(|b| b.is_ascii_uppercase()).unwrap_or(false) {
                                rcs.scope_kind = "static".to_string();
                                rcs.scope_var_type = id.to_string();
                            } else {
                                rcs.scope_kind = "var".to_string();
                            }
                        }
                        "field_access" => {
                            let base = obj.child_by_field_name("object").map(|n| node_text(n, src)).unwrap_or("");
                            let fld = obj.child_by_field_name("field").map(|n| node_text(n, src)).unwrap_or("");
                            rcs.scope_raw_root = fld.to_string();
                            if base == "this" {
                                rcs.scope_kind = "field".to_string();
                                if let Some(t) = ti.field_types.get(fld) {
                                    rcs.scope_var_type = t.clone();
                                }
                            } else if base.bytes().next().map(|b| b.is_ascii_uppercase()).unwrap_or(false) && !base.contains('(') {
                                rcs.scope_kind = "static".to_string();
                                rcs.scope_var_type = clean_type_name(base);
                            } else {
                                rcs.scope_kind = "other".to_string();
                            }
                        }
                        "method_invocation" => {
                            rcs.scope_kind = "chain".to_string();
                            let (bt, rr, steps) = unwrap_call_chain(obj, src, &locals, &ti.field_types);
                            rcs.chained_base_type = bt;
                            rcs.scope_raw_root = rr;
                            rcs.chain_steps = steps;
                        }
                        "object_creation_expression" => {
                            rcs.scope_kind = "var".to_string();
                            if let Some(ot) = obj.child_by_field_name("type") {
                                rcs.scope_var_type = clean_type_name(node_text(ot, src));
                            }
                        }
                        _ => {
                            rcs.scope_kind = "other".to_string();
                        }
                    }
                }
                ex.calls.push(rcs);
            }
            "object_creation_expression" => {
                if let Some(ot) = node.child_by_field_name("type") {
                    let cls = clean_type_name(node_text(ot, src));
                    if !cls.is_empty() && !is_external_type(&cls) {
                        let arg_count = node
                            .child_by_field_name("arguments")
                            .map(|a| {
                                let mut c = a.walk();
                                a.named_children(&mut c).count()
                            })
                            .unwrap_or(0);
                        ex.calls.push(RawCallSite {
                            from_id: callable_id.to_string(),
                            owner_fqn: owner_fqn.to_string(),
                            owner_simple: owner_simple.to_string(),
                            file: ex.rel_path.clone(),
                            line: node.start_position().row as u32 + 1,
                            call_name: "<init>".to_string(),
                            arg_count,
                            scope_kind: "static".to_string(),
                            scope_var_type: cls.clone(),
                            scope_raw_root: cls.clone(),
                            chained_base_type: String::new(),
                            chain_steps: Vec::new(),
                            callee_text: format!("new {cls}"),
                        });
                    }
                }
            }
            _ => {}
        }

        // Push children in reverse so left-to-right order is preserved
        let mut c = node.walk();
        let children: Vec<Node<'_>> = node.named_children(&mut c).collect();
        for ch in children.into_iter().rev() {
            stack.push(ch);
        }
    }

    (
        real_asserts,
        mock_verifies,
        swallows_ex,
        calls_append_listener,
        swallow_line,
        calls_reg_sync,
        calls_create_em,
    )
}

fn extract_type_decl(td: Node<'_>, src: &[u8], pkg: &str, ex: &mut FileExtract) {
    let kind = td.kind();
    let is_interface = kind == "interface_declaration";
    let is_record = kind == "record_declaration";
    let Some(name_node) = td.child_by_field_name("name") else {
        return;
    };
    let simple_name = node_text(name_node, src).to_string();
    let fqn = if pkg.is_empty() {
        simple_name.clone()
    } else {
        format!("{pkg}.{simple_name}")
    };
    let start_line = td.start_position().row as u32 + 1;
    let end_line = td.end_position().row as u32 + 1;

    let mut ti = RawTypeInfo {
        simple_name: simple_name.clone(),
        fqn: fqn.clone(),
        file: ex.rel_path.clone(),
        is_record,
        ..Default::default()
    };

    let anns = collect_annotations(td, src);
    let mut cls_annotations = Vec::new();
    let mut cls_guards = Vec::new();
    let mut route_prefixes = Vec::new();
    let mut is_outbound_http_client = is_interface;

    for (sn, raw) in &anns {
        cls_annotations.push(raw.clone());
        if sn == "FeignClient" || sn == "HttpExchange" {
            is_outbound_http_client = true;
        }
        if is_guard_annotation(sn) {
            cls_guards.push(raw.clone());
        }
        if matches!(sn.as_str(), "Data" | "Getter" | "Value") {
            ti.lombok_getter = true;
        }
        if matches!(sn.as_str(), "Data" | "Setter") {
            ti.lombok_setter = true;
        }
        if matches!(sn.as_str(), "Builder" | "SuperBuilder") {
            ti.lombok_builder = true;
        }
        if sn == "RequestMapping" {
            let routes = extract_quoted_strings(raw);
            if routes.is_empty() {
                route_prefixes.push(String::new());
            } else {
                route_prefixes.extend(routes);
            }
        }
    }
    if route_prefixes.is_empty() {
        route_prefixes.push(String::new());
    }

    // Superclass & interfaces
    let mut tc = td.walk();
    for ch in td.named_children(&mut tc) {
        match ch.kind() {
            "superclass" => {
                let mut sc = ch.walk();
                for t in ch.named_children(&mut sc) {
                    let p = clean_type_name(node_text(t, src));
                    if !p.is_empty() {
                        ti.parents.push(p);
                    }
                }
            }
            "super_interfaces" | "extends_interfaces" => {
                let mut ic = ch.walk();
                for tl in ch.named_children(&mut ic) {
                    if tl.kind() == "type_list" {
                        let mut tlc = tl.walk();
                        for t in tl.named_children(&mut tlc) {
                            let p = clean_type_name(node_text(t, src));
                            if !p.is_empty() {
                                ti.parents.push(p);
                            }
                        }
                    } else {
                        let p = clean_type_name(node_text(tl, src));
                        if !p.is_empty() {
                            ti.parents.push(p);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let cls_id = format!("{}::{}@{}", ex.rel_path, simple_name, start_line);
    ex.symbols.push(SymbolNode {
        id: cls_id,
        name: simple_name.clone(),
        qualified_name: simple_name.clone(),
        kind: "type".to_string(),
        language: LanguageId::Java,
        file: ex.rel_path.clone(),
        start_line,
        end_line,
        exported: is_public_or_interface_member(td, src, false),
        container: None,
        signature: None,
        annotations: cls_annotations,
        guards: cls_guards.clone(),
        entrypoint: None,
    });

    // Java 21 Record components -> fields + state symbols
    if is_record {
        if let Some(params) = td.child_by_field_name("parameters") {
            let mut pc = params.walk();
            for p in params.named_children(&mut pc) {
                if p.kind() == "formal_parameter" {
                    if let (Some(tn), Some(nn)) = (p.child_by_field_name("type"), p.child_by_field_name("name")) {
                        let comp_type = clean_type_name(node_text(tn, src));
                        let comp_name = node_text(nn, src).to_string();
                        let comp_line = p.start_position().row as u32 + 1;
                        let st_id = format!("{}::{}.{}@{}", ex.rel_path, simple_name, comp_name, comp_line);
                        ti.field_types.insert(comp_name.clone(), comp_type);
                        ti.field_state_ids.insert(comp_name.clone(), st_id.clone());
                        ex.symbols.push(SymbolNode {
                            id: st_id,
                            name: comp_name.clone(),
                            qualified_name: format!("{simple_name}.{comp_name}"),
                            kind: "state".to_string(),
                            language: LanguageId::Java,
                            file: ex.rel_path.clone(),
                            start_line: comp_line,
                            end_line: p.end_position().row as u32 + 1,
                            exported: true,
                            container: Some(simple_name.clone()),
                            signature: None,
                            annotations: Vec::new(),
                            guards: Vec::new(),
                            entrypoint: None,
                        });
                    }
                }
            }
        }
    }

    let Some(body) = td.child_by_field_name("body") else {
        ex.types.push(ti);
        return;
    };

    // Flatten class_body / interface_body / enum_body (including enum_body_declarations!)
    let mut bc = body.walk();
    let mut members: Vec<Node<'_>> = Vec::new();
    for ch in body.named_children(&mut bc) {
        if ch.kind() == "enum_body_declarations" {
            let mut ec = ch.walk();
            for em in ch.named_children(&mut ec) {
                members.push(em);
            }
        } else if ch.kind() == "enum_constant" {
            if ex.is_test {
                for qs in extract_quoted_strings(node_text(ch, src)) {
                    if qs.starts_with('/') && !ti.enum_route_values.contains(&qs) {
                        ti.enum_route_values.push(qs);
                    }
                }
            }
        } else {
            members.push(ch);
        }
    }

    if ex.is_test {
        for m in &members {
            if m.kind() == "enum_declaration" {
                for qs in extract_quoted_strings(node_text(*m, src)) {
                    if qs.starts_with('/') && qs.len() > 2 && !qs.contains(' ') && !ti.enum_route_values.contains(&qs) {
                        ti.enum_route_values.push(qs);
                    }
                }
            }
        }
    }

    // First scan fields in class body so methods can resolve field types & string constants!
    for m in &members {
        if m.kind() == "field_declaration" {
            let ftype = m
                .child_by_field_name("type")
                .map(|t| clean_type_name(node_text(t, src)))
                .unwrap_or_default();
            let fanns = collect_annotations(*m, src);
            let mock_ann = fanns
                .iter()
                .find(|(sn, _)| matches!(sn.as_str(), "Mock" | "MockBean" | "Spy" | "SpyBean" | "MockitoBean" | "MockitoSpyBean"))
                .map(|(sn, _)| format!("@{sn}"));
            let is_const = is_static_final(*m, src);
            let f_line = m.start_position().row as u32 + 1;

            let mut fc = m.walk();
            for ch in m.named_children(&mut fc) {
                if ch.kind() == "variable_declarator" {
                    if let Some(nn) = ch.child_by_field_name("name") {
                        let fname = node_text(nn, src).to_string();
                        if !ftype.is_empty() {
                            ti.field_types.insert(fname.clone(), ftype.clone());
                        }
                        if is_const && ftype == "String" {
                            if let Some(val) = ch.child_by_field_name("value") {
                                if let Some(resolved) = extract_route_expr(val, src, &ti.string_constants) {
                                    if !resolved.is_empty() && resolved != "{_}" {
                                        ti.string_constants.insert(fname.clone(), resolved);
                                    }
                                }
                            }
                        }
                        if let Some(ref mech) = mock_ann {
                            if ex.is_test && !ftype.is_empty() {
                                ex.mocks.push(RawMockRef {
                                    test_file: ex.rel_path.clone(),
                                    test_id: None,
                                    target_simple_type: ftype.clone(),
                                    mechanism: mech.clone(),
                                    line: f_line,
                                });
                            }
                        }
                        let st_id = format!("{}::{}.{}@{}", ex.rel_path, simple_name, fname, f_line);
                        ti.field_state_ids.insert(fname.clone(), st_id.clone());
                        ex.symbols.push(SymbolNode {
                            id: st_id,
                            name: fname.clone(),
                            qualified_name: format!("{simple_name}.{fname}"),
                            kind: "state".to_string(),
                            language: LanguageId::Java,
                            file: ex.rel_path.clone(),
                            start_line: f_line,
                            end_line: m.end_position().row as u32 + 1,
                            exported: is_public_or_interface_member(*m, src, is_interface),
                            container: Some(simple_name.clone()),
                            signature: None,
                            annotations: Vec::new(),
                            guards: Vec::new(),
                            entrypoint: None,
                        });
                    }
                }
            }
        }
    }

    // Pre-scan String-returning route helper methods in test classes (e.g. `reinsurance(id)`)
    if ex.is_test {
        for m in &members {
            if m.kind() == "method_declaration" {
                let rtype = m
                    .child_by_field_name("type")
                    .map(|t| clean_type_name(node_text(t, src)))
                    .unwrap_or_default();
                if rtype == "String" {
                    if let (Some(mn), Some(mb)) = (m.child_by_field_name("name"), m.child_by_field_name("body")) {
                        let mname = node_text(mn, src).to_string();
                        let mut st = vec![mb];
                        while let Some(n) = st.pop() {
                            if n.kind() == "return_statement" {
                                let mut rc = n.walk();
                                if let Some(expr) = n.named_children(&mut rc).next() {
                                    if let Some(rt) = extract_route_expr_ext(expr, src, &ti.string_constants, &ti.route_helpers) {
                                        if rt.starts_with('/') || rt.starts_with("{_}/") {
                                            ti.route_helpers.insert(mname.clone(), rt);
                                            break;
                                        }
                                    }
                                }
                            }
                            let mut cc = n.walk();
                            for ch in n.named_children(&mut cc) {
                                st.push(ch);
                            }
                        }
                    }
                }
            }
        }
    }

    let is_orm_listener_class = ti.parents.iter().any(|p| is_orm_listener_interface(p));
    let cls_is_transactional = cls_guards.iter().any(|g| g.contains("Transactional"));

    // Now extract constructors, methods, and nested types
    for m in members {
        match m.kind() {
            "constructor_declaration" => {
                let c_start = m.start_position().row as u32 + 1;
                let c_end = m.end_position().row as u32 + 1;
                let c_id = format!("{}::{}.<init>@{}", ex.rel_path, simple_name, c_start);
                let qname = format!("{simple_name}.constructor");
                let sig = node_text(m, src).lines().next().unwrap_or("").trim().to_string();
                ex.symbols.push(SymbolNode {
                    id: c_id.clone(),
                    name: simple_name.clone(),
                    qualified_name: qname.clone(),
                    kind: "callable".to_string(),
                    language: LanguageId::Java,
                    file: ex.rel_path.clone(),
                    start_line: c_start,
                    end_line: c_end,
                    exported: is_public_or_interface_member(m, src, false),
                    container: Some(simple_name.clone()),
                    signature: Some(sig),
                    annotations: Vec::new(),
                    guards: Vec::new(),
                    entrypoint: None,
                });
                ex.methods.push(MethodMeta {
                    id: c_id.clone(),
                    owner_fqn: fqn.clone(),
                    owner_simple: simple_name.clone(),
                    name: "<init>".to_string(),
                    qname,
                    param_count: count_formal_params(m),
                    return_type: simple_name.clone(),
                    file: ex.rel_path.clone(),
                    line: c_start,
                    is_transactional: false,
                    has_method_transactional: false,
                    has_distinct_tx_propagation: false,
                    is_async: false,
                    swallows_exception: false,
                    swallow_line: 0,
                });
                if let Some(cbody) = m.child_by_field_name("body") {
                    extract_body_facts(m, cbody, &c_id, &fqn, &simple_name, &ti, src, ex);
                }
            }
            "method_declaration" => {
                let Some(mn) = m.child_by_field_name("name") else { continue };
                let m_name = node_text(mn, src).to_string();
                let m_start = m.start_position().row as u32 + 1;
                let m_end = m.end_position().row as u32 + 1;
                let ret_type = m
                    .child_by_field_name("type")
                    .map(|t| clean_type_name(node_text(t, src)))
                    .unwrap_or_else(|| "void".to_string());

                let manns = collect_annotations(m, src);
                let mut m_annotations = Vec::new();
                let mut m_guards = cls_guards.clone();
                let mut is_test_method = false;
                let mut is_transactional = cls_is_transactional;
                let mut has_method_tx = false;
                let mut has_distinct_tx_prop = false;
                let mut is_async = false;
                let mut is_event_listener_method = false;
                let mut entrypoint: Option<EntrypointMeta> = None;
                let mut method_eps = Vec::new();

                for (sn, raw) in &manns {
                    m_annotations.push(raw.clone());
                    if is_test_annotation(sn) {
                        is_test_method = true;
                    }
                    if is_guard_annotation(sn) && !m_guards.contains(raw) {
                        m_guards.push(raw.clone());
                    }
                    if sn == "Transactional" {
                        is_transactional = true;
                        has_method_tx = true;
                        if raw.contains("REQUIRES_NEW")
                            || raw.contains("NESTED")
                            || raw.contains("NOT_SUPPORTED")
                            || raw.contains("NEVER")
                        {
                            has_distinct_tx_prop = true;
                        }
                    }
                    if sn == "Async" {
                        is_async = true;
                    }
                    if sn == "EventListener" || sn == "TransactionalEventListener" {
                        is_event_listener_method = true;
                    }
                    if !ex.is_test && !is_outbound_http_client {
                        if let Some(http_m) = spring_http_method(sn) {
                            let mut sub_routes = extract_quoted_strings(raw);
                            if sub_routes.is_empty() {
                                sub_routes.push(String::new());
                            }
                            for pref in &route_prefixes {
                                for sub in &sub_routes {
                                    let full = join_route(pref, sub);
                                    method_eps.push((http_m.to_string(), full.clone()));
                                    if entrypoint.is_none() {
                                        entrypoint = Some(EntrypointMeta {
                                            kind: "http".to_string(),
                                            method: Some(http_m.to_string()),
                                            route: Some(full),
                                        });
                                    }
                                }
                            }
                        } else if sn == "KafkaListener" || sn == "RabbitListener" {
                            let topic = extract_quoted_strings(raw).into_iter().next();
                            entrypoint = Some(EntrypointMeta {
                                kind: "queue".to_string(),
                                method: None,
                                route: topic,
                            });
                        } else if sn == "Scheduled" {
                            entrypoint = Some(EntrypointMeta {
                                kind: "scheduled".to_string(),
                                method: None,
                                route: None,
                            });
                        }
                    }
                }

                let qname = format!("{simple_name}.{m_name}");
                let m_id = if is_test_method {
                    format!("{}::test:{}@{}", ex.rel_path, qname, m_start)
                } else {
                    format!("{}::{}@{}", ex.rel_path, qname, m_start)
                };
                for (hm, hr) in method_eps {
                    ex.http_endpoints.push(HttpEndpointMeta {
                        symbol_id: m_id.clone(),
                        method: hm,
                        route: hr,
                    });
                }

                let sig = node_text(m, src)
                    .lines()
                    .find(|l| !l.trim().starts_with('@'))
                    .unwrap_or("")
                    .trim()
                    .trim_end_matches('{')
                    .trim()
                    .to_string();

                ex.symbols.push(SymbolNode {
                    id: m_id.clone(),
                    name: m_name.clone(),
                    qualified_name: qname.clone(),
                    kind: if is_test_method { "test" } else { "callable" }.to_string(),
                    language: LanguageId::Java,
                    file: ex.rel_path.clone(),
                    start_line: m_start,
                    end_line: m_end,
                    exported: is_public_or_interface_member(m, src, is_interface),
                    container: Some(simple_name.clone()),
                    signature: Some(sig),
                    annotations: m_annotations,
                    guards: m_guards,
                    entrypoint,
                });

                let mut mm_opt = if !is_test_method {
                    Some(MethodMeta {
                        id: m_id.clone(),
                        owner_fqn: fqn.clone(),
                        owner_simple: simple_name.clone(),
                        name: m_name.clone(),
                        qname: qname.clone(),
                        param_count: count_formal_params(m),
                        return_type: ret_type.clone(),
                        file: ex.rel_path.clone(),
                        line: m_start,
                        is_transactional,
                        has_method_transactional: has_method_tx,
                        has_distinct_tx_propagation: has_distinct_tx_prop,
                        is_async,
                        swallows_exception: false,
                        swallow_line: 0,
                    })
                } else {
                    None
                };

                if let Some(mbody) = m.child_by_field_name("body") {
                    let (real_a, mock_v, swallows, append_l, sw_line, reg_sync, create_em) =
                        extract_body_facts(m, mbody, &m_id, &fqn, &simple_name, &ti, src, ex);

                    // Extract Spring SecurityFilterChain URL-level matchers & WebMvcConfigurer auth interceptors!
                    if !ex.is_test {
                        let mbody_txt = node_text(mbody, src);
                        if ret_type == "SecurityFilterChain"
                            || node_text(m, src).contains("HttpSecurity")
                            || mbody_txt.contains("requestMatchers")
                        {
                            extract_security_rules(
                                mbody_txt,
                                &ex.rel_path,
                                mbody.start_position().row as u32 + 1,
                                &mut ex.security_rules,
                            );
                        }
                        if m_name == "addInterceptors" || mbody_txt.contains("addInterceptor") {
                            extract_interceptor_security_rules(
                                mbody_txt,
                                &ex.rel_path,
                                mbody.start_position().row as u32 + 1,
                                &ti.string_constants,
                                &mut ex.security_rules,
                            );
                        }
                    }

                    if is_test_method {
                        let cls = if real_a > 0 {
                            "real_value_assert"
                        } else if mock_v > 0 {
                            "mock_verify_only"
                        } else {
                            "no_assertion_found"
                        };
                        ex.test_assertions.push(TestAssertionFact {
                            test_id: m_id.clone(),
                            test_name: qname.clone(),
                            file: ex.rel_path.clone(),
                            line: m_start,
                            real_assert_count: real_a,
                            mock_verify_count: mock_v,
                            classification: cls.to_string(),
                        });
                    } else if let Some(ref mut mm) = mm_opt {
                        if swallows {
                            mm.swallows_exception = true;
                            mm.swallow_line = sw_line;
                            if is_async || is_orm_listener_class || is_event_listener_method {
                                ex.exec_boundaries.push(ExecBoundaryFact {
                                    kind: "unbounded_catch_swallow".to_string(),
                                    callable_id: m_id.clone(),
                                    callable_name: qname.clone(),
                                    file: ex.rel_path.clone(),
                                    line: sw_line,
                                    detail: "Catches broad Exception without rethrow inside async/listener boundary (errors silently dropped)".to_string(),
                                    confidence: "exact".to_string(),
                                });
                            } else if is_transactional {
                                ex.exec_boundaries.push(ExecBoundaryFact {
                                    kind: "tx_swallowed_exception".to_string(),
                                    callable_id: m_id.clone(),
                                    callable_name: qname.clone(),
                                    file: ex.rel_path.clone(),
                                    line: sw_line,
                                    detail: "Catches broad Exception without rethrow inside @Transactional method (silent failure / rollback-only risk)".to_string(),
                                    confidence: "exact".to_string(),
                                });
                            }
                        }

                        if append_l {
                            ex.exec_boundaries.push(ExecBoundaryFact {
                                kind: "global_orm_or_event_listener".to_string(),
                                callable_id: m_id.clone(),
                                callable_name: qname.clone(),
                                file: ex.rel_path.clone(),
                                line: m_start,
                                detail: "Registers global Hibernate EventListenerRegistry listener at runtime (verify idempotent registration & multi-EMF safety)".to_string(),
                                confidence: "exact".to_string(),
                            });
                        } else if (is_orm_listener_class && m_name.starts_with("onPost")) || is_event_listener_method {
                            ex.exec_boundaries.push(ExecBoundaryFact {
                                kind: "global_orm_or_event_listener".to_string(),
                                callable_id: m_id.clone(),
                                callable_name: qname.clone(),
                                file: ex.rel_path.clone(),
                                line: m_start,
                                detail: if is_orm_listener_class {
                                    format!("Global Hibernate ORM event listener ({}) invoked on entity persistence events", ti.parents.join(","))
                                } else {
                                    "Spring event listener (@EventListener/@TransactionalEventListener) invoked asynchronously/out-of-band".to_string()
                                },
                                confidence: "exact".to_string(),
                            });
                        }

                        let params_text = m
                            .child_by_field_name("parameters")
                            .map(|p| node_text(p, src))
                            .unwrap_or("");
                        let has_deferred_param = params_text.contains("Supplier<")
                            || params_text.contains("Runnable")
                            || params_text.contains("Callable<");
                        let mbody_text = node_text(mbody, src);
                        let calls_after_commit = reg_sync || mbody_text.contains("scheduleAfterCommit");

                        if (is_async && has_deferred_param) || calls_after_commit {
                            ex.exec_boundaries.push(ExecBoundaryFact {
                                kind: "async_boundary_capture".to_string(),
                                callable_id: m_id.clone(),
                                callable_name: qname.clone(),
                                file: ex.rel_path.clone(),
                                line: m_start,
                                detail: "Captures deferred Supplier/Runnable across @Async or afterCommit boundary (verify stale data & missing SecurityContext)".to_string(),
                                confidence: "exact".to_string(),
                            });
                        } else if create_em {
                            ex.exec_boundaries.push(ExecBoundaryFact {
                                kind: "async_boundary_capture".to_string(),
                                callable_id: m_id.clone(),
                                callable_name: qname.clone(),
                                file: ex.rel_path.clone(),
                                line: m_start,
                                detail: "Opens fresh EntityManager outside original transaction/session (verify stale reads, connection pool & closing)".to_string(),
                                confidence: "exact".to_string(),
                            });
                        }
                    }
                }

                if let Some(mm) = mm_opt {
                    ex.methods.push(mm);
                }
            }
            "class_declaration" | "interface_declaration" | "enum_declaration" | "record_declaration" => {
                extract_type_decl(m, src, pkg, ex);
            }
            _ => {}
        }
    }

    ex.types.push(ti);
}

pub fn parse_java_bytes_symbols(rel_path: &str, bytes: &[u8], is_test: bool) -> Vec<SymbolNode> {
    parse_java_bytes_extract(rel_path, bytes, is_test).symbols
}

pub(crate) fn parse_java_bytes_extract(rel_path: &str, bytes: &[u8], is_test: bool) -> FileExtract {
    let mut ex = FileExtract {
        rel_path: rel_path.to_string(),
        is_test,
        ..Default::default()
    };
    let mut parser = Parser::new();
    if parser.set_language(&tree_sitter_java::LANGUAGE.into()).is_err() {
        return ex;
    }
    let Some(tree) = parser.parse(bytes, None) else {
        return ex;
    };
    let root = tree.root_node();
    let mut cursor = root.walk();
    for ch in root.named_children(&mut cursor) {
        match ch.kind() {
            "package_declaration" => {
                let raw = node_text(ch, bytes)
                    .trim()
                    .trim_start_matches("package")
                    .trim_end_matches(';')
                    .trim();
                ex.pkg = raw.to_string();
            }
            "import_declaration" => {
                let raw = node_text(ch, bytes).trim();
                let is_static = raw.contains(" static ");
                let wildcard = raw.contains(".*");
                let spec = raw
                    .trim_start_matches("import")
                    .trim()
                    .trim_start_matches("static")
                    .trim()
                    .trim_end_matches(';')
                    .trim_end_matches(".*")
                    .trim()
                    .to_string();
                ex.imports.push(RawImport {
                    specifier: spec,
                    wildcard,
                    is_static,
                    line: ch.start_position().row as u32 + 1,
                });
            }
            "class_declaration" | "interface_declaration" | "enum_declaration" | "record_declaration" => {
                let pkg = ex.pkg.clone();
                extract_type_decl(ch, bytes, &pkg, &mut ex);
            }
            _ => {}
        }
    }
    ex
}

fn parse_single_java_file(fi: &DiscoveredFile) -> FileExtract {
    let Ok(bytes) = fs::read(&fi.abs_path) else {
        return FileExtract {
            rel_path: fi.rel_path.clone(),
            is_test: fi.is_test,
            ..Default::default()
        };
    };
    parse_java_bytes_extract(&fi.rel_path, &bytes, fi.is_test)
}

fn resolve_type_fqn<'a>(
    simple: &str,
    pkg: &str,
    imported: &FxHashMap<String, String>,
    wildcards: &[String],
    type_by_fqn: &FxHashMap<String, &'a RawTypeInfo>,
    simple_to_fqn: &FxHashMap<String, String>,
) -> Option<String> {
    if let Some(f) = imported.get(simple) {
        return Some(f.clone());
    }
    let same_pkg = if pkg.is_empty() {
        simple.to_string()
    } else {
        format!("{pkg}.{simple}")
    };
    if type_by_fqn.contains_key(&same_pkg) {
        return Some(same_pkg);
    }
    for wp in wildcards {
        let cand = format!("{wp}.{simple}");
        if type_by_fqn.contains_key(&cand) {
            return Some(cand);
        }
    }
    simple_to_fqn.get(simple).cloned()
}

fn find_field_type_with_super(
    owner_fqn: &str,
    field: &str,
    type_by_fqn: &FxHashMap<String, &RawTypeInfo>,
    direct_supers: &FxHashMap<String, FxHashSet<String>>,
    simple_to_fqn: &FxHashMap<String, String>,
) -> Option<String> {
    let mut seen = FxHashSet::default();
    let mut dq = VecDeque::new();
    dq.push_back(owner_fqn.to_string());
    let mut guard = 0;
    while let Some(cur) = dq.pop_front() {
        if guard > 16 || !seen.insert(cur.clone()) {
            continue;
        }
        guard += 1;
        if let Some(ti) = type_by_fqn.get(&cur) {
            if let Some(ft) = ti.field_types.get(field) {
                return Some(ft.clone());
            }
        }
        if let Some(parents) = direct_supers.get(&cur) {
            for p in parents {
                if let Some(pfqn) = simple_to_fqn.get(p) {
                    dq.push_back(pfqn.clone());
                } else {
                    dq.push_back(p.clone());
                }
            }
        }
    }
    None
}

fn find_methods_with_super<'a>(
    owner_fqn: Option<&str>,
    owner_simple: &str,
    call_name: &str,
    methods_by_fqn: &'a FxHashMap<String, FxHashMap<String, Vec<&'a MethodMeta>>>,
    methods_by_simple: &'a FxHashMap<String, FxHashMap<String, Vec<&'a MethodMeta>>>,
    direct_supers: &FxHashMap<String, FxHashSet<String>>,
    simple_to_fqn: &FxHashMap<String, String>,
) -> Vec<&'a MethodMeta> {
    if let Some(fqn) = owner_fqn {
        if let Some(v) = methods_by_fqn.get(fqn).and_then(|m| m.get(call_name)) {
            if !v.is_empty() {
                return v.clone();
            }
        }
        let mut seen = FxHashSet::default();
        let mut dq = VecDeque::new();
        if let Some(ps) = direct_supers.get(fqn) {
            for p in ps {
                dq.push_back(p.clone());
            }
        }
        let mut guard = 0;
        while let Some(p) = dq.pop_front() {
            if guard > 12 || !seen.insert(p.clone()) {
                continue;
            }
            guard += 1;
            let pfqn = simple_to_fqn.get(&p).cloned().unwrap_or(p.clone());
            if let Some(v) = methods_by_fqn.get(&pfqn).and_then(|m| m.get(call_name)) {
                if !v.is_empty() {
                    return v.clone();
                }
            }
            if let Some(ps) = direct_supers.get(&pfqn) {
                for np in ps {
                    dq.push_back(np.clone());
                }
            }
        }
    }
    if let Some(v) = methods_by_simple.get(owner_simple).and_then(|m| m.get(call_name)) {
        return v.clone();
    }
    Vec::new()
}

fn is_lombok_or_record_accessor(
    fqn: Option<&str>,
    call_name: &str,
    type_by_fqn: &FxHashMap<String, &RawTypeInfo>,
    direct_supers: &FxHashMap<String, FxHashSet<String>>,
    simple_to_fqn: &FxHashMap<String, String>,
) -> Option<String> {
    let fqn = fqn?;
    let mut seen = FxHashSet::default();
    let mut dq = VecDeque::new();
    dq.push_back(fqn.to_string());
    let mut guard = 0;
    while let Some(cur) = dq.pop_front() {
        if guard > 12 || !seen.insert(cur.clone()) {
            continue;
        }
        guard += 1;
        if let Some(ti) = type_by_fqn.get(&cur) {
            if ti.is_record {
                if let Some(ft) = ti.field_types.get(call_name) {
                    return Some(ft.clone());
                }
            }
            if ti.lombok_getter || ti.lombok_setter {
                if let Some(rest) = call_name.strip_prefix("get").or_else(|| call_name.strip_prefix("set")).or_else(|| call_name.strip_prefix("is")) {
                    if let Some(first) = rest.chars().next() {
                        if first.is_ascii_uppercase() {
                            let fname = format!("{}{}", first.to_ascii_lowercase(), &rest[first.len_utf8()..]);
                            if let Some(ft) = ti.field_types.get(&fname) {
                                return Some(ft.clone());
                            }
                        }
                    }
                }
            }
            if ti.lombok_builder && matches!(call_name, "builder" | "toBuilder" | "build") {
                return Some(ti.simple_name.clone());
            }
        }
        if let Some(ps) = direct_supers.get(&cur) {
            for p in ps {
                if let Some(pfqn) = simple_to_fqn.get(p) {
                    dq.push_back(pfqn.clone());
                }
            }
        }
    }
    None
}

/// Pass 3: Native Rust JVM `.class` bytecode enrichment via `cafebabe` + `rayon` — ZERO JVM needed!
fn enrich_from_bytecode_native(
    root: &Path,
    methods_by_fqn: &FxHashMap<String, FxHashMap<String, Vec<&MethodMeta>>>,
    all_subtypes: &FxHashMap<String, FxHashSet<String>>,
    fqn_to_file: &FxHashMap<String, String>,
) -> (usize, Vec<CallEdge>) {
    let mut class_files: Vec<PathBuf> = Vec::new();
    let mut dirs_to_scan = Vec::new();
    let add_if_exists = |base: &Path, out: &mut Vec<PathBuf>| {
        for rel in [
            "target/classes",
            "target/test-classes",
            "build/classes/java/main",
            "build/classes/java/test",
        ] {
            let p = base.join(rel);
            if p.is_dir() {
                out.push(p);
            }
        }
    };
    add_if_exists(root, &mut dirs_to_scan);
    if let Ok(rd) = fs::read_dir(root) {
        for ent in rd.flatten() {
            if ent.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                let n = ent.file_name().to_string_lossy().to_string();
                if !n.starts_with('.') && n != "node_modules" {
                    add_if_exists(&ent.path(), &mut dirs_to_scan);
                }
            }
        }
    }
    for dir in dirs_to_scan {
        let mut stack = vec![dir];
        while let Some(d) = stack.pop() {
            if let Ok(rd) = fs::read_dir(d) {
                for ent in rd.flatten() {
                    let p = ent.path();
                    if p.is_dir() {
                        stack.push(p);
                    } else if p.extension().and_then(|e| e.to_str()) == Some("class") {
                        class_files.push(p);
                    }
                }
            }
        }
    }
    if class_files.is_empty() {
        return (0, Vec::new());
    }

    let per_class: Vec<(usize, Vec<CallEdge>)> = class_files
        .par_iter()
        .map(|cf| {
            let Ok(bytes) = fs::read(cf) else {
                return (0, Vec::new());
            };
            let Ok(parsed) = cafebabe::parse_class(&bytes) else {
                return (0, Vec::new());
            };
            let owner_fqn = parsed.this_class.replace('/', ".");
            let Some(owner_file) = fqn_to_file.get(&owner_fqn) else {
                return (1, Vec::new());
            };
            let Some(owner_methods) = methods_by_fqn.get(&owner_fqn) else {
                return (1, Vec::new());
            };
            let mut edges = Vec::new();
            for m in &parsed.methods {
                let mname = m.name.as_ref();
                let Some(from_list) = owner_methods.get(mname) else {
                    continue;
                };
                let Some(from_meta) = from_list.first() else {
                    continue;
                };
                for attr in &m.attributes {
                    if let AttributeData::Code(code) = &attr.data {
                        let mut line_table: Vec<(usize, u32)> = Vec::new();
                        for ca in &code.attributes {
                            if let AttributeData::LineNumberTable(entries) = &ca.data {
                                for e in entries {
                                    line_table.push((e.start_pc as usize, e.line_number as u32));
                                }
                            }
                        }
                        line_table.sort_by_key(|x| x.0);
                        let line_at = |pc: usize| -> u32 {
                            match line_table.binary_search_by_key(&pc, |x| x.0) {
                                Ok(idx) => line_table[idx].1,
                                Err(0) => from_meta.line,
                                Err(idx) => line_table[idx - 1].1,
                            }
                        };
                        if let Some(bc) = &code.bytecode {
                            for (pc, op) in &bc.opcodes {
                                let mr = match op {
                                    Opcode::Invokevirtual(mr)
                                    | Opcode::Invokeinterface(mr, _)
                                    | Opcode::Invokestatic(mr)
                                    | Opcode::Invokespecial(mr) => mr,
                                    _ => continue,
                                };
                                let target_fqn = mr.class_name.replace('/', ".");
                                if EXTERNAL_PKG_PREFIXES.iter().any(|p| target_fqn.starts_with(p)) {
                                    continue;
                                }
                                let t_name = mr.name_and_type.name.as_ref();
                                let call_line = line_at(*pc);
                                if let Some(targets) = methods_by_fqn.get(&target_fqn).and_then(|mm| mm.get(t_name)) {
                                    for tm in targets {
                                        edges.push(CallEdge {
                                            from_id: from_meta.id.clone(),
                                            to_id: tm.id.clone(),
                                            file: owner_file.clone(),
                                            line: call_line,
                                            confidence: "bytecode".to_string(),
                                            callee_text: t_name.to_string(),
                                        });
                                    }
                                    let t_simple = target_fqn.rsplit('.').next().unwrap_or(&target_fqn);
                                    if let Some(subs) = all_subtypes.get(t_simple) {
                                        for sub_fqn in subs {
                                            if let Some(impls) = methods_by_fqn.get(sub_fqn).and_then(|mm| mm.get(t_name)) {
                                                for im in impls {
                                                    edges.push(CallEdge {
                                                        from_id: from_meta.id.clone(),
                                                        to_id: im.id.clone(),
                                                        file: owner_file.clone(),
                                                        line: call_line,
                                                        confidence: "polymorphic".to_string(),
                                                        callee_text: t_name.to_string(),
                                                    });
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            (1, edges)
        })
        .collect();

    let mut total_classes = 0;
    let mut all_edges = Vec::new();
    for (cnt, mut es) in per_class {
        total_classes += cnt;
        all_edges.append(&mut es);
    }
    (total_classes, all_edges)
}

/// Full 3-pass native Rust Java analyzer (incremental blake3 per-file cache + parallel Tree-sitter + whole-project semantic linker + native `cafebabe` bytecode).
pub fn analyze_java_files(
    root: &Path,
    files: &[DiscoveredFile],
    graph: &mut ProjectGraph,
    mut cache: Option<&mut crate::cache::SrcproofCache>,
) {
    if files.is_empty() {
        return;
    }

    // PASS 1: Targeted compressed per-file blake3 extract cache + parallel deserialize & Tree-sitter!
    let needed_keys: Vec<(String, String)> = files
        .iter()
        .map(|fi| (fi.rel_path.clone(), fi.blob_sha.clone()))
        .collect();
    let cached_map = cache
        .as_ref()
        .map(|c| c.load_file_extracts_for("java", &needed_keys))
        .unwrap_or_default();

    let decoded: Vec<Option<FileExtract>> = files
        .par_iter()
        .map(|fi| {
            cached_map
                .get(&(fi.rel_path.clone(), fi.blob_sha.clone()))
                .and_then(|raw_json| serde_json::from_str::<FileExtract>(raw_json).ok())
        })
        .collect();

    let mut extracts: Vec<Option<FileExtract>> = decoded;
    let mut to_parse: Vec<(usize, &DiscoveredFile)> = Vec::new();
    let mut cache_hits = 0usize;
    for (i, fi) in files.iter().enumerate() {
        if extracts[i].is_some() {
            cache_hits += 1;
        } else {
            to_parse.push((i, fi));
        }
    }

    let newly_parsed: Vec<(usize, String, String, FileExtract)> = to_parse
        .par_iter()
        .map(|&(i, fi)| (i, fi.rel_path.clone(), fi.blob_sha.clone(), parse_single_java_file(fi)))
        .collect();

    if let Some(ref mut c) = cache {
        if !newly_parsed.is_empty() {
            let serialized: Vec<(String, String, String)> = newly_parsed
                .par_iter()
                .filter_map(|(_, rp, sha, ex)| {
                    serde_json::to_string(ex).ok().map(|j| (rp.clone(), sha.clone(), j))
                })
                .collect();
            let _ = c.save_file_extracts("java", &serialized);
        }
    }

    let parsed_count = newly_parsed.len();
    for (i, _, _, ex) in newly_parsed {
        extracts[i] = Some(ex);
    }
    let extracts: Vec<FileExtract> = extracts.into_iter().flatten().collect();
    let _ = (cache_hits, parsed_count);

    // Global lookup tables
    let mut fqn_to_file: FxHashMap<String, String> = FxHashMap::default();
    let mut pkg_to_files: FxHashMap<String, Vec<String>> = FxHashMap::default();
    let mut simple_to_fqn: FxHashMap<String, String> = FxHashMap::default();
    let mut type_by_fqn: FxHashMap<String, &RawTypeInfo> = FxHashMap::default();
    let mut type_by_simple: FxHashMap<String, &RawTypeInfo> = FxHashMap::default();
    let mut methods_by_fqn: FxHashMap<String, FxHashMap<String, Vec<&MethodMeta>>> = FxHashMap::default();
    let mut methods_by_simple: FxHashMap<String, FxHashMap<String, Vec<&MethodMeta>>> = FxHashMap::default();
    let mut direct_subtypes: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut direct_supertypes: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    let mut endpoints_by_norm_route: FxHashMap<String, Vec<&HttpEndpointMeta>> = FxHashMap::default();

    for ex in &extracts {
        pkg_to_files
            .entry(ex.pkg.clone())
            .or_default()
            .push(ex.rel_path.clone());
        for ti in &ex.types {
            fqn_to_file.insert(ti.fqn.clone(), ti.file.clone());
            simple_to_fqn.entry(ti.simple_name.clone()).or_insert_with(|| ti.fqn.clone());
            type_by_fqn.insert(ti.fqn.clone(), ti);
            type_by_simple.entry(ti.simple_name.clone()).or_insert(ti);
            for p in &ti.parents {
                direct_subtypes.entry(p.clone()).or_default().insert(ti.fqn.clone());
                direct_supertypes.entry(ti.fqn.clone()).or_default().insert(p.clone());
            }
        }
        for mm in &ex.methods {
            methods_by_fqn
                .entry(mm.owner_fqn.clone())
                .or_default()
                .entry(mm.name.clone())
                .or_default()
                .push(mm);
            methods_by_simple
                .entry(mm.owner_simple.clone())
                .or_default()
                .entry(mm.name.clone())
                .or_default()
                .push(mm);
        }
        for ep in &ex.http_endpoints {
            let norm = normalize_route_pattern(&ep.route);
            endpoints_by_norm_route.entry(norm).or_default().push(ep);
        }
    }

    // Transitive subtype closure
    let mut all_subtypes: FxHashMap<String, FxHashSet<String>> = FxHashMap::default();
    for (parent, direct) in &direct_subtypes {
        let mut closure = FxHashSet::default();
        let mut dq: VecDeque<String> = direct.iter().cloned().collect();
        while let Some(cur) = dq.pop_front() {
            if !closure.insert(cur.clone()) {
                continue;
            }
            let simple = cur.rsplit('.').next().unwrap_or(&cur);
            if let Some(n) = direct_subtypes.get(simple) {
                for x in n {
                    dq.push_back(x.clone());
                }
            }
            if let Some(n) = direct_subtypes.get(&cur) {
                for x in n {
                    dq.push_back(x.clone());
                }
            }
        }
        all_subtypes.insert(parent.clone(), closure);
    }

    // PASS 2: Whole-project semantic linking
    let mut emitted_calls: FxHashSet<(String, String, u32)> = FxHashSet::default();
    let mut self_calls_by_from: FxHashMap<String, Vec<(String, u32)>> = FxHashMap::default();

    let emit_call = |calls: &mut Vec<CallEdge>,
                     emitted: &mut FxHashSet<(String, String, u32)>,
                     from_id: &str,
                     to_id: &str,
                     file: &str,
                     line: u32,
                     conf: &str,
                     callee_text: &str| {
        let key = (from_id.to_string(), to_id.to_string(), line);
        if emitted.insert(key) {
            calls.push(CallEdge {
                from_id: from_id.to_string(),
                to_id: to_id.to_string(),
                file: file.to_string(),
                line,
                confidence: conf.to_string(),
                callee_text: callee_text.to_string(),
            });
        }
    };

    for ex in &extracts {
        graph.symbols.extend(ex.symbols.iter().cloned());
        graph.state_edges.extend(ex.state_edges.iter().cloned());
        graph.exec_boundaries.extend(ex.exec_boundaries.iter().cloned());
        graph.test_assertions.extend(ex.test_assertions.iter().cloned());
        graph.security_rules.extend(ex.security_rules.iter().cloned());

        let mut imported_simple_to_fqn: FxHashMap<String, String> = FxHashMap::default();
        let mut imported_ext_simples: FxHashSet<String> = FxHashSet::default();
        let mut imported_ext_statics: FxHashSet<String> = FxHashSet::default();
        let mut wildcards: Vec<String> = Vec::new();
        let mut emitted_imports: FxHashSet<String> = FxHashSet::default();

        for ri in &ex.imports {
            if ri.wildcard {
                wildcards.push(ri.specifier.clone());
                if let Some(tf_list) = pkg_to_files.get(&ri.specifier) {
                    for tf in tf_list {
                        if tf != &ex.rel_path && emitted_imports.insert(tf.clone()) {
                            graph.imports.push(ImportEdge {
                                from_file: ex.rel_path.clone(),
                                to_file: tf.clone(),
                                specifier: format!("{}.*", ri.specifier),
                                line: ri.line,
                                language: LanguageId::Java,
                            });
                        }
                    }
                }
            } else {
                let mut tf = fqn_to_file.get(&ri.specifier);
                if tf.is_none() && ri.is_static {
                    if let Some(dot) = ri.specifier.rfind('.') {
                        tf = fqn_to_file.get(&ri.specifier[..dot]);
                    }
                }
                let simple = ri.specifier.rsplit('.').next().unwrap_or(&ri.specifier);
                let imp_pkg = ri.specifier.rfind('.').map(|i| &ri.specifier[..i]).unwrap_or("");
                if let Some(target_file) = tf {
                    if target_file != &ex.rel_path && emitted_imports.insert(target_file.clone()) {
                        graph.imports.push(ImportEdge {
                            from_file: ex.rel_path.clone(),
                            to_file: target_file.clone(),
                            specifier: ri.specifier.clone(),
                            line: ri.line,
                            language: LanguageId::Java,
                        });
                    }
                    imported_simple_to_fqn.insert(simple.to_string(), ri.specifier.clone());
                } else if EXTERNAL_PKG_PREFIXES.iter().any(|p| ri.specifier.starts_with(p))
                    || (!imp_pkg.is_empty() && !pkg_to_files.contains_key(imp_pkg))
                {
                    if ri.is_static {
                        imported_ext_statics.insert(simple.to_string());
                    } else {
                        imported_ext_simples.insert(simple.to_string());
                    }
                }
            }
        }

        // Resolve mocks
        for mr in &ex.mocks {
            let target_fqn = imported_simple_to_fqn
                .get(&mr.target_simple_type)
                .or_else(|| simple_to_fqn.get(&mr.target_simple_type));
            let target_file = target_fqn.and_then(|f| fqn_to_file.get(f)).cloned();
            graph.mocks.push(MockEdge {
                test_file: mr.test_file.clone(),
                test_id: mr.test_id.clone(),
                target_file,
                target_symbol_id: None,
                target_name: mr.target_simple_type.clone(),
                mechanism: mr.mechanism.clone(),
                line: mr.line,
                confidence: "exact".to_string(),
            });
        }

        // Resolve calls
        for rcs in &ex.calls {
            let mut target_simple = rcs.scope_var_type.clone();
            if target_simple.is_empty()
                && !rcs.scope_raw_root.is_empty()
                && matches!(rcs.scope_kind.as_str(), "var" | "field")
            {
                if let Some(inh) = find_field_type_with_super(
                    &rcs.owner_fqn,
                    &rcs.scope_raw_root,
                    &type_by_fqn,
                    &direct_supertypes,
                    &simple_to_fqn,
                ) {
                    target_simple = inh;
                }
            }

            if rcs.scope_kind == "this"
                && (imported_ext_statics.contains(&rcs.call_name) || is_fluent_test_root(&rcs.call_name))
            {
                continue;
            }
            if rcs.scope_kind == "chain"
                && !rcs.scope_raw_root.is_empty()
                && (imported_ext_statics.contains(&rcs.scope_raw_root) || is_fluent_test_root(&rcs.scope_raw_root))
            {
                continue;
            }

            // Multi-hop chained return-type inference
            let mut is_builder_chain = false;
            if rcs.scope_kind == "chain" && !rcs.chain_steps.is_empty() {
                let mut cur_type = rcs.chained_base_type.clone();
                if cur_type.is_empty() && !rcs.scope_raw_root.is_empty() {
                    if let Some(inh) = find_field_type_with_super(
                        &rcs.owner_fqn,
                        &rcs.scope_raw_root,
                        &type_by_fqn,
                        &direct_supertypes,
                        &simple_to_fqn,
                    ) {
                        cur_type = inh;
                    }
                }
                if !cur_type.is_empty() && (is_external_type(&cur_type) || imported_ext_simples.contains(&cur_type)) {
                    continue;
                }
                for step in &rcs.chain_steps {
                    if cur_type.is_empty() {
                        break;
                    }
                    if is_external_type(&cur_type) || imported_ext_simples.contains(&cur_type) {
                        cur_type = "__EXT__".to_string();
                        break;
                    }
                    if step == "builder" || step == "toBuilder" {
                        is_builder_chain = true;
                        continue;
                    }
                    if is_builder_chain {
                        if step == "build" {
                            is_builder_chain = false;
                        }
                        continue;
                    }
                    let step_fqn = resolve_type_fqn(&cur_type, &ex.pkg, &imported_simple_to_fqn, &wildcards, &type_by_fqn, &simple_to_fqn);
                    let step_ms = find_methods_with_super(step_fqn.as_deref(), &cur_type, step, &methods_by_fqn, &methods_by_simple, &direct_supertypes, &simple_to_fqn);
                    if let Some(first_m) = step_ms.first() {
                        if !first_m.return_type.is_empty() {
                            cur_type = first_m.return_type.clone();
                            continue;
                        }
                    }
                    if let Some(acc_ret) = is_lombok_or_record_accessor(step_fqn.as_deref(), step, &type_by_fqn, &direct_supertypes, &simple_to_fqn) {
                        cur_type = acc_ret;
                    } else {
                        cur_type.clear();
                    }
                }
                if cur_type == "__EXT__" || is_builder_chain {
                    continue;
                }
                if !cur_type.is_empty() {
                    target_simple = cur_type;
                }
            }

            if !target_simple.is_empty()
                && (is_external_type(&target_simple) || imported_ext_simples.contains(&target_simple))
            {
                continue;
            }

            let mut resolved = false;
            if rcs.scope_kind == "this" {
                let cands = find_methods_with_super(
                    Some(&rcs.owner_fqn),
                    &rcs.owner_simple,
                    &rcs.call_name,
                    &methods_by_fqn,
                    &methods_by_simple,
                    &direct_supertypes,
                    &simple_to_fqn,
                );
                let arity_matched: Vec<&MethodMeta> = cands
                    .iter()
                    .copied()
                    .filter(|m| m.param_count == rcs.arg_count)
                    .collect();
                let chosen = if !arity_matched.is_empty() { arity_matched } else { cands };
                for tm in chosen {
                    emit_call(&mut graph.calls, &mut emitted_calls, &rcs.from_id, &tm.id, &rcs.file, rcs.line, "exact", &rcs.callee_text);
                    if tm.owner_fqn == rcs.owner_fqn && tm.id != rcs.from_id {
                        self_calls_by_from
                            .entry(rcs.from_id.clone())
                            .or_default()
                            .push((tm.id.clone(), rcs.line));
                    }
                    resolved = true;
                }
                if !resolved
                    && is_lombok_or_record_accessor(Some(&rcs.owner_fqn), &rcs.call_name, &type_by_fqn, &direct_supertypes, &simple_to_fqn).is_some()
                {
                    resolved = true;
                }
            } else if !target_simple.is_empty() {
                let target_fqn = resolve_type_fqn(&target_simple, &ex.pkg, &imported_simple_to_fqn, &wildcards, &type_by_fqn, &simple_to_fqn);
                let cands = find_methods_with_super(
                    target_fqn.as_deref(),
                    &target_simple,
                    &rcs.call_name,
                    &methods_by_fqn,
                    &methods_by_simple,
                    &direct_supertypes,
                    &simple_to_fqn,
                );
                let arity_matched: Vec<&MethodMeta> = cands
                    .iter()
                    .copied()
                    .filter(|m| m.param_count == rcs.arg_count)
                    .collect();
                let chosen = if !arity_matched.is_empty() { arity_matched } else { cands };
                for tm in chosen {
                    emit_call(&mut graph.calls, &mut emitted_calls, &rcs.from_id, &tm.id, &rcs.file, rcs.line, "exact", &rcs.callee_text);
                    resolved = true;
                }
                // Polymorphic dispatch into all concrete subclasses
                if let Some(subs) = all_subtypes.get(&target_simple) {
                    for sub_fqn in subs {
                        if let Some(impls) = methods_by_fqn.get(sub_fqn).and_then(|mm| mm.get(&rcs.call_name)) {
                            let ar_impl: Vec<&MethodMeta> = impls
                                .iter()
                                .copied()
                                .filter(|m| m.param_count == rcs.arg_count)
                                .collect();
                            let picked = if !ar_impl.is_empty() { ar_impl } else { impls.clone() };
                            for im in picked {
                                emit_call(&mut graph.calls, &mut emitted_calls, &rcs.from_id, &im.id, &rcs.file, rcs.line, "polymorphic", &rcs.callee_text);
                                resolved = true;
                            }
                        }
                    }
                }
                if !resolved
                    && is_lombok_or_record_accessor(target_fqn.as_deref(), &rcs.call_name, &type_by_fqn, &direct_supertypes, &simple_to_fqn).is_some()
                {
                    resolved = true;
                }
                // Ignore JpaRepository / CrudRepository inherited framework calls
                if !resolved {
                    if let Some(tfqn) = target_fqn.as_deref() {
                        if let Some(ti) = type_by_fqn.get(tfqn) {
                            if ti.parents.iter().any(|p| p.contains("Repository")) {
                                resolved = true;
                            }
                        }
                    }
                }
            }

            if !resolved && !ex.is_test && rcs.scope_kind != "this" {
                let mentions_ext_type = rcs.scope_kind == "other"
                    && (imported_ext_simples.iter().any(|et| rcs.callee_text.contains(et.as_str()))
                        || rcs.callee_text.contains("ContentDisposition")
                        || rcs.callee_text.contains("HttpHeaders")
                        || rcs.callee_text.contains("ResponseEntity")
                        || rcs.callee_text.contains("Optional."));
                let is_trivial = mentions_ext_type
                    || matches!(
                        rcs.call_name.as_str(),
                        "debug" | "info" | "warn" | "error" | "trace" | "toString" | "equals" | "hashCode"
                            | "getClass" | "size" | "isEmpty" | "length" | "trim" | "stream" | "map"
                            | "filter" | "collect" | "orElse" | "orElseThrow" | "orElseNull" | "isPresent"
                            | "get" | "add" | "put" | "contains" | "containsKey" | "values"
                            | "keySet" | "entrySet" | "forEach" | "toList" | "of" | "valueOf" | "name"
                            | "format" | "startsWith" | "endsWith" | "split" | "replace" | "substring"
                            | "toLowerCase" | "toUpperCase" | "compareTo" | "abs" | "signum"
                    );
                if !is_trivial {
                    graph.unresolved_calls.push(UnresolvedCall {
                        from_id: rcs.from_id.clone(),
                        file: rcs.file.clone(),
                        line: rcs.line,
                        callee_text: rcs.callee_text.clone(),
                        reason: "untyped chain, dynamic dispatch, or unindexed receiver".to_string(),
                    });
                }
            }
        }

        // Resolve MockMvc / WebTestClient HTTP route calls in test files!
        if ex.is_test && !ex.http_test_calls.is_empty() {
            let mut super_consts: FxHashMap<String, String> = FxHashMap::default();
            for ti in &ex.types {
                let mut seen = FxHashSet::default();
                let mut dq: VecDeque<String> = direct_supertypes
                    .get(&ti.fqn)
                    .map(|s| s.iter().cloned().collect())
                    .unwrap_or_default();
                let mut g = 0;
                while let Some(ps) = dq.pop_front() {
                    if g > 12 || !seen.insert(ps.clone()) {
                        continue;
                    }
                    g += 1;
                    let p_info = simple_to_fqn
                        .get(&ps)
                        .and_then(|f| type_by_fqn.get(f))
                        .or_else(|| type_by_simple.get(&ps));
                    if let Some(pi) = p_info {
                        for (k, v) in &pi.string_constants {
                            super_consts.insert(k.clone(), v.clone());
                        }
                        if let Some(nps) = direct_supertypes.get(&pi.fqn) {
                            for np in nps {
                                dq.push_back(np.clone());
                            }
                        }
                    }
                }
            }
            for htc in &ex.http_test_calls {
                let mut cands = vec![htc.route_template.clone()];
                if let Some(tail) = htc.route_template.strip_prefix("{_}/") {
                    for base in super_consts.values() {
                        cands.push(format!("{base}/{tail}"));
                    }
                }
                for cand in cands {
                    let norm = normalize_route_pattern(&cand);
                    if let Some(eps) = endpoints_by_norm_route.get(&norm) {
                        for ep in eps {
                            if htc.method == "ANY" || ep.method == "ANY" || htc.method == ep.method {
                                let auth_tag = if htc.has_auth_403_assert { " [AUTH_403_TESTED]" } else { "" };
                                emit_call(
                                    &mut graph.calls,
                                    &mut emitted_calls,
                                    &htc.from_id,
                                    &ep.symbol_id,
                                    &htc.file,
                                    htc.line,
                                    "heuristic",
                                    &format!("HTTP {} {}{}", htc.method, ep.route, auth_tag),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    // Export lightweight MethodBoundaryHints for the `ascent` Datalog engine!
    for ex in &extracts {
        if ex.is_test {
            continue;
        }
        for mm in &ex.methods {
            graph.method_hints.push(MethodBoundaryHint {
                callable_id: mm.id.clone(),
                callable_name: mm.qname.clone(),
                owner_type: mm.owner_fqn.clone(),
                file: mm.file.clone(),
                line: mm.line,
                is_transactional: mm.is_transactional,
                has_method_transactional: mm.has_method_transactional,
                has_distinct_tx_propagation: mm.has_distinct_tx_propagation,
                is_async: mm.is_async,
                swallows_exception: mm.swallows_exception,
                swallow_line: mm.swallow_line,
                self_calls: self_calls_by_from.remove(&mm.id).unwrap_or_default(),
            });
        }
    }

    // PASS 3: Native Rust `cafebabe` bytecode enrichment (ZERO JVM!)
    let (bytecode_classes, bc_edges) =
        enrich_from_bytecode_native(root, &methods_by_fqn, &all_subtypes, &fqn_to_file);
    for e in bc_edges {
        emit_call(
            &mut graph.calls,
            &mut emitted_calls,
            &e.from_id,
            &e.to_id,
            &e.file,
            e.line,
            &e.confidence,
            &e.callee_text,
        );
    }

    let mut notes = vec![format!(
        "native tree-sitter-java + rayon ({} threads, zero-JVM)",
        rayon::current_num_threads()
    )];
    if bytecode_classes > 0 {
        notes.push(format!("native cafebabe bytecode active ({bytecode_classes} .class files)"));
    }
    if !graph.security_rules.is_empty() {
        notes.push(format!("SecurityFilterChain rules extracted ({})", graph.security_rules.len()));
    }

    graph.adapters.push(AdapterReport {
        adapter_id: "rust-java-native".to_string(),
        languages: vec![LanguageId::Java],
        tier: if bytecode_classes > 0 {
            "bytecode+source".to_string()
        } else {
            "native-compiler".to_string()
        },
        files_analyzed: files.len(),
        notes,
    });
}
