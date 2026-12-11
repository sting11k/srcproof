use crate::datalog::shortest_call_paths;
use crate::lang::build_or_load_graph;
use crate::snapshot::resolve_root;
use crate::types::{CacheStats, LanguageId, ProjectGraph, SnapshotInfo, SymbolNode, is_likely_test_path};
use anyhow::Result;
use ascent::ascent;
use rayon::prelude::*;
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

ascent! {
    struct TaintDatalog;

    relation call_edge(u32, u32);
    relation taint_source(u32, u8);             // (sym_idx, source_kind)
    relation taint_sink(u32, u8, u32);          // (sym_idx, sink_kind, line)
    relation sanitizer_node(u32);
    relation tainted(u32, u32, u8, u8);         // (origin_src, cur_sym, source_kind, hops)
    relation taint_flow(u32, u32, u8, u8, u32, u8); // (origin_src, sink_sym, src_kind, sink_kind, sink_line, hops)

    tainted(s, s, sk, 0) <-- taint_source(s, sk);

    tainted(orig, callee, sk, h + 1) <--
        tainted(orig, cur, sk, h),
        !sanitizer_node(cur),
        call_edge(cur, callee),
        if *h < 5;

    taint_flow(orig, sink, sk, sink_k, line, h) <--
        tainted(orig, sink, sk, h),
        !sanitizer_node(sink),
        taint_sink(sink, sink_k, line);
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TaintFinding {
    pub severity: String, // "critical" | "high" | "medium"
    pub sink_kind: String,
    pub source_kind: String,
    pub source_symbol: String,
    pub source_file: String,
    pub source_line: u32,
    pub sink_symbol: String,
    pub sink_file: String,
    pub sink_line: u32,
    pub sink_code: String,
    pub hops: u8,
    pub witness_path: Vec<String>,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TaintReport {
    pub sources_scanned: usize,
    pub sinks_scanned: usize,
    pub sanitizers_detected: usize,
    pub findings_total: usize,
    pub findings: Vec<TaintFinding>,
}

const SRC_HTTP_INPUT: u8 = 1;
const SRC_FILE_UPLOAD: u8 = 2;
const SRC_EXTERNAL_EVENT: u8 = 3;

const SINK_SQL_INJECTION: u8 = 1;
const SINK_COMMAND_INJECTION: u8 = 2;
const SINK_PATH_TRAVERSAL: u8 = 3;
const SINK_CODE_OR_SPEL_INJECTION: u8 = 4;
const SINK_XSS_HTML: u8 = 5;
const SINK_SSRF_DYNAMIC_URL: u8 = 6;

fn source_kind_label(k: u8) -> &'static str {
    match k {
        SRC_HTTP_INPUT => "http_user_input",
        SRC_FILE_UPLOAD => "multipart_file_upload",
        _ => "external_message_or_event",
    }
}

fn sink_kind_info(k: u8) -> (&'static str, &'static str) {
    match k {
        SINK_SQL_INJECTION => ("sql_injection", "critical"),
        SINK_COMMAND_INJECTION => ("command_injection", "critical"),
        SINK_CODE_OR_SPEL_INJECTION => ("code_or_spel_injection", "critical"),
        SINK_PATH_TRAVERSAL => ("path_traversal", "high"),
        SINK_XSS_HTML => ("xss_raw_html", "high"),
        _ => ("ssrf_dynamic_url", "medium"),
    }
}

#[derive(Debug, Clone)]
struct FileTaintSignals {
    sources: Vec<(String, u8)>,            // (sym_id, src_kind)
    sinks: Vec<(String, u8, u32, String)>, // (sym_id, sink_kind, line, code)
    sanitizers: Vec<String>,               // sym_id
    stream_only_callables: Vec<String>,    // sym_id (passes InputStream / getResourceAsStream, never File/Path)
}

fn is_constant_map_lookup_sql(trimmed: &str, body_text: &str, file_text: &str) -> bool {
    // Detect immutable compile-time Map.of(...) / enum catalog lookups like:
    //   static final Map<String, Catalog> CATALOGS = Map.of(...);
    //   Catalog catalog = CATALOGS.get(code);
    //   jdbc.query("SELECT id, " + catalog.labelColumn + " AS name FROM " + catalog.table ...)
    if !file_text.contains("Map.of(") && !file_text.contains("Map.ofEntries(") {
        return false;
    }
    static INTERP_OBJ_RE: OnceLock<Regex> = OnceLock::new();
    let obj_re = INTERP_OBJ_RE.get_or_init(|| {
        Regex::new(r#"\+\s*([a-z][A-Za-z0-9_]*)\.[a-zA-Z_][A-Za-z0-9_]*"#).unwrap()
    });
    let mut vars: Vec<&str> = obj_re
        .captures_iter(trimmed)
        .filter_map(|c| c.get(1).map(|m| m.as_str()))
        .collect();
    if vars.is_empty() {
        return false;
    }
    vars.sort_unstable();
    vars.dedup();
    // Every interpolated object variable must be assigned from an UPPER_CASE constant map `.get(`
    // defined with `Map.of(` in the same file, and there must be no non-field bare `+ userVar` concat.
    static BARE_PLUS_VAR_RE: OnceLock<Regex> = OnceLock::new();
    let bare_re = BARE_PLUS_VAR_RE.get_or_init(|| {
        Regex::new(r#"\+\s*([a-z][A-Za-z0-9_]*)\s*(?:\+|,|\)|$)"#).unwrap()
    });
    // Allow internal safe SQL clause variables like `where` only if assigned from literals/parameters in body
    for cap in bare_re.captures_iter(trimmed) {
        let v = &cap[1];
        let safe_clause = v == "where"
            && !body_text.contains(&format!("{v} = {v} +"))
            && (body_text.contains("String where =") || body_text.contains("where ="));
        if !safe_clause {
            return false;
        }
    }
    vars.iter().all(|v| {
        let assign_pat = format!("{v} = ");
        body_text.lines().any(|l| {
            if let Some(pos) = l.find(&assign_pat) {
                let rhs = l[pos + assign_pat.len()..].trim();
                if let Some(dot) = rhs.find(".get(") {
                    let map_name = rhs[..dot].trim();
                    return map_name.len() >= 2
                        && map_name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
                        && (file_text.contains(&format!("{map_name} = Map.of("))
                            || file_text.contains(&format!("{map_name} = Map.ofEntries(")));
                }
            }
            false
        })
    })
}

fn looks_like_dynamic_sql(line: &str, body_text: &str, file_text: &str) -> bool {
    let trimmed = line.trim();
    if trimmed.starts_with("//") || trimmed.starts_with('*') || trimmed.starts_with('#') {
        return false;
    }
    let has_sql_sink = trimmed.contains("createNativeQuery(")
        || trimmed.contains("createQuery(")
        || trimmed.contains("jdbcTemplate.execute(")
        || trimmed.contains("jdbcTemplate.query(")
        || trimmed.contains("jdbcTemplate.update(")
        || trimmed.contains("jdbc.execute(")
        || trimmed.contains("jdbc.query(")
        || trimmed.contains("jdbc.update(")
        || trimmed.contains("statement.execute")
        || trimmed.contains("$queryRawUnsafe(")
        || trimmed.contains("cursor.execute(")
        || trimmed.contains(".raw(");
    if !has_sql_sink {
        return false;
    }
    // Exclude purely literal / parameterized queries without dynamic interpolation or concatenation
    let has_dynamic_concat = trimmed.contains(" + ")
        || trimmed.contains("+ \"")
        || trimmed.contains("\"+")
        || trimmed.contains("${")
        || trimmed.contains("String.format(")
        || trimmed.contains(".formatted(")
        || trimmed.contains("f\"")
        || trimmed.contains("f'");
    if !has_dynamic_concat {
        return false;
    }
    // Exclude purely static SQL constant concatenations like:
    //   `MEMBERSHIP_SELECT + "WHERE m.id = :id"` or `ENDORSEMENT_SQL.formatted("AND e.id = :id")`
    static CONST_FMT_LITERAL_RE: OnceLock<Regex> = OnceLock::new();
    let cfl = CONST_FMT_LITERAL_RE.get_or_init(|| {
        Regex::new(r#"\b[A-Z][A-Z0-9_]{2,}\s*\.\s*formatted\s*\(\s*"[^"]*"\s*\)"#).unwrap()
    });
    if cfl.is_match(trimmed) && !trimmed.contains(" + ") {
        return false;
    }
    static CONST_PLUS_LITERAL_RE: OnceLock<Regex> = OnceLock::new();
    let cpl = CONST_PLUS_LITERAL_RE.get_or_init(|| {
        Regex::new(r#"\(\s*[A-Z][A-Z0-9_]{2,}\s*\+\s*"[^"]*"\s*[,)]"#).unwrap()
    });
    if cpl.is_match(trimmed) {
        return false;
    }
    if is_constant_map_lookup_sql(trimmed, body_text, file_text) {
        return false;
    }
    true
}

fn looks_like_command_injection(line: &str) -> bool {
    let t = line.trim();
    if t.starts_with("//") || t.starts_with('*') || t.starts_with('#') {
        return false;
    }
    let has_sink = t.contains("Runtime.getRuntime().exec(")
        || t.contains("new ProcessBuilder(")
        || t.contains("child_process.exec(")
        || t.contains("execSync(")
        || t.contains("os.system(")
        || (t.contains("subprocess.") && t.contains("shell=True"));
    if !has_sink {
        return false;
    }
    // Static constant command literal like `Runtime.getRuntime().exec("git status")` without variable concat is lower risk
    let has_var_or_concat = t.contains(" + ") || t.contains("${") || !t.contains("\"");
    has_var_or_concat || t.contains("shell=True")
}

fn looks_like_path_traversal(line: &str, body_text: &str) -> bool {
    let t = line.trim();
    if t.starts_with("//") || t.starts_with('*') || t.starts_with('#') {
        return false;
    }
    let has_path_sink = t.contains("Paths.get(")
        || t.contains("Path.of(")
        || t.contains("new File(")
        || t.contains("Files.write(")
        || t.contains("Files.read")
        || t.contains("Files.copy(")
        || t.contains("Files.delete(")
        || t.contains("fs.readFile")
        || t.contains("fs.writeFile")
        || t.contains("fs.unlink");
    if !has_path_sink {
        return false;
    }
    // Check if the argument is purely a quoted constant string (no dynamic variable)
    static PURE_LITERAL_RE: OnceLock<Regex> = OnceLock::new();
    let re = PURE_LITERAL_RE.get_or_init(|| {
        Regex::new(r#"(?:Paths\.get|Path\.of|new File)\s*\(\s*"[^"]*"\s*\)"#).unwrap()
    });
    if re.is_match(t) {
        return false;
    }
    // Path confinement sanitizer check (`.normalize()` + `.startsWith(`)
    if body_text.contains(".normalize()") && body_text.contains(".startsWith(") {
        return false;
    }
    // Regex allowlist sanitization stripping path separators & dots (e.g. `replaceAll("[^a-zA-Z0-9_-]", "_")`)
    if body_text.contains("replaceAll(\"[^a-zA-Z0-9")
        || body_text.contains("replaceAll(\"[^A-Za-z0-9")
        || body_text.contains("replaceAll(\"[^a-z0-9")
        || body_text.contains("replaceAll(\"[^\\\\w")
        || (body_text.contains("replace(\"..\"") && body_text.contains("replace(\"/\""))
    {
        return false;
    }
    // Reject obvious safe system/temp path constants
    if t.contains("createTempFile") || t.contains("java.io.tmpdir") || t.contains("ClassPathResource") {
        return false;
    }
    true
}

fn looks_like_code_or_spel(line: &str) -> bool {
    let t = line.trim();
    if t.starts_with("//") || t.starts_with('*') || t.starts_with('#') {
        return false;
    }
    t.contains("parseExpression(")
        || t.contains("ObjectInputStream(")
        || t.contains("pickle.loads(")
        || (t.contains("yaml.load(") && !t.contains("SafeLoader"))
        || t.contains("eval(")
        || t.contains("new Function(")
}

fn looks_like_xss(line: &str, body_text: &str, lang: LanguageId) -> bool {
    let t = line.trim();
    if t.starts_with("//") || t.starts_with('*') || t.starts_with("<!--") {
        return false;
    }
    let is_web_lang = matches!(
        lang,
        LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue | LanguageId::Php
    );
    let has_xss = t.contains("v-html=")
        || t.contains(".innerHTML")
        || t.contains(".outerHTML")
        || t.contains("dangerouslySetInnerHTML")
        || (is_web_lang && t.contains("document.write("));
    if !has_xss {
        return false;
    }
    let sanitized = body_text.contains("DOMPurify")
        || body_text.contains("sanitizeHtml")
        || body_text.contains("escapeHtml")
        || body_text.contains("HtmlUtils.htmlEscape");
    !sanitized
}

fn looks_like_ssrf(line: &str) -> bool {
    let t = line.trim();
    if t.starts_with("//") || t.starts_with('*') || t.starts_with('#') {
        return false;
    }
    let has_http = t.contains("restTemplate.exchange(")
        || t.contains("restTemplate.getForObject(")
        || t.contains("restTemplate.postForObject(")
        || t.contains("webClient.get().uri(")
        || t.contains("webClient.post().uri(")
        || t.contains("restClient.get().uri(")
        || t.contains("restClient.post().uri(")
        || t.contains("HttpRequest.newBuilder(")
        || t.contains(".openConnection(")
        || t.contains(".openStream(")
        || t.contains("requests.get(")
        || t.contains("requests.post(");
    if !has_http {
        return false;
    }
    // Ignore purely static quoted URLs or relative paths
    static STATIC_URI_RE: OnceLock<Regex> = OnceLock::new();
    let re = STATIC_URI_RE.get_or_init(|| {
        Regex::new(r#"(?:exchange|getForObject|postForObject|uri|newBuilder|requests\.get|requests\.post)\s*\(\s*"[^"]+"\s*[,)]"#).unwrap()
    });
    if re.is_match(t) {
        return false;
    }
    if t.contains("ResponseEntity.created(") || t.contains("URI.create(\"/") {
        return false;
    }
    let tl = t.to_ascii_lowercase();
    tl.contains("url") || tl.contains("uri") || tl.contains("endpoint") || tl.contains("href") || t.contains(" + ")
}

fn is_sanitizer_callable(sym: &SymbolNode, body_text: &str) -> bool {
    let nl = sym.name.to_ascii_lowercase();
    if nl.starts_with("sanitize")
        || nl.starts_with("escape")
        || nl.starts_with("clean")
        || nl.starts_with("normalize")
        || nl.starts_with("whitelist")
        || nl.starts_with("allowlist")
        || nl.contains("sanitize")
        || nl.contains("escapehtml")
    {
        return true;
    }
    // Strong explicit path/input sanitization inside body
    if body_text.contains("DOMPurify.sanitize")
        || body_text.contains("HtmlUtils.htmlEscape")
        || (body_text.contains(".normalize()") && body_text.contains(".startsWith("))
    {
        return true;
    }
    false
}

fn detect_source_kind(sym: &SymbolNode, body_text: &str) -> Option<u8> {
    let sig = sym.signature.as_deref().unwrap_or("");
    if sig.contains("MultipartFile") || body_text.contains("MultipartFile") || body_text.contains("FormData") {
        return Some(SRC_FILE_UPLOAD);
    }
    if sym.entrypoint.as_ref().map(|e| e.kind == "http").unwrap_or(false) {
        if sig.contains("@RequestBody")
            || sig.contains("@RequestParam")
            || sig.contains("@PathVariable")
            || sig.contains("@RequestHeader")
            || sig.contains("HttpServletRequest")
            || sig.contains("String ")
            || sym.language != LanguageId::Java
        {
            return Some(SRC_HTTP_INPUT);
        }
    }
    if sym.annotations.iter().any(|a| {
        a.contains("KafkaListener")
            || a.contains("RabbitListener")
            || a.contains("SqsListener")
            || a.contains("EventListener")
    }) {
        return Some(SRC_EXTERNAL_EVENT);
    }
    if matches!(sym.language, LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue)
        && (body_text.contains("useRoute()")
            || body_text.contains("req.body")
            || body_text.contains("req.query")
            || body_text.contains("req.params"))
    {
        return Some(SRC_HTTP_INPUT);
    }
    None
}

fn scan_file_taint_signals(root: &Path, rel_file: &str, syms: &[&SymbolNode]) -> FileTaintSignals {
    let mut out = FileTaintSignals {
        sources: Vec::new(),
        sinks: Vec::new(),
        sanitizers: Vec::new(),
        stream_only_callables: Vec::new(),
    };
    let Ok(raw) = fs::read_to_string(root.join(rel_file)) else {
        return out;
    };
    let lines: Vec<&str> = raw.lines().collect();
    if lines.is_empty() {
        return out;
    }

    for &sym in syms {
        if sym.kind != "callable" {
            continue;
        }
        let s_idx = (sym.start_line as usize).saturating_sub(1).min(lines.len());
        let e_idx = (sym.end_line as usize).min(lines.len()).max(s_idx);
        let body_slice = &lines[s_idx..e_idx];
        let body_text = body_slice.join("\n");

        if let Some(sk) = detect_source_kind(sym, &body_text) {
            out.sources.push((sym.id.clone(), sk));
        }
        if is_sanitizer_callable(sym, &body_text) {
            out.sanitizers.push(sym.id.clone());
        }
        // Detect stream-only callers (passing InputStream / getResourceAsStream, never File/Path)
        // so overloaded `compile(InputStream)` calls do not falsely flow into `compile(File)` / `compile(String path)`!
        if (body_text.contains("InputStream")
            || body_text.contains("getInputStream(")
            || body_text.contains("getResourceAsStream("))
            && !body_text.contains("new File(")
            && !body_text.contains("Paths.get(")
            && !body_text.contains("Path.of(")
        {
            out.stream_only_callables.push(sym.id.clone());
        }

        for (offset, &line_txt) in body_slice.iter().enumerate() {
            let ln = (s_idx + offset + 1) as u32;
            let clip = |s: &str| {
                let t = s.trim();
                if t.len() > 140 {
                    format!("{}...", &t[..t.floor_char_boundary(137)])
                } else {
                    t.to_string()
                }
            };
            if looks_like_dynamic_sql(line_txt, &body_text, &raw) {
                out.sinks.push((sym.id.clone(), SINK_SQL_INJECTION, ln, clip(line_txt)));
            }
            if looks_like_command_injection(line_txt) {
                out.sinks.push((sym.id.clone(), SINK_COMMAND_INJECTION, ln, clip(line_txt)));
            }
            if looks_like_path_traversal(line_txt, &body_text) {
                out.sinks.push((sym.id.clone(), SINK_PATH_TRAVERSAL, ln, clip(line_txt)));
            }
            if looks_like_code_or_spel(line_txt) {
                out.sinks.push((sym.id.clone(), SINK_CODE_OR_SPEL_INJECTION, ln, clip(line_txt)));
            }
            if looks_like_xss(line_txt, &body_text, sym.language) {
                out.sinks.push((sym.id.clone(), SINK_XSS_HTML, ln, clip(line_txt)));
            }
            if looks_like_ssrf(line_txt) {
                out.sinks.push((sym.id.clone(), SINK_SSRF_DYNAMIC_URL, ln, clip(line_txt)));
            }
        }
    }

    out
}

/// Runs compiled `ascent!` Datalog inter-procedural taint analysis (Source -> Sanitizer -> Sink)
/// in memory over `graph`, optionally scoped to a file prefix or explicit changed-file set.
pub fn compute_taint_in_memory(
    root: &Path,
    graph: &ProjectGraph,
    scope: Option<&str>,
    target_files: Option<&FxHashSet<String>>,
    max_items: usize,
) -> TaintReport {
    let test_set: FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
    let scope_pref = scope.unwrap_or("").trim_start_matches("./");

    let mut prod_syms_by_file: FxHashMap<&str, Vec<&SymbolNode>> = FxHashMap::default();
    let mut id_to_idx: FxHashMap<&str, u32> = FxHashMap::default();
    let mut idx_to_sym: Vec<&SymbolNode> = Vec::new();

    for s in &graph.symbols {
        if s.kind != "callable" || test_set.contains(s.file.as_str()) || is_likely_test_path(&s.file) {
            continue;
        }
        let idx = idx_to_sym.len() as u32;
        id_to_idx.insert(s.id.as_str(), idx);
        idx_to_sym.push(s);
        prod_syms_by_file.entry(s.file.as_str()).or_default().push(s);
    }

    // If `target_files` is given (e.g. from review_pack diff), expand 2 hops upstream/downstream so
    // we catch flows where EITHER the source OR sink OR middleman changed, without scanning all 3,783 files!
    let files_to_scan: Vec<(&str, Vec<&SymbolNode>)> = if let Some(tf) = target_files {
        let mut adj_up: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
        let mut adj_dn: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
        for e in &graph.calls {
            if id_to_idx.contains_key(e.from_id.as_str()) && id_to_idx.contains_key(e.to_id.as_str()) {
                adj_dn.entry(e.from_id.as_str()).or_default().push(e.to_id.as_str());
                adj_up.entry(e.to_id.as_str()).or_default().push(e.from_id.as_str());
            }
        }
        let mut relevant_files: FxHashSet<&str> = FxHashSet::default();
        let mut frontier: Vec<&str> = Vec::new();
        for s in &idx_to_sym {
            if tf.contains(&s.file) {
                relevant_files.insert(s.file.as_str());
                frontier.push(s.id.as_str());
            }
        }
        let mut visited: FxHashSet<&str> = frontier.iter().copied().collect();
        for _ in 0..3 {
            let mut next = Vec::new();
            for cur in frontier {
                for nbr_list in [adj_up.get(cur), adj_dn.get(cur)].into_iter().flatten() {
                    for &nbr in nbr_list {
                        if visited.insert(nbr) {
                            if let Some(&idx) = id_to_idx.get(nbr) {
                                relevant_files.insert(idx_to_sym[idx as usize].file.as_str());
                            }
                            next.push(nbr);
                        }
                    }
                }
            }
            frontier = next;
        }
        prod_syms_by_file
            .into_iter()
            .filter(|(f, _)| relevant_files.contains(f))
            .collect()
    } else if !scope_pref.is_empty() {
        prod_syms_by_file
            .into_iter()
            .filter(|(f, _)| f.starts_with(scope_pref))
            .collect()
    } else {
        prod_syms_by_file.into_iter().collect()
    };

    // Parallel scan across all CPU cores via rayon!
    let per_file: Vec<FileTaintSignals> = files_to_scan
        .par_iter()
        .map(|(f, syms)| scan_file_taint_signals(root, f, syms))
        .collect();

    let mut prog = TaintDatalog::default();
    let mut sink_code_map: FxHashMap<(u32, u8, u32), String> = FxHashMap::default();
    let mut sources_scanned = 0usize;
    let mut sinks_scanned = 0usize;
    let mut sanitizers_detected = 0usize;

    let mut stream_only_set: FxHashSet<u32> = FxHashSet::default();
    let mut path_sink_set: FxHashSet<u32> = FxHashSet::default();

    for sig in per_file {
        for (sid, sk) in sig.sources {
            if let Some(&idx) = id_to_idx.get(sid.as_str()) {
                prog.taint_source.push((idx, sk));
                sources_scanned += 1;
            }
        }
        for (sid, sk, ln, code) in sig.sinks {
            if let Some(&idx) = id_to_idx.get(sid.as_str()) {
                prog.taint_sink.push((idx, sk, ln));
                sink_code_map.insert((idx, sk, ln), code);
                if sk == SINK_PATH_TRAVERSAL {
                    path_sink_set.insert(idx);
                }
                sinks_scanned += 1;
            }
        }
        for sid in sig.sanitizers {
            if let Some(&idx) = id_to_idx.get(sid.as_str()) {
                prog.sanitizer_node.push((idx,));
                sanitizers_detected += 1;
            }
        }
        for sid in sig.stream_only_callables {
            if let Some(&idx) = id_to_idx.get(sid.as_str()) {
                stream_only_set.insert(idx);
            }
        }
    }

    if sources_scanned == 0 || sinks_scanned == 0 {
        return TaintReport {
            sources_scanned,
            sinks_scanned,
            sanitizers_detected,
            findings_total: 0,
            findings: Vec::new(),
        };
    }

    for e in &graph.calls {
        if let (Some(&f), Some(&t)) = (id_to_idx.get(e.from_id.as_str()), id_to_idx.get(e.to_id.as_str())) {
            if f != t {
                // Skip overload mismatch: stream-only caller (passing InputStream) calling a File/String path sink overload
                if stream_only_set.contains(&f) && path_sink_set.contains(&t) {
                    let t_sig = idx_to_sym[t as usize].signature.as_deref().unwrap_or("");
                    if !t_sig.contains("InputStream") && (t_sig.contains("File") || t_sig.contains("String") || t_sig.contains("Path")) {
                        continue;
                    }
                }
                prog.call_edge.push((f, t));
            }
        }
    }

    // Run compiled semi-naive `ascent!` Datalog taint fixpoint!
    prog.run();

    // Keep shortest-hop finding per (source, sink, sink_kind, sink_line)
    let mut best: FxHashMap<(u32, u32, u8, u32), (u8, u8)> = FxHashMap::default();
    for &(orig, sink, sk, sink_k, ln, hops) in &prog.taint_flow {
        let key = (orig, sink, sink_k, ln);
        let replace = match best.get(&key) {
            None => true,
            Some(&(_, old_h)) => hops < old_h,
        };
        if replace {
            best.insert(key, (sk, hops));
        }
    }

    let sym_map: FxHashMap<&str, &SymbolNode> = idx_to_sym.iter().map(|&s| (s.id.as_str(), s)).collect();
    let mut findings: Vec<TaintFinding> = Vec::new();
    for ((orig_idx, sink_idx, sink_k, ln), (src_k, hops)) in best {
        let src_sym = idx_to_sym[orig_idx as usize];
        let sink_sym = idx_to_sym[sink_idx as usize];
        if let Some(tf) = target_files {
            if !tf.contains(&src_sym.file) && !tf.contains(&sink_sym.file) {
                continue;
            }
        }
        let (sk_label, sev) = sink_kind_info(sink_k);
        let src_label = source_kind_label(src_k);
        let witness_path: Vec<String> = if orig_idx == sink_idx {
            vec![src_sym.qualified_name.clone()]
        } else {
            let paths = shortest_call_paths(graph, &src_sym.id, &sink_sym.id, 5, 1);
            paths
                .into_iter()
                .next()
                .map(|p| {
                    p.into_iter()
                        .map(|id| sym_map.get(id.as_str()).map(|s| s.qualified_name.clone()).unwrap_or(id))
                        .collect()
                })
                .unwrap_or_else(|| vec![src_sym.qualified_name.clone(), sink_sym.qualified_name.clone()])
        };
        let sink_code = sink_code_map
            .get(&(sink_idx, sink_k, ln))
            .cloned()
            .unwrap_or_default();
        findings.push(TaintFinding {
            severity: sev.to_string(),
            sink_kind: sk_label.to_string(),
            source_kind: src_label.to_string(),
            source_symbol: src_sym.qualified_name.clone(),
            source_file: src_sym.file.clone(),
            source_line: src_sym.start_line,
            sink_symbol: sink_sym.qualified_name.clone(),
            sink_file: sink_sym.file.clone(),
            sink_line: ln,
            sink_code,
            hops,
            witness_path: witness_path.clone(),
            detail: format!(
                "Unsanitized {src_label} flows ({hops}h) from {} -> {} ({sk_label}) via {}",
                src_sym.qualified_name,
                sink_sym.qualified_name,
                witness_path.join(" -> ")
            ),
        });
    }

    let sev_rank = |s: &str| match s {
        "critical" => 0u8,
        "high" => 1,
        _ => 2,
    };
    findings.sort_by(|a, b| {
        sev_rank(&a.severity)
            .cmp(&sev_rank(&b.severity))
            .then_with(|| a.hops.cmp(&b.hops))
            .then_with(|| a.sink_file.cmp(&b.sink_file))
            .then_with(|| a.sink_line.cmp(&b.sink_line))
    });
    let total = findings.len();
    findings.truncate(max_items.clamp(5, 80));

    TaintReport {
        sources_scanned,
        sinks_scanned,
        sanitizers_detected,
        findings_total: total,
        findings,
    }
}

pub fn query_taint(
    root_opt: Option<&str>,
    scope: Option<&str>,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<(SnapshotInfo, TaintReport, CacheStats)> {
    let root = resolve_root(root_opt)?;
    let res = build_or_load_graph(&root, use_cache, cache_path)?;
    let rep = compute_taint_in_memory(&root, &res.graph, scope, None, max_items);
    Ok((res.snapshot, rep, res.cache))
}
