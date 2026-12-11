use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LanguageId {
    Typescript,
    Javascript,
    Vue,
    Java,
    Python,
    Go,
    Rust,
    Csharp,
    Kotlin,
    Cpp,
    C,
    Php,
    Ruby,
}

impl LanguageId {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Typescript => "typescript",
            Self::Javascript => "javascript",
            Self::Vue => "vue",
            Self::Java => "java",
            Self::Python => "python",
            Self::Go => "go",
            Self::Rust => "rust",
            Self::Csharp => "csharp",
            Self::Kotlin => "kotlin",
            Self::Cpp => "cpp",
            Self::C => "c",
            Self::Php => "php",
            Self::Ruby => "ruby",
        }
    }

    pub fn from_str_opt(s: &str) -> Option<Self> {
        match s {
            "typescript" => Some(Self::Typescript),
            "javascript" => Some(Self::Javascript),
            "vue" => Some(Self::Vue),
            "java" => Some(Self::Java),
            "python" => Some(Self::Python),
            "go" => Some(Self::Go),
            "rust" => Some(Self::Rust),
            "csharp" => Some(Self::Csharp),
            "kotlin" => Some(Self::Kotlin),
            "cpp" => Some(Self::Cpp),
            "c" => Some(Self::C),
            "php" => Some(Self::Php),
            "ruby" => Some(Self::Ruby),
            _ => None,
        }
    }

    pub fn from_extension(path: &str) -> Option<Self> {
        let lower = path.to_ascii_lowercase();
        if lower.ends_with(".ts") || lower.ends_with(".tsx") || lower.ends_with(".mts") || lower.ends_with(".cts") {
            Some(Self::Typescript)
        } else if lower.ends_with(".js") || lower.ends_with(".jsx") || lower.ends_with(".mjs") || lower.ends_with(".cjs") {
            Some(Self::Javascript)
        } else if lower.ends_with(".vue") {
            Some(Self::Vue)
        } else if lower.ends_with(".java") {
            Some(Self::Java)
        } else if lower.ends_with(".py") {
            Some(Self::Python)
        } else if lower.ends_with(".go") {
            Some(Self::Go)
        } else if lower.ends_with(".rs") {
            Some(Self::Rust)
        } else if lower.ends_with(".cs") {
            Some(Self::Csharp)
        } else if lower.ends_with(".kt") || lower.ends_with(".kts") {
            Some(Self::Kotlin)
        } else if lower.ends_with(".cpp") || lower.ends_with(".cc") || lower.ends_with(".cxx") || lower.ends_with(".hpp") || lower.ends_with(".hh") {
            Some(Self::Cpp)
        } else if lower.ends_with(".c") || lower.ends_with(".h") {
            Some(Self::C)
        } else if lower.ends_with(".php") {
            Some(Self::Php)
        } else if lower.ends_with(".rb") {
            Some(Self::Ruby)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotInfo {
    pub root: String,
    pub is_git: bool,
    pub head_sha: Option<String>,
    pub branch: Option<String>,
    pub dirty_count: usize,
    pub dirty_hash: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiscoveredFile {
    pub abs_path: String,
    pub rel_path: String,
    pub language: LanguageId,
    pub blob_sha: String,
    pub is_test: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiffHunk {
    pub file: String,
    pub start_line: u32,
    pub end_line: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntrypointMeta {
    pub kind: String, // "http" | "queue" | "scheduled" | "page" | "cli"
    #[serde(skip_serializing_if = "Option::is_none")]
    pub method: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub route: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymbolNode {
    pub id: String,
    pub name: String,
    pub qualified_name: String,
    pub kind: String, // "callable" | "type" | "state" | "test"
    pub language: LanguageId,
    pub file: String,
    pub start_line: u32,
    pub end_line: u32,
    pub exported: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub container: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub annotations: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub guards: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub entrypoint: Option<EntrypointMeta>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImportEdge {
    pub from_file: String,
    pub to_file: String,
    pub specifier: String,
    pub line: u32,
    pub language: LanguageId,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CallEdge {
    pub from_id: String,
    pub to_id: String,
    pub file: String,
    pub line: u32,
    pub confidence: String, // "exact" | "polymorphic" | "heuristic" | "bytecode"
    pub callee_text: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StateEdge {
    pub callable_id: String,
    pub state_id: String,
    pub access: String, // "read" | "write"
    pub file: String,
    pub line: u32,
    pub confidence: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MockEdge {
    pub test_file: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_symbol_id: Option<String>,
    pub target_name: String,
    pub mechanism: String,
    pub line: u32,
    pub confidence: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnresolvedCall {
    pub from_id: String,
    pub file: String,
    pub line: u32,
    pub callee_text: String,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExecBoundaryFact {
    pub kind: String, // tx_swallowed_exception | tx_or_async_self_invocation | async_boundary_capture | global_orm_or_event_listener | unbounded_catch_swallow
    pub callable_id: String,
    pub callable_name: String,
    pub file: String,
    pub line: u32,
    pub detail: String,
    pub confidence: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TestAssertionFact {
    pub test_id: String,
    pub test_name: String,
    pub file: String,
    pub line: u32,
    pub real_assert_count: u32,
    pub mock_verify_count: u32,
    pub classification: String, // "real_value_assert" | "mock_verify_only" | "no_assertion_found"
}

/// Spring SecurityFilterChain / URL-level auth matcher extracted from security config classes.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityRuleFact {
    pub file: String,
    pub line: u32,
    pub http_method: Option<String>,
    pub pattern: String,
    pub rule: String, // e.g. "permitAll", "authenticated", "hasAuthority(X)", "hasAnyRole(...)"
}

/// Outbound HTTP call from frontend/client code (`useFetch`, `$fetch`, `axios`, `fetch`) for cross-repo contract linking!
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HttpClientCall {
    pub callable_id: String,
    pub callable_name: String,
    pub file: String,
    pub line: u32,
    pub method: String,
    pub route: String,
}

/// Lightweight per-method metadata fed directly into the `ascent` Datalog engine!
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MethodBoundaryHint {
    pub callable_id: String,
    pub callable_name: String,
    pub owner_type: String,
    pub file: String,
    pub line: u32,
    pub is_transactional: bool,
    pub has_method_transactional: bool,
    pub has_distinct_tx_propagation: bool,
    pub is_async: bool,
    pub swallows_exception: bool,
    pub swallow_line: u32,
    pub self_calls: Vec<(String, u32)>, // (target_callable_id, call_line)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AdapterReport {
    pub adapter_id: String,
    pub languages: Vec<LanguageId>,
    pub tier: String, // "native-compiler" | "bytecode+source" | "native-treesitter"
    pub files_analyzed: usize,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct SnapshotSummaryStats {
    pub files: usize,
    pub test_files: usize,
    pub callables: usize,
    pub types: usize,
    pub states: usize,
    pub tests: usize,
    pub entrypoints: usize,
    pub imports: usize,
    pub call_edges: usize,
    pub polymorphic_calls: usize,
    pub bytecode_calls: usize,
    pub unresolved_calls: usize,
    pub state_edges: usize,
    pub mocks_detected: usize,
    pub exec_boundaries: usize,
    pub security_rules: usize,
    pub http_client_calls: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CacheStats {
    pub enabled: bool,
    pub path: String,
    pub snapshot_hit: bool,
    pub git_fast_path: bool,
    pub elapsed_ms: u64,
}

#[derive(Debug, Clone)]
pub struct IndexedSymbolEntry {
    pub sym_idx: usize,
    pub name_lower: String,
    pub qn_lower: String,
    pub name_norm: String,
    pub qn_norm: String,
    pub route_lower: Option<String>,
    pub fan_in: usize,
    pub is_test: bool,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ProjectGraph {
    pub root: String,
    pub languages: Vec<LanguageId>,
    pub adapters: Vec<AdapterReport>,
    pub files: Vec<String>,
    pub file_languages: FxHashMap<String, LanguageId>,
    pub test_files: Vec<String>,
    pub symbols: Vec<SymbolNode>,
    pub imports: Vec<ImportEdge>,
    pub calls: Vec<CallEdge>,
    pub unresolved_calls: Vec<UnresolvedCall>,
    pub state_edges: Vec<StateEdge>,
    pub mocks: Vec<MockEdge>,
    pub exec_boundaries: Vec<ExecBoundaryFact>,
    pub test_assertions: Vec<TestAssertionFact>,
    pub security_rules: Vec<SecurityRuleFact>,
    pub http_client_calls: Vec<HttpClientCall>,
    #[serde(skip)]
    pub method_hints: Vec<MethodBoundaryHint>,
    #[serde(skip)]
    pub search_index: std::sync::Arc<std::sync::OnceLock<Vec<IndexedSymbolEntry>>>,
}

impl ProjectGraph {
    pub fn compute_stats(&self) -> SnapshotSummaryStats {
        let mut callables = 0;
        let mut types = 0;
        let mut states = 0;
        let mut tests = 0;
        let mut entrypoints = 0;
        for s in &self.symbols {
            match s.kind.as_str() {
                "callable" => callables += 1,
                "type" => types += 1,
                "state" => states += 1,
                "test" => tests += 1,
                _ => {}
            }
            if s.entrypoint.is_some() {
                entrypoints += 1;
            }
        }
        SnapshotSummaryStats {
            files: self.files.len(),
            test_files: self.test_files.len(),
            callables,
            types,
            states,
            tests,
            entrypoints,
            imports: self.imports.len(),
            call_edges: self.calls.len(),
            polymorphic_calls: self.calls.iter().filter(|c| c.confidence == "polymorphic").count(),
            bytecode_calls: self.calls.iter().filter(|c| c.confidence == "bytecode").count(),
            unresolved_calls: self.unresolved_calls.len(),
            state_edges: self.state_edges.len(),
            mocks_detected: self.mocks.len(),
            exec_boundaries: self.exec_boundaries.len(),
            security_rules: self.security_rules.len(),
            http_client_calls: self.http_client_calls.len(),
        }
    }
}

pub fn is_likely_test_path(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    lower.starts_with("src/test/")
        || lower.contains("/src/test/")
        || lower.starts_with("test/")
        || lower.starts_with("tests/")
        || lower.contains("/test/")
        || lower.contains("/tests/")
        || lower.contains("/__tests__/")
        || lower.contains(".test.")
        || lower.contains(".spec.")
        || rel.ends_with("Test.java")
        || rel.ends_with("Tests.java")
        || rel.ends_with("IT.java")
        || rel.ends_with("Spec.java")
        || rel.ends_with("_test.go")
        || rel.ends_with("_test.py")
        || lower.ends_with("_spec.rb")
        || rel.ends_with("Tests.cs")
        || rel.ends_with("Test.kt")
}

pub fn normalize_route_pattern(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    if let Some(q) = s.find('?') {
        s.truncate(q);
    }
    if let Some(scheme) = s.find("://") {
        if let Some(slash) = s[scheme + 3..].find('/') {
            s = s[scheme + 3 + slash..].to_string();
        }
    }
    // Replace {param}, :param, ${expr} with {_}
    let mut out = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'$' && i + 1 < bytes.len() && bytes[i + 1] == b'{' {
            if let Some(end) = s[i + 2..].find('}') {
                out.push_str("{_}");
                i = i + 2 + end + 1;
                continue;
            }
        } else if bytes[i] == b'{' {
            if let Some(end) = s[i + 1..].find('}') {
                out.push_str("{_}");
                i = i + 1 + end + 1;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    let mut segments = Vec::new();
    for seg in out.split('/') {
        if seg.is_empty() {
            continue;
        }
        if seg.starts_with(':')
            || seg.chars().all(|c| c.is_ascii_digit())
            || (seg.len() == 36 && seg.chars().filter(|&c| c == '-').count() == 4)
        {
            segments.push("{_}");
        } else {
            segments.push(seg);
        }
    }
    if segments.is_empty() {
        "/".to_string()
    } else {
        format!("/{}", segments.join("/"))
    }
}
