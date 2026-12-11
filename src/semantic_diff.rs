use crate::lang::java::parse_java_bytes_symbols;
use crate::lang::ts_vue::parse_ts_vue_bytes_symbols;
use crate::types::{LanguageId, SymbolNode, is_likely_test_path, normalize_route_pattern};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;
use std::process::Command;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SemanticChangeFinding {
    pub severity: String, // "critical" | "high" | "medium"
    pub kind: String,     // "SECURITY_REGRESSION" | "TX_BOUNDARY_CHANGED" | "API_ENDPOINT_REMOVED" | "API_ROUTE_CHANGED" | "PUBLIC_SIGNATURE_CHANGED"
    pub file: String,
    pub symbol: String,
    pub line: u32,
    pub before: String,
    pub after: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub http_method: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub http_route: Option<String>,
    pub detail: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SemanticDiffReport {
    pub files_compared: usize,
    pub deleted_code_files: Vec<String>,
    pub findings: Vec<SemanticChangeFinding>,
}

#[derive(Debug, Clone)]
struct DiffEntry {
    status: char, // 'A' | 'M' | 'D' | 'R'
    old_path: String,
    new_path: String,
}

fn git_name_status(root: &Path, base_ref: Option<&str>, head_ref: Option<&str>) -> Vec<DiffEntry> {
    let mut args = vec!["diff", "--name-status", "--find-renames"];
    let range;
    match (base_ref, head_ref) {
        (Some(b), Some(h)) => {
            range = format!("{b}..{h}");
            args.push(&range);
        }
        (Some(b), None) => args.push(b),
        (None, Some(h)) => args.push(h),
        (None, None) => args.push("HEAD"),
    }
    let mut out = Vec::new();
    let Ok(res) = Command::new("git").args(&args).current_dir(root).output() else {
        return out;
    };
    if !res.status.success() {
        return out;
    }
    for line in String::from_utf8_lossy(&res.stdout).lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        if parts.len() < 2 {
            continue;
        }
        let st = parts[0].chars().next().unwrap_or('M');
        if st == 'R' && parts.len() >= 3 {
            out.push(DiffEntry {
                status: 'R',
                old_path: parts[1].replace('\\', "/"),
                new_path: parts[2].replace('\\', "/"),
            });
        } else {
            let p = parts[1].replace('\\', "/");
            out.push(DiffEntry {
                status: st,
                old_path: p.clone(),
                new_path: p,
            });
        }
    }
    out
}

fn read_blob_from_tree(tree: &gix::Tree<'_>, rel_path: &str) -> Option<Vec<u8>> {
    let entry = tree.lookup_entry_by_path(rel_path).ok()??;
    let obj = entry.object().ok()?;
    Some(obj.data.clone())
}

fn parse_symbols_from_bytes(rel_path: &str, bytes: &[u8], lang: LanguageId, is_test: bool) -> Vec<SymbolNode> {
    match lang {
        LanguageId::Java => parse_java_bytes_symbols(rel_path, bytes, is_test),
        LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue => {
            let raw = String::from_utf8_lossy(bytes);
            parse_ts_vue_bytes_symbols(rel_path, &raw, lang, is_test)
        }
        _ => Vec::new(),
    }
}

fn security_guards_only(guards: &[String]) -> Vec<String> {
    guards
        .iter()
        .filter(|g| {
            let l = g.to_ascii_lowercase();
            !l.contains("transactional")
                && (l.contains("preauthorize")
                    || l.contains("postauthorize")
                    || l.contains("secured")
                    || l.contains("rolesallowed")
                    || l.contains("permission")
                    || l.contains("auth")
                    || l.contains("role")
                    || l.contains("guard")
                    || l.contains("middleware"))
        })
        .cloned()
        .collect()
}

fn tx_guards_only(guards: &[String]) -> Vec<String> {
    guards
        .iter()
        .filter(|g| g.to_ascii_lowercase().contains("transactional"))
        .cloned()
        .collect()
}

fn normalize_sig(sig: &str) -> String {
    // Compare parameter list & return signature cleanly without whitespace/annotation noise
    let s = sig.trim();
    if let (Some(lp), Some(rp)) = (s.find('('), s.rfind(')')) {
        if lp < rp {
            let params: String = s[lp..=rp].split_whitespace().collect::<Vec<_>>().join(" ");
            return params;
        }
    }
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn compare_file_symbols(
    rel_file: &str,
    base_syms: &[SymbolNode],
    head_syms: &[SymbolNode],
    file_deleted: bool,
) -> Vec<SemanticChangeFinding> {
    let mut findings = Vec::new();
    let mut head_by_qname: FxHashMap<&str, Vec<&SymbolNode>> = FxHashMap::default();
    for s in head_syms {
        if s.kind == "callable" {
            head_by_qname.entry(s.qualified_name.as_str()).or_default().push(s);
        }
    }

    let mut base_by_qname: FxHashMap<&str, Vec<&SymbolNode>> = FxHashMap::default();
    for s in base_syms {
        if s.kind == "callable" {
            base_by_qname.entry(s.qualified_name.as_str()).or_default().push(s);
        }
    }

    // Track all HTTP routes surviving in head so renaming a method while preserving the exact route doesn't false-alarm
    let mut head_routes: FxHashSet<(String, String)> = FxHashSet::default();
    for s in head_syms {
        if let Some(ref ep) = s.entrypoint {
            if ep.kind == "http" {
                if let Some(ref r) = ep.route {
                    head_routes.insert((
                        ep.method.as_deref().unwrap_or("ANY").to_string(),
                        normalize_route_pattern(r),
                    ));
                }
            }
        }
    }

    for (qname, b_list) in &base_by_qname {
        let h_list = head_by_qname.get(qname).map(|v| v.as_slice()).unwrap_or(&[]);

        if h_list.is_empty() {
            // Callable removed (either method deleted or entire file deleted)
            for bs in b_list {
                if let Some(ref ep) = bs.entrypoint {
                    if ep.kind == "http" {
                        if let Some(ref r) = ep.route {
                            let m = ep.method.as_deref().unwrap_or("ANY").to_string();
                            let norm = normalize_route_pattern(r);
                            if !head_routes.contains(&(m.clone(), norm)) {
                                findings.push(SemanticChangeFinding {
                                    severity: "high".to_string(),
                                    kind: "API_ENDPOINT_REMOVED".to_string(),
                                    file: rel_file.to_string(),
                                    symbol: bs.qualified_name.clone(),
                                    line: bs.start_line,
                                    before: format!("{m} {r}"),
                                    after: if file_deleted { "<file deleted>".to_string() } else { "<removed>".to_string() },
                                    http_method: Some(m.clone()),
                                    http_route: Some(r.clone()),
                                    detail: format!(
                                        "HTTP endpoint `{m} {r}` ({}) existed at base_ref and was removed (breaking API change)",
                                        bs.qualified_name
                                    ),
                                });
                            }
                        }
                    }
                }
            }
            continue;
        }

        // Single-overload (or primary) comparison for guards, @Transactional, HTTP route, and signature
        if b_list.len() == 1 && h_list.len() == 1 {
            let bs = b_list[0];
            let hs = h_list[0];

            // 1. SECURITY_REGRESSION: Security guard removed or weakened
            let b_sec = security_guards_only(&bs.guards);
            let h_sec = security_guards_only(&hs.guards);
            if !b_sec.is_empty() {
                let removed_guards: Vec<String> = b_sec
                    .iter()
                    .filter(|bg| !h_sec.contains(bg))
                    .cloned()
                    .collect();
                if !removed_guards.is_empty() && h_sec.len() < b_sec.len() {
                    let ep_m = hs.entrypoint.as_ref().and_then(|e| e.method.clone());
                    let ep_r = hs.entrypoint.as_ref().and_then(|e| e.route.clone());
                    let after_s = if h_sec.is_empty() { "<NONE — UNGUARDED>".to_string() } else { h_sec.join(", ") };
                    let before_s = b_sec.join(", ");
                    findings.push(SemanticChangeFinding {
                        severity: "critical".to_string(),
                        kind: "SECURITY_REGRESSION".to_string(),
                        file: rel_file.to_string(),
                        symbol: hs.qualified_name.clone(),
                        line: hs.start_line,
                        before: before_s.clone(),
                        after: after_s.clone(),
                        http_method: ep_m,
                        http_route: ep_r,
                        detail: format!(
                            "Security guard removed on {}: had [{}] at base_ref, now [{}]",
                            hs.qualified_name, before_s, after_s
                        ),
                    });
                }
            }

            // 2. TX_BOUNDARY_CHANGED: @Transactional removed or propagation changed
            let b_tx = tx_guards_only(&bs.guards);
            let h_tx = tx_guards_only(&hs.guards);
            if b_tx != h_tx && (!b_tx.is_empty() || !h_tx.is_empty()) {
                let removed = !b_tx.is_empty() && h_tx.is_empty();
                let before_tx = if b_tx.is_empty() { "<none>".to_string() } else { b_tx.join(", ") };
                let after_tx = if h_tx.is_empty() { "<REMOVED>".to_string() } else { h_tx.join(", ") };
                findings.push(SemanticChangeFinding {
                    severity: if removed { "high" } else { "medium" }.to_string(),
                    kind: "TX_BOUNDARY_CHANGED".to_string(),
                    file: rel_file.to_string(),
                    symbol: hs.qualified_name.clone(),
                    line: hs.start_line,
                    before: before_tx.clone(),
                    after: after_tx.clone(),
                    http_method: None,
                    http_route: None,
                    detail: format!(
                        "Transactional boundary changed on {}: {} -> {}",
                        hs.qualified_name, before_tx, after_tx
                    ),
                });
            }

            // 3. API_ROUTE_CHANGED: HTTP method or normalized route changed on existing controller method
            if let (Some(bep), Some(hep)) = (&bs.entrypoint, &hs.entrypoint) {
                if bep.kind == "http" && hep.kind == "http" {
                    let bm = bep.method.as_deref().unwrap_or("ANY");
                    let hm = hep.method.as_deref().unwrap_or("ANY");
                    let br = bep.route.as_deref().unwrap_or("");
                    let hr = hep.route.as_deref().unwrap_or("");
                    if bm != hm || normalize_route_pattern(br) != normalize_route_pattern(hr) {
                        findings.push(SemanticChangeFinding {
                            severity: "high".to_string(),
                            kind: "API_ROUTE_CHANGED".to_string(),
                            file: rel_file.to_string(),
                            symbol: hs.qualified_name.clone(),
                            line: hs.start_line,
                            before: format!("{bm} {br}"),
                            after: format!("{hm} {hr}"),
                            http_method: Some(bm.to_string()),
                            http_route: Some(br.to_string()),
                            detail: format!(
                                "HTTP endpoint route changed on {}: `{bm} {br}` -> `{hm} {hr}` (breaking API contract)",
                                hs.qualified_name
                            ),
                        });
                    }
                }
            }

            // 4. PUBLIC_SIGNATURE_CHANGED: Exported/public method changed parameter signature
            if bs.exported && hs.exported {
                if let (Some(bsig), Some(hsig)) = (&bs.signature, &hs.signature) {
                    let bn = normalize_sig(bsig);
                    let hn = normalize_sig(hsig);
                    if bn != hn && bn.starts_with('(') && hn.starts_with('(') {
                        findings.push(SemanticChangeFinding {
                            severity: "medium".to_string(),
                            kind: "PUBLIC_SIGNATURE_CHANGED".to_string(),
                            file: rel_file.to_string(),
                            symbol: hs.qualified_name.clone(),
                            line: hs.start_line,
                            before: bn.clone(),
                            after: hn.clone(),
                            http_method: None,
                            http_route: None,
                            detail: format!(
                                "Public callable signature changed on {}: `{bn}` -> `{hn}`",
                                hs.qualified_name
                            ),
                        });
                    }
                }
            }
        }
    }

    findings
}

/// Pure-Rust `gix` Semantic Diff comparing AST symbol tables at `base_ref` vs `head_ref`
/// for ONLY modified/deleted/renamed production code files in the diff (`~5–25ms`).
pub fn compute_semantic_diff(
    root: &Path,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    max_files: usize,
) -> SemanticDiffReport {
    let mut report = SemanticDiffReport::default();
    let entries = git_name_status(root, base_ref, head_ref);
    if entries.is_empty() {
        return report;
    }

    let Ok(repo) = gix::open(root) else {
        return report;
    };
    let base_spec = base_ref.unwrap_or("HEAD");
    let base_tree = repo
        .rev_parse_single(base_spec)
        .ok()
        .and_then(|id| id.object().ok())
        .and_then(|o| o.peel_to_tree().ok());
    let head_tree = head_ref.and_then(|hs| {
        repo.rev_parse_single(hs)
            .ok()
            .and_then(|id| id.object().ok())
            .and_then(|o| o.peel_to_tree().ok())
    });

    let Some(bt) = base_tree else {
        return report;
    };

    // Collect blob pairs in-process via `gix` (fast single-threaded ODB reads -> parallel rayon AST parse!)
    let mut work: Vec<(String, LanguageId, Vec<u8>, Option<Vec<u8>>, bool)> = Vec::new();
    for e in &entries {
        let is_test = is_likely_test_path(&e.old_path) || is_likely_test_path(&e.new_path);
        if is_test {
            continue;
        }
        let Some(lang) = LanguageId::from_extension(&e.old_path)
            .or_else(|| LanguageId::from_extension(&e.new_path))
        else {
            continue;
        };
        if !matches!(
            lang,
            LanguageId::Java | LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue
        ) {
            continue;
        }

        if e.status == 'D' {
            report.deleted_code_files.push(e.old_path.clone());
            if work.len() < max_files {
                if let Some(base_bytes) = read_blob_from_tree(&bt, &e.old_path) {
                    work.push((e.old_path.clone(), lang, base_bytes, None, true));
                }
            }
        } else if e.status == 'M' || e.status == 'R' {
            if work.len() < max_files {
                if let Some(base_bytes) = read_blob_from_tree(&bt, &e.old_path) {
                    let head_bytes = if let Some(ref ht) = head_tree {
                        read_blob_from_tree(ht, &e.new_path)
                    } else {
                        fs::read(root.join(&e.new_path)).ok()
                    };
                    if head_bytes.is_some() {
                        work.push((e.new_path.clone(), lang, base_bytes, head_bytes, false));
                    }
                }
            }
        }
    }

    report.files_compared = work.len();

    let mut all_findings: Vec<SemanticChangeFinding> = work
        .par_iter()
        .flat_map(|(rel, lang, b_bytes, h_bytes_opt, deleted)| {
            let base_syms = parse_symbols_from_bytes(rel, b_bytes, *lang, false);
            let head_syms = match h_bytes_opt {
                Some(hb) => parse_symbols_from_bytes(rel, hb, *lang, false),
                None => Vec::new(),
            };
            compare_file_symbols(rel, &base_syms, &head_syms, *deleted)
        })
        .collect();

    // Sort critical -> high -> medium, then by file & line
    let rank = |sev: &str| match sev {
        "critical" => 0u8,
        "high" => 1,
        _ => 2,
    };
    all_findings.sort_by(|a, b| {
        rank(&a.severity)
            .cmp(&rank(&b.severity))
            .then_with(|| a.kind.cmp(&b.kind))
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
    });
    all_findings.truncate(40);
    report.findings = all_findings;
    report
}
