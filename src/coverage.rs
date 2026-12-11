use crate::snapshot::to_posix_rel;
use crate::types::DiffHunk;
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::UNIX_EPOCH;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileCoverageSummary {
    pub file: String,
    pub covered_changed_lines: Vec<u32>,
    pub uncovered_changed_lines: Vec<u32>,
    pub file_line_coverage_pct: Option<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RuntimeCoverageOverlay {
    pub available: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>, // "jacoco" | "lcov" | "istanbul_json"
    pub report_paths: Vec<String>,
    pub stale: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
    pub changed_lines_covered: usize,
    pub changed_lines_uncovered: usize,
    pub changed_lines_coverage_pct: Option<f64>,
    pub files: Vec<FileCoverageSummary>,
}

fn discover_reports(root: &Path) -> Option<(&'static str, Vec<PathBuf>)> {
    let mut jacoco = Vec::new();
    let mut lcov = Vec::new();
    let mut istanbul = Vec::new();

    let mut check_dir = |dir: &Path| {
        for rel in ["target/site/jacoco/jacoco.xml", "build/reports/jacoco/test/jacocoTestReport.xml"] {
            let p = dir.join(rel);
            if p.is_file() { jacoco.push(p); }
        }
        for rel in ["coverage/lcov.info", "lcov.info"] {
            let p = dir.join(rel);
            if p.is_file() { lcov.push(p); }
        }
        let i = dir.join("coverage/coverage-final.json");
        if i.is_file() { istanbul.push(i); }
    };

    check_dir(root);
    if let Ok(rd) = fs::read_dir(root) {
        for ent in rd.flatten() {
            if !ent.file_type().map(|t| t.is_dir()).unwrap_or(false) { continue; }
            let name = ent.file_name().to_string_lossy().to_string();
            if name.starts_with('.') || name == "node_modules" { continue; }
            let sub = ent.path();
            check_dir(&sub);
            if matches!(name.as_str(), "apps" | "packages" | "modules" | "services") {
                if let Ok(rd2) = fs::read_dir(&sub) {
                    for ent2 in rd2.flatten() {
                        if ent2.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                            check_dir(&ent2.path());
                        }
                    }
                }
            }
        }
    }

    if !jacoco.is_empty() {
        Some(("jacoco", jacoco))
    } else if !lcov.is_empty() {
        Some(("lcov", lcov))
    } else if !istanbul.is_empty() {
        Some(("istanbul_json", istanbul))
    } else {
        None
    }
}

fn parse_jacoco(paths: &[PathBuf], target_files: &[String]) -> FxHashMap<String, FxHashMap<u32, u32>> {
    static PKG_RE: OnceLock<Regex> = OnceLock::new();
    static SF_RE: OnceLock<Regex> = OnceLock::new();
    static LN_RE: OnceLock<Regex> = OnceLock::new();
    let pkg_re = PKG_RE.get_or_init(|| Regex::new(r#"(?s)<package\s+name="([^"]+)"[^>]*>(.*?)</package>"#).unwrap());
    let sf_re = SF_RE.get_or_init(|| Regex::new(r#"(?s)<sourcefile\s+name="([^"]+)"[^>]*>(.*?)</sourcefile>"#).unwrap());
    let ln_re = LN_RE.get_or_init(|| Regex::new(r#"<line\s+[^>]*nr="(\d+)"[^>]*ci="(\d+)"[^>]*/?>"#).unwrap());

    let mut by_suffix: FxHashMap<String, Vec<&String>> = FxHashMap::default();
    for f in target_files {
        let suffix = f
            .split("src/main/java/")
            .nth(1)
            .or_else(|| f.split("src/main/kotlin/").nth(1))
            .unwrap_or(f.as_str());
        by_suffix.entry(suffix.to_string()).or_default().push(f);
    }

    let mut hits: FxHashMap<String, FxHashMap<u32, u32>> = FxHashMap::default();
    for p in paths {
        let Ok(xml) = fs::read_to_string(p) else { continue };
        for pm in pkg_re.captures_iter(&xml) {
            let pkg = &pm[1];
            let body = &pm[2];
            for sm in sf_re.captures_iter(body) {
                let key = format!("{pkg}/{}", &sm[1]);
                let Some(matched) = by_suffix.get(&key) else { continue };
                let mut lmap: FxHashMap<u32, u32> = FxHashMap::default();
                for lm in ln_re.captures_iter(&sm[2]) {
                    if let (Ok(nr), Ok(ci)) = (lm[1].parse::<u32>(), lm[2].parse::<u32>()) {
                        *lmap.entry(nr).or_insert(0) += ci;
                    }
                }
                for mf in matched {
                    let entry = hits.entry((*mf).clone()).or_default();
                    for (&nr, &ci) in &lmap {
                        *entry.entry(nr).or_insert(0) += ci;
                    }
                }
            }
        }
    }
    hits
}

fn parse_lcov(root: &Path, paths: &[PathBuf], target_files: &[String]) -> FxHashMap<String, FxHashMap<u32, u32>> {
    let target_set: FxHashSet<&str> = target_files.iter().map(|s| s.as_str()).collect();
    let mut hits: FxHashMap<String, FxHashMap<u32, u32>> = FxHashMap::default();

    let resolve_rel = |sf: &str| -> Option<String> {
        let clean = sf.trim().replace('\\', "/");
        if target_set.contains(clean.as_str()) {
            return Some(clean);
        }
        let rel = to_posix_rel(root, &root.join(&clean));
        if target_set.contains(rel.as_str()) {
            return Some(rel);
        }
        for &tf in &target_set {
            if clean.ends_with(&format!("/{tf}")) || tf.ends_with(&format!("/{clean}")) {
                return Some(tf.to_string());
            }
        }
        None
    };

    for p in paths {
        let Ok(raw) = fs::read_to_string(p) else { continue };
        let mut cur: Option<String> = None;
        for line in raw.lines() {
            if let Some(sf) = line.strip_prefix("SF:") {
                cur = resolve_rel(sf);
            } else if line == "end_of_record" {
                cur = None;
            } else if let (Some(cf), Some(da)) = (&cur, line.strip_prefix("DA:")) {
                if let Some((ln_s, cnt_s)) = da.split_once(',') {
                    if let (Ok(ln), Ok(cnt)) = (ln_s.parse::<u32>(), cnt_s.parse::<u32>()) {
                        *hits.entry(cf.clone()).or_default().entry(ln).or_insert(0) += cnt;
                    }
                }
            }
        }
    }
    hits
}

fn parse_istanbul(root: &Path, paths: &[PathBuf], target_files: &[String]) -> FxHashMap<String, FxHashMap<u32, u32>> {
    let target_set: FxHashSet<&str> = target_files.iter().map(|s| s.as_str()).collect();
    let mut hits: FxHashMap<String, FxHashMap<u32, u32>> = FxHashMap::default();
    for p in paths {
        let Ok(raw) = fs::read_to_string(p) else { continue };
        let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) else { continue };
        let Some(obj) = val.as_object() else { continue };
        for (abs_p, entry) in obj {
            let rel = to_posix_rel(root, Path::new(abs_p));
            let matched = if target_set.contains(rel.as_str()) {
                Some(rel)
            } else {
                target_set
                    .iter()
                    .find(|tf| abs_p.replace('\\', "/").ends_with(&format!("/{tf}")))
                    .map(|s| (*s).to_string())
            };
            let Some(mf) = matched else { continue };
            if let (Some(smap), Some(scounts)) = (
                entry.get("statementMap").and_then(|v| v.as_object()),
                entry.get("s").and_then(|v| v.as_object()),
            ) {
                let lmap = hits.entry(mf).or_default();
                for (sid, loc) in smap {
                    if let Some(ln) = loc.pointer("/start/line").and_then(|v| v.as_u64()) {
                        let cnt = scounts.get(sid).and_then(|v| v.as_u64()).unwrap_or(0) as u32;
                        *lmap.entry(ln as u32).or_insert(0) += cnt;
                    }
                }
            }
        }
    }
    hits
}

/// Strictly read-only runtime coverage overlay (never runs tests or modifies disk).
pub fn load_runtime_coverage_overlay(
    root: &Path,
    changed_prod_files: &[String],
    hunks: &[DiffHunk],
) -> RuntimeCoverageOverlay {
    let Some((source, paths)) = discover_reports(root) else {
        return RuntimeCoverageOverlay {
            available: false,
            source: None,
            report_paths: Vec::new(),
            stale: false,
            note: Some("No JaCoCo/LCOV/Istanbul coverage report found on disk (read-only check)".to_string()),
            changed_lines_covered: 0,
            changed_lines_uncovered: 0,
            changed_lines_coverage_pct: None,
            files: Vec::new(),
        };
    };

    let mtime_ms = |p: &Path| -> u128 {
        fs::metadata(p)
            .ok()
            .and_then(|m| m.modified().ok())
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_millis())
            .unwrap_or(0)
    };
    let oldest_report = paths.iter().map(|p| mtime_ms(p)).min().unwrap_or(0);
    let newest_file = changed_prod_files
        .iter()
        .map(|f| mtime_ms(&root.join(f)))
        .max()
        .unwrap_or(0);
    let stale = newest_file > oldest_report + 1000;

    let line_hits = match source {
        "jacoco" => parse_jacoco(&paths, changed_prod_files),
        "lcov" => parse_lcov(root, &paths, changed_prod_files),
        _ => parse_istanbul(root, &paths, changed_prod_files),
    };

    let mut changed_by_file: FxHashMap<&str, FxHashSet<u32>> = FxHashMap::default();
    for h in hunks {
        let s = changed_by_file.entry(h.file.as_str()).or_default();
        for ln in h.start_line..=h.end_line {
            s.insert(ln);
        }
    }

    let mut total_cov = 0usize;
    let mut total_uncov = 0usize;
    let mut files_out = Vec::new();

    for f in changed_prod_files {
        let Some(hmap) = line_hits.get(f) else { continue };
        if hmap.is_empty() { continue; }
        let file_cov_all = hmap.values().filter(|&&c| c > 0).count();
        let file_pct = ((file_cov_all as f64 / hmap.len() as f64) * 1000.0).round() / 10.0;

        let mut cov_changed = Vec::new();
        let mut uncov_changed = Vec::new();
        if let Some(cset) = changed_by_file.get(f.as_str()) {
            let mut sorted: Vec<u32> = cset.iter().copied().collect();
            sorted.sort();
            for ln in sorted {
                if let Some(&hit) = hmap.get(&ln) {
                    if hit > 0 { cov_changed.push(ln); } else { uncov_changed.push(ln); }
                }
            }
        } else {
            let mut entries: Vec<(u32, u32)> = hmap.iter().map(|(&k, &v)| (k, v)).collect();
            entries.sort_by_key(|x| x.0);
            for (ln, hit) in entries {
                if hit > 0 { cov_changed.push(ln); } else { uncov_changed.push(ln); }
            }
        }

        total_cov += cov_changed.len();
        total_uncov += uncov_changed.len();
        cov_changed.truncate(40);
        uncov_changed.truncate(40);
        files_out.push(FileCoverageSummary {
            file: f.clone(),
            covered_changed_lines: cov_changed,
            uncovered_changed_lines: uncov_changed,
            file_line_coverage_pct: Some(file_pct),
        });
    }

    let total_exec = total_cov + total_uncov;
    RuntimeCoverageOverlay {
        available: true,
        source: Some(source.to_string()),
        report_paths: paths.iter().map(|p| to_posix_rel(root, p)).collect(),
        stale,
        note: if stale {
            Some("Coverage report is older than one or more modified production files (stale)".to_string())
        } else {
            None
        },
        changed_lines_covered: total_cov,
        changed_lines_uncovered: total_uncov,
        changed_lines_coverage_pct: if total_exec > 0 {
            Some(((total_cov as f64 / total_exec as f64) * 1000.0).round() / 10.0)
        } else {
            None
        },
        files: files_out.into_iter().take(20).collect(),
    }
}
