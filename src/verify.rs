use crate::cache::SrcproofCache;
use crate::snapshot::{assert_inside_root, inspect_snapshot, resolve_root};
use crate::types::{ProjectGraph, SnapshotInfo};
use anyhow::{Result, bail};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::OnceLock;
use std::time::Instant;

const ALLOWED_BINS: &[&str] = &[
    "npm", "npx", "pnpm", "yarn", "bun", "node", "vitest", "jest", "tsc", "eslint", "biome",
    "mvn", "./mvnw", "gradle", "./gradlew", "pytest", "python", "python3", "ruff", "mypy",
    "go", "cargo", "rustc", "dotnet", "php", "phpunit", "bundle", "rspec", "ctest",
];

const BLOCKED_SUBCOMMANDS: &[&str] = &["rm", "sh", "bash", "zsh", "curl", "wget", "eval"];

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifyDigest {
    pub runner_detected: String,
    pub passed: Option<u32>,
    pub failed: Option<u32>,
    pub skipped: Option<u32>,
    pub failing_cases: Vec<String>,
    pub diagnostics: Vec<String>,
    pub tail_excerpt: Vec<String>,
    pub raw_chars: usize,
    pub omitted_chars: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifyReceipt {
    pub status: String, // "passed" | "failed" | "timed_out"
    pub exit_code: i32,
    pub duration_ms: u64,
    pub cached: bool,
    pub command: Vec<String>,
    pub cwd: String,
    pub snapshot_before: SnapshotInfo,
    pub snapshot_after: SnapshotInfo,
    pub snapshot_mutated: bool,
    pub digest: VerifyDigest,
    pub raw_log_path: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_token: Option<crate::sentinel::EvidenceReceipt>,
}

pub fn compact_verification_output(raw: &str) -> VerifyDigest {
    let raw_chars = raw.len();
    let lines: Vec<&str> = raw.lines().collect();
    let mut failing_cases: Vec<String> = Vec::new();
    let mut diagnostics: Vec<String> = Vec::new();
    let mut passed = None;
    let mut failed = None;
    let mut skipped = None;
    let mut runner = "generic";

    static MVN_RE: OnceLock<Regex> = OnceLock::new();
    static CARGO_RE: OnceLock<Regex> = OnceLock::new();
    static NODE_PASS_RE: OnceLock<Regex> = OnceLock::new();
    static NODE_FAIL_RE: OnceLock<Regex> = OnceLock::new();

    let mvn_re = MVN_RE.get_or_init(|| {
        Regex::new(r"Tests run:\s*(\d+),\s*Failures:\s*(\d+),\s*Errors:\s*(\d+),\s*Skipped:\s*(\d+)").unwrap()
    });
    let cargo_re = CARGO_RE.get_or_init(|| {
        Regex::new(r"test result:\s*\w+\.\s*(\d+)\s*passed;\s*(\d+)\s*failed;\s*(\d+)\s*ignored").unwrap()
    });
    let np_re = NODE_PASS_RE.get_or_init(|| Regex::new(r"(?i)(?:ℹ\s*)?pass\s+(\d+)").unwrap());
    let nf_re = NODE_FAIL_RE.get_or_init(|| Regex::new(r"(?i)(?:ℹ\s*)?fail\s+(\d+)").unwrap());

    for l in &lines {
        let t = l.trim();
        if t.is_empty() || t.starts_with("[INFO] Downloading") || t.starts_with("[INFO] Downloaded") {
            continue;
        }
        if let Some(c) = mvn_re.captures(t) {
            runner = "maven-junit";
            let run: u32 = c[1].parse().unwrap_or(0);
            let f: u32 = c[2].parse().unwrap_or(0);
            let e: u32 = c[3].parse().unwrap_or(0);
            let s: u32 = c[4].parse().unwrap_or(0);
            failed = Some(f + e);
            skipped = Some(s);
            passed = Some(run.saturating_sub(f + e + s));
        } else if let Some(c) = cargo_re.captures(t) {
            runner = "cargo-test";
            passed = c[1].parse().ok();
            failed = c[2].parse().ok();
            skipped = c[3].parse().ok();
        } else if let Some(c) = np_re.captures(t) {
            if runner == "generic" { runner = "node-test"; }
            passed = c[1].parse().ok();
        } else if let Some(c) = nf_re.captures(t) {
            failed = c[1].parse().ok();
        }

        if t.contains("FAIL ") || t.starts_with("✖ ") || t.contains("FAILED") || t.contains("<<< FAILURE") || t.contains("<<< ERROR") {
            if failing_cases.len() < 15 {
                failing_cases.push(t.chars().take(180).collect());
            }
        }
        if t.contains("error TS") || t.starts_with("error[E") || t.starts_with("[ERROR]") || t.contains("AssertionError") {
            if diagnostics.len() < 15 {
                diagnostics.push(t.chars().take(180).collect());
            }
        }
    }

    let tail_excerpt: Vec<String> = lines
        .iter()
        .rev()
        .filter(|l| !l.trim().is_empty())
        .take(10)
        .map(|l| l.chars().take(180).collect())
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();

    let kept_chars: usize = failing_cases.iter().map(|s| s.len()).sum::<usize>()
        + diagnostics.iter().map(|s| s.len()).sum::<usize>()
        + tail_excerpt.iter().map(|s| s.len()).sum::<usize>();

    VerifyDigest {
        runner_detected: runner.to_string(),
        passed,
        failed,
        skipped,
        failing_cases,
        diagnostics,
        tail_excerpt,
        raw_chars,
        omitted_chars: raw_chars.saturating_sub(kept_chars),
    }
}

pub fn run_idempotent_verify(
    root_opt: Option<&str>,
    subdir: Option<&str>,
    command: &[String],
    force_rerun: bool,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<VerifyReceipt> {
    if command.is_empty() {
        bail!("srcproof_verify requires a non-empty command array");
    }
    let bin = command[0].as_str();
    let bin_base = Path::new(bin)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(bin);
    if !ALLOWED_BINS.contains(&bin) && !ALLOWED_BINS.contains(&bin_base) {
        bail!("Blocked binary `{bin}`: not in srcproof_verify allowlist (shells & unsafe binaries are blocked)");
    }
    if command.iter().skip(1).any(|a| BLOCKED_SUBCOMMANDS.contains(&a.as_str())) {
        bail!("Blocked unsafe argument in srcproof_verify command");
    }

    let root = resolve_root(root_opt)?;
    let cwd = match subdir {
        Some(sd) if !sd.trim().is_empty() => assert_inside_root(&root, sd)?,
        _ => root.clone(),
    };
    let snap_before = inspect_snapshot(&root);
    let receipt_key = format!(
        "verify|{}|{}|{}|{}|{}",
        snap_before.root,
        snap_before.head_sha.as_deref().unwrap_or("non-git"),
        snap_before.dirty_hash,
        cwd.to_string_lossy(),
        serde_json::to_string(command)?
    );
    let key_hash = blake3::hash(receipt_key.as_bytes()).to_hex()[..24].to_string();

    if use_cache && !force_rerun {
        if let Ok(store) = SrcproofCache::open(cache_path) {
            if let Some(json) = store.get_verify_receipt(&key_hash) {
                if let Ok(mut cached_rec) = serde_json::from_str::<VerifyReceipt>(&json) {
                    cached_rec.cached = true;
                    return Ok(cached_rec);
                }
            }
        }
    }

    let t0 = Instant::now();
    // Safe shell=false execution!
    let output = Command::new(bin)
        .args(&command[1..])
        .current_dir(&cwd)
        .output()?;
    let duration_ms = t0.elapsed().as_millis() as u64;
    let exit_code = output.status.code().unwrap_or(-1);
    let mut combined = String::from_utf8_lossy(&output.stdout).to_string();
    if !output.stderr.is_empty() {
        combined.push('\n');
        combined.push_str(&String::from_utf8_lossy(&output.stderr));
    }

    let log_dir = std::env::temp_dir().join("srcproof-verify-logs");
    let _ = fs::create_dir_all(&log_dir);
    let log_path = log_dir.join(format!("verify-{key_hash}.log"));
    let _ = fs::write(&log_path, &combined);

    let snap_after = inspect_snapshot(&root);
    let snapshot_mutated = snap_before.dirty_hash != snap_after.dirty_hash
        || snap_before.head_sha != snap_after.head_sha;

    let mut receipt = VerifyReceipt {
        status: if exit_code == 0 { "passed" } else { "failed" }.to_string(),
        exit_code,
        duration_ms,
        cached: false,
        command: command.to_vec(),
        cwd: cwd.to_string_lossy().to_string(),
        snapshot_before: snap_before,
        snapshot_after: snap_after.clone(),
        snapshot_mutated,
        digest: compact_verification_output(&combined),
        raw_log_path: log_path.to_string_lossy().to_string(),
        evidence_token: None,
    };

    // Issue deterministic Sentinel Evidence Token bound to `snap_after`!
    let ev_tok = crate::sentinel::issue_evidence_token(
        &snap_after,
        "srcproof_verify",
        None,
        crate::sentinel::EvidenceTokenSummary {
            tool: "srcproof_verify".to_string(),
            critical_count: if exit_code != 0 || snapshot_mutated { 1 } else { 0 },
            warning_count: 0,
            snapshot_mutated,
            verify_exit_code: Some(exit_code),
            blocking_reasons: Vec::new(),
            warning_reasons: Vec::new(),
        },
        use_cache,
        cache_path,
    );
    receipt.evidence_token = ev_tok;

    // Refuse to cache if command mutated the working tree!
    if use_cache && !snapshot_mutated {
        if let Ok(store) = SrcproofCache::open(cache_path) {
            if let Ok(j) = serde_json::to_string(&receipt) {
                let _ = store.set_verify_receipt(&key_hash, &j);
            }
        }
    }
    Ok(receipt)
}

pub fn build_targeted_test_commands(root: &Path, graph: &ProjectGraph, test_files: &[String]) -> Vec<Vec<String>> {
    let mut cmds = Vec::new();
    let has_java = test_files.iter().any(|f| f.ends_with(".java"));
    let has_ts = test_files
        .iter()
        .any(|f| f.ends_with(".ts") || f.ends_with(".tsx") || f.ends_with(".js") || f.ends_with(".vue"));
    let has_rs = test_files.iter().any(|f| f.ends_with(".rs"));

    if has_java {
        let names: Vec<String> = test_files
            .iter()
            .filter(|f| f.ends_with(".java"))
            .filter_map(|f| Path::new(f).file_stem().and_then(|s| s.to_str()).map(|s| s.to_string()))
            .take(6)
            .collect();
        if !names.is_empty() {
            let mvn = if root.join("mvnw").is_file() { "./mvnw" } else { "mvn" };
            cmds.push(vec![mvn.to_string(), "-q".to_string(), "test".to_string(), format!("-Dtest={}", names.join(","))]);
        }
    }
    if has_ts {
        let ts_files: Vec<String> = test_files
            .iter()
            .filter(|f| f.ends_with(".ts") || f.ends_with(".tsx") || f.ends_with(".js"))
            .take(6)
            .cloned()
            .collect();
        if !ts_files.is_empty() {
            let mut cmd = vec!["npx".to_string(), "vitest".to_string(), "run".to_string()];
            cmd.extend(ts_files);
            cmds.push(cmd);
        }
    }
    if has_rs {
        cmds.push(vec!["cargo".to_string(), "test".to_string()]);
    }
    let _ = graph;
    cmds
}
