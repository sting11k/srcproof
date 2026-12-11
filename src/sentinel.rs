use crate::cache::SrcproofCache;
use crate::snapshot::{inspect_snapshot, resolve_root};
use crate::types::SnapshotInfo;
use anyhow::Result;
use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvidenceTokenSummary {
    pub tool: String,
    pub critical_count: usize,
    pub warning_count: usize,
    pub snapshot_mutated: bool,
    pub verify_exit_code: Option<i32>,
    pub blocking_reasons: Vec<String>,
    pub warning_reasons: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EvidenceReceipt {
    pub token_id: String,
    pub tool: String,
    pub snapshot_key: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parent_token: Option<String>,
    pub critical_count: usize,
    pub warning_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedTokenInfo {
    pub token_id: String,
    pub tool: String,
    pub status: String, // "VALID" | "STALE_SNAPSHOT_DRIFT" | "UNKNOWN_OR_FORGED" | "WRONG_REPO"
    pub critical_count: usize,
    pub warning_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SentinelGateVerdict {
    pub verdict: String, // "PASS" | "PASS_WITH_WARNINGS" | "WAIVED_PASS" | "BLOCK"
    pub stage: String,
    pub strict: bool,
    pub snapshot: SnapshotInfo,
    pub token_mode: String, // "explicit_chain" | "snapshot_auto_lookup"
    pub verified_tokens: Vec<VerifiedTokenInfo>,
    pub blockers: Vec<String>,
    pub warnings: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub waiver_reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gate_token: Option<String>,
}

fn snapshot_key_of(snap: &SnapshotInfo) -> String {
    format!(
        "{}|{}|{}",
        snap.root,
        snap.head_sha.as_deref().unwrap_or("non-git"),
        snap.dirty_hash
    )
}

fn compute_token_id(prefix: &str, snap: &SnapshotInfo, tool: &str, parent: Option<&str>, summary_json: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(prefix.as_bytes());
    hasher.update(b"|");
    hasher.update(snapshot_key_of(snap).as_bytes());
    hasher.update(b"|");
    hasher.update(tool.as_bytes());
    hasher.update(b"|");
    hasher.update(parent.unwrap_or("").as_bytes());
    hasher.update(b"|");
    hasher.update(summary_json.as_bytes());
    format!("{prefix}_{}", &hasher.finalize().to_hex()[..16])
}

/// Issues and persists an idempotent, snapshot-bound BLAKE3 Evidence Token in SQLite.
/// Re-running the same System-1 tool on the same unchanged snapshot produces the exact same token ID;
/// editing any file changes `dirty_hash`, invalidating old tokens at `srcproof_gate`!
pub fn issue_evidence_token(
    snap: &SnapshotInfo,
    tool: &str,
    parent_token: Option<&str>,
    summary: EvidenceTokenSummary,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Option<EvidenceReceipt> {
    if !use_cache {
        return None;
    }
    let summary_json = serde_json::to_string(&summary).ok()?;
    let token_id = compute_token_id("spt", snap, tool, parent_token, &summary_json);
    let store = SrcproofCache::open(cache_path).ok()?;
    let _ = store.put_evidence_token(
        &token_id,
        &snap.root,
        snap.head_sha.as_deref(),
        &snap.dirty_hash,
        tool,
        parent_token,
        &summary_json,
    );
    Some(EvidenceReceipt {
        token_id,
        tool: tool.to_string(),
        snapshot_key: snapshot_key_of(snap),
        parent_token: parent_token.map(|s| s.to_string()),
        critical_count: summary.critical_count,
        warning_count: summary.warning_count,
    })
}

/// Deterministic Project Sentinel Gate (`srcproof_gate`):
/// Verifies cryptographic snapshot-bound evidence tokens against the LIVE repository snapshot,
/// blocking forged tokens, stale tokens (code modified after verification), failed checks,
/// snapshot mutations, critical security regressions, unsanitized critical taint, and policy errors!
pub fn evaluate_sentinel_gate(
    root_opt: Option<&str>,
    stage: &str,
    submitted_tokens: Option<&[String]>,
    strict: bool,
    waiver_reason: Option<&str>,
    cache_path: Option<&Path>,
) -> Result<SentinelGateVerdict> {
    let root = resolve_root(root_opt)?;
    let snap = inspect_snapshot(&root);
    let store = SrcproofCache::open(cache_path)?;

    let mut verified_tokens: Vec<VerifiedTokenInfo> = Vec::new();
    let mut blockers: Vec<String> = Vec::new();
    let mut warnings: Vec<String> = Vec::new();
    let mut valid_tools: FxHashSet<String> = FxHashSet::default();
    let mut valid_ids: Vec<String> = Vec::new();
    let mut critical_blockers: Vec<String> = Vec::new();

    let (token_mode, records): (&str, Vec<(String, Option<(String, Option<String>, String, String, Option<String>, String)>)>) =
        match submitted_tokens {
            Some(list) if !list.is_empty() => (
                "explicit_chain",
                list.iter()
                    .map(|tid| (tid.clone(), store.get_evidence_token(tid)))
                    .collect(),
            ),
            _ => {
                let live_rows = store.list_snapshot_evidence_tokens(
                    &snap.root,
                    snap.head_sha.as_deref(),
                    &snap.dirty_hash,
                );
                (
                    "snapshot_auto_lookup",
                    live_rows
                        .into_iter()
                        .map(|(tid, tool, parent, sjson)| {
                            (
                                tid,
                                Some((
                                    snap.root.clone(),
                                    snap.head_sha.clone(),
                                    snap.dirty_hash.clone(),
                                    tool,
                                    parent,
                                    sjson,
                                )),
                            )
                        })
                        .collect(),
                )
            }
        };

    for (tid, rec_opt) in records {
        let Some((t_root, t_head, t_dirty, t_tool, _parent, sjson)) = rec_opt else {
            blockers.push(format!("FORGED_OR_UNKNOWN_TOKEN: `{tid}` was not issued by srcproof SQLite ledger"));
            verified_tokens.push(VerifiedTokenInfo {
                token_id: tid,
                tool: "unknown".to_string(),
                status: "UNKNOWN_OR_FORGED".to_string(),
                critical_count: 0,
                warning_count: 0,
            });
            continue;
        };

        if t_root != snap.root {
            blockers.push(format!(
                "WRONG_REPO_TOKEN: `{tid}` ({t_tool}) belongs to `{t_root}`, not `{}`",
                snap.root
            ));
            verified_tokens.push(VerifiedTokenInfo {
                token_id: tid,
                tool: t_tool,
                status: "WRONG_REPO".to_string(),
                critical_count: 0,
                warning_count: 0,
            });
            continue;
        }

        if t_head != snap.head_sha || t_dirty != snap.dirty_hash {
            blockers.push(format!(
                "STALE_TOKEN_SNAPSHOT_DRIFT: `{tid}` ({t_tool}) was issued for head={:?} dirty={} but live repo is head={:?} dirty={} — re-run {t_tool} on current snapshot!",
                t_head, t_dirty, snap.head_sha, snap.dirty_hash
            ));
            verified_tokens.push(VerifiedTokenInfo {
                token_id: tid,
                tool: t_tool,
                status: "STALE_SNAPSHOT_DRIFT".to_string(),
                critical_count: 0,
                warning_count: 0,
            });
            continue;
        }

        let summary: EvidenceTokenSummary = serde_json::from_str(&sjson).unwrap_or(EvidenceTokenSummary {
            tool: t_tool.clone(),
            critical_count: 0,
            warning_count: 0,
            snapshot_mutated: false,
            verify_exit_code: None,
            blocking_reasons: Vec::new(),
            warning_reasons: Vec::new(),
        });

        valid_tools.insert(t_tool.clone());
        valid_ids.push(tid.clone());
        verified_tokens.push(VerifiedTokenInfo {
            token_id: tid.clone(),
            tool: t_tool.clone(),
            status: "VALID".to_string(),
            critical_count: summary.critical_count,
            warning_count: summary.warning_count,
        });

        if summary.snapshot_mutated {
            blockers.push(format!("SNAPSHOT_MUTATED_DURING_VERIFY: `{tid}` ({t_tool}) mutated repository files during execution"));
        }
        if let Some(ec) = summary.verify_exit_code {
            if ec != 0 {
                blockers.push(format!("VERIFICATION_FAILED: `{tid}` ({t_tool}) exited with non-zero code {ec}"));
            }
        }
        for br in summary.blocking_reasons {
            critical_blockers.push(format!("[{t_tool}:{tid}] {br}"));
        }
        for wr in summary.warning_reasons {
            warnings.push(format!("[{t_tool}:{tid}] {wr}"));
        }
    }

    // Stage completeness enforcement (cannot skip required System-1 stages!)
    let has_impl_evidence = valid_tools.contains("srcproof_evidence_pack") || valid_tools.contains("srcproof_verify");
    let has_review = valid_tools.contains("srcproof_review_pack");
    let has_merge = valid_tools.contains("srcproof_merge_pack");
    match stage {
        "pre_handback" => {
            if !has_impl_evidence {
                blockers.push("MISSING_STAGE_TOKEN: `pre_handback` requires a valid live-snapshot `srcproof_evidence_pack` or `srcproof_verify` token".to_string());
            }
        }
        "review_signoff" => {
            if !has_review {
                blockers.push("MISSING_STAGE_TOKEN: `review_signoff` requires a valid live-snapshot `srcproof_review_pack` token".to_string());
            }
        }
        "pre_merge" => {
            if !has_impl_evidence {
                blockers.push("MISSING_STAGE_TOKEN: `pre_merge` requires a valid `srcproof_evidence_pack` or `srcproof_verify` token".to_string());
            }
            if !has_review && !has_merge {
                blockers.push("MISSING_STAGE_TOKEN: `pre_merge` requires a valid `srcproof_review_pack` or `srcproof_merge_pack` token".to_string());
            }
        }
        _ => {
            if valid_ids.is_empty() {
                blockers.push(format!("MISSING_STAGE_TOKEN: no valid live-snapshot evidence tokens found for stage `{stage}`"));
            }
        }
    }

    // Hard blockers (forged/stale/missing/verify-fail/mutated) can NEVER be waived;
    // static critical findings CAN be explicitly waived with a recorded non-empty waiver_reason.
    let waiver_clean = waiver_reason.map(|s| s.trim()).filter(|s| !s.is_empty());
    let mut waived_critical = false;
    if !critical_blockers.is_empty() {
        if waiver_clean.is_some() && blockers.is_empty() {
            waived_critical = true;
            for cb in critical_blockers {
                warnings.push(format!("WAIVED_CRITICAL: {cb}"));
            }
        } else {
            blockers.extend(critical_blockers);
        }
    }

    if strict && !warnings.is_empty() && blockers.is_empty() && !waived_critical {
        blockers.push(format!(
            "STRICT_MODE_WARNINGS: {} unresolved warning(s) block strict gate",
            warnings.len()
        ));
    }

    let verdict = if !blockers.is_empty() {
        "BLOCK"
    } else if waived_critical {
        "WAIVED_PASS"
    } else if !warnings.is_empty() {
        "PASS_WITH_WARNINGS"
    } else {
        "PASS"
    };

    let gate_token = if verdict != "BLOCK" {
        let chain = valid_ids.join(",");
        let summary_str = format!("{stage}|{verdict}|{chain}|{}", waiver_clean.unwrap_or(""));
        let gtid = compute_token_id("spg", &snap, &format!("srcproof_gate:{stage}"), Some(&chain), &summary_str);
        let _ = store.put_evidence_token(
            &gtid,
            &snap.root,
            snap.head_sha.as_deref(),
            &snap.dirty_hash,
            &format!("srcproof_gate:{stage}"),
            Some(&chain),
            &serde_json::to_string(&EvidenceTokenSummary {
                tool: format!("srcproof_gate:{stage}"),
                critical_count: 0,
                warning_count: warnings.len(),
                snapshot_mutated: false,
                verify_exit_code: Some(0),
                blocking_reasons: Vec::new(),
                warning_reasons: warnings.clone(),
            })
            .unwrap_or_default(),
        );
        Some(gtid)
    } else {
        None
    };

    Ok(SentinelGateVerdict {
        verdict: verdict.to_string(),
        stage: stage.to_string(),
        strict,
        snapshot: snap,
        token_mode: token_mode.to_string(),
        verified_tokens,
        blockers,
        warnings,
        waiver_reason: waiver_clean.map(|s| s.to_string()),
        gate_token,
    })
}
