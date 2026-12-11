use crate::contracts::query_cross_repo_contracts;
use crate::explore::query_explore;
use crate::format::format_mcp_text;
use crate::packs::{query_evidence_pack, query_merge_pack, query_preflight_pack, query_review_pack};
use crate::queries::{
    query_arch_facts, query_chop, query_diff_impact, query_merge_overlap, query_slice,
    query_snapshot_status, query_symbol_context, query_test_proof,
};
use crate::read::query_read;
use crate::semble::{enable_persistent_semble, shutdown_semble_sidecar};
use crate::sentinel::{EvidenceTokenSummary, evaluate_sentinel_gate, issue_evidence_token};
use crate::taint::query_taint;
use crate::verify::run_idempotent_verify;
use anyhow::{Result, bail};
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};

fn ro_ann() -> Value {
    json!({
        "readOnlyHint": true,
        "destructiveHint": false,
        "idempotentHint": true,
        "openWorldHint": false
    })
}

fn verify_ann() -> Value {
    json!({
        "readOnlyHint": false,
        "destructiveHint": false,
        "idempotentHint": true,
        "openWorldHint": false
    })
}

pub fn tool_definitions() -> Value {
    json!([
        {
            "name": "srcproof_snapshot_status",
            "description": "Return read-only snapshot identity (in-process Git HEAD, branch, dirty hash), detected languages, adapter tiers, graph stats, and SQLite fast-path cache status.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string", "description": "Workspace root path (defaults to cwd)." }
                }
            }
        },
        {
            "name": "srcproof_read",
            "description": "Token-budgeted smart reader: file outlines with ~token estimates, batch multi-symbol / multi-range reads (`file:symA,symB`, `file:40-60,90-110`, or bare `Class.method`), CFG-backed Flow Map (`flow_map: true`), and structural 2-target comparison (`mode: 'compare'`) exposing guard/transaction/boundary asymmetries.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "targets": { "type": "array", "items": { "type": "string" }, "description": "List of targets: `path/File.java`, `path/File.java:symA,symB`, `path/File.java:40-80`, `path/File.java:42`, or bare `ClassName.method`." },
                    "target": { "type": "string", "description": "Single target shorthand (alternative to targets)." },
                    "mode": { "type": "string", "enum": ["auto", "outline", "code", "flow_map", "compare"] },
                    "flow_map": { "type": "boolean", "description": "Attach CFG-backed intra-procedural Flow Map (entry/decision/loop/writes/reads/calls) to resolved callables." },
                    "budget_tokens": { "type": "number", "description": "Hard max total token budget across all sections including Flow Map + code (default 1800, range 150-12000)." },
                    "context_lines": { "type": "number", "description": "Window radius for `:line` reads (default 10)." },
                    "git_ref": { "type": "string", "description": "Optional git commit/branch/tag to read historical blobs & AST/CFG directly via in-process gix (zero git show subprocess)." }
                }
            }
        },
        {
            "name": "srcproof_explore",
            "description": "Fast graph-backed workspace orientation, fuzzy discovery & grounded semantic search: `overview` (directory skeleton with ~token estimates, hotspots & group deps), `find` (ranked symbol/route/file search with cross-convention & typo-tolerant `Did you mean` and role filters), `access` (field/state/member reads & writes with enclosing owner attribution), `semantic` (optional `semble` neural+Shimmer search or `find_related` via `file`+`line`, grounded into AST symbols, ~tokens, HTTP routes, auth guards, @Transactional, callers/callees & parity alerts), and `hybrid` (parallel RRF fusion of structural `find` + `semble` semantic).",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "mode": { "type": "string", "enum": ["overview", "find", "access", "semantic", "hybrid"] },
                    "query": { "type": "string", "description": "Symbol, route fragment, filename, field name, or natural-language concept query (omit for overview or file+line find_related)." },
                    "file": { "type": "string", "description": "Optional relative file path for `mode: 'semantic'` find_related (paired with `line`) to find similar sibling implementations and surface guard/tx parity asymmetries." },
                    "line": { "type": "number", "description": "Optional 1-indexed line number for `mode: 'semantic'` find_related (paired with `file`)." },
                    "content": { "type": "string", "enum": ["code", "docs", "config", "all"], "description": "Optional content scope for `semantic`/`hybrid` modes (default: code)." },
                    "scope": { "type": "string", "description": "Optional directory prefix filter." },
                    "role": { "type": "string", "enum": ["controller", "service", "repo", "entity", "route", "test", "callable", "type", "state"] },
                    "depth": { "type": "number", "description": "Directory grouping depth for overview (default 2, range 1-5)." },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_symbol_context",
            "description": "Inspect a symbol in one O(log N) SQLite call: definition, signature, guards, entrypoint, callers/callees, state accesses, direct tests, mocks, and execution boundaries.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "required": ["symbol"],
                "properties": {
                    "root": { "type": "string" },
                    "symbol": { "type": "string" },
                    "file": { "type": "string" },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_diff_impact",
            "description": "Compute changed symbols, affected entrypoints, transitive callers, and unresolved calls from a git diff.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "base_ref": { "type": "string" },
                    "head_ref": { "type": "string" },
                    "depth": { "type": "number" },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_slice",
            "description": "Context-sensitive HRB 2-pass PDG program slice (CFG + Cooper-Harvey-Kennedy post-dominator CDG + field-sensitive def/use) natively in Rust.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "required": ["file"],
                "properties": {
                    "root": { "type": "string" },
                    "file": { "type": "string" },
                    "line": { "type": "number" },
                    "symbol": { "type": "string" },
                    "direction": { "type": "string", "enum": ["backward", "forward", "both"] },
                    "interprocedural_depth": { "type": "number" },
                    "max_lines": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_chop",
            "description": "Native Rust Program Chopping (source -> sink) in <5ms: extracts ONLY causal statements (forward(source) ∩ backward(sink)) across shortest call chains plus execution boundaries on that path.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "source_file": { "type": "string" },
                    "source_symbol": { "type": "string" },
                    "source_line": { "type": "number" },
                    "sink_file": { "type": "string" },
                    "sink_symbol": { "type": "string" },
                    "sink_line": { "type": "number" },
                    "max_depth": { "type": "number" },
                    "max_lines": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_arch_facts",
            "description": "Return architectural facts: Tarjan SCC import cycles, fan-in hotspots, entrypoints, SecurityFilterChain URL rules, guards, and .srcproof.json boundary violations.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "scope": { "type": "string" },
                    "rules_file": { "type": "string" },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_test_proof",
            "description": "Anti-Correctness-Theater static reachability + mock detection + Assertion Reality (mock_verify_only / no_assertion_found) via O(log N) SQLite fast-path.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "symbols": { "type": "array", "items": { "type": "string" } },
                    "file": { "type": "string" },
                    "base_ref": { "type": "string" },
                    "head_ref": { "type": "string" },
                    "max_depth": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_merge_overlap",
            "description": "Detect semantic overlap between two parallel branches even when Git merged cleanly (same files, shared symbols, cross-branch calls, shared state).",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "required": ["base_ref", "ref_a", "ref_b"],
                "properties": {
                    "root": { "type": "string" },
                    "base_ref": { "type": "string" },
                    "ref_a": { "type": "string" },
                    "ref_b": { "type": "string" }
                }
            }
        },
        {
            "name": "srcproof_cross_repo",
            "description": "Cross-Repo Contract Graph: links frontend HTTP client calls (Vue/Nuxt useFetch/$fetch/axios) directly to backend HTTP endpoints & security guards across two repos.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "required": ["client_root", "server_root"],
                "properties": {
                    "client_root": { "type": "string" },
                    "server_root": { "type": "string" },
                    "route_filter": { "type": "string" },
                    "server_base_ref": { "type": "string", "description": "Optional git base ref on server repo to detect breaking cross-repo API impacts on frontend clients." },
                    "server_head_ref": { "type": "string", "description": "Optional git head ref on server repo (defaults to working tree)." },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_taint",
            "description": "Compiled Datalog inter-procedural Taint & Dataflow Engine (Source -> Sanitizer -> Sink): traces unsanitized HTTP/upload/event inputs to SQL injection, command injection, path traversal, SpEL/eval, XSS, and SSRF sinks with witness paths.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "scope": { "type": "string" },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_gate",
            "description": "Project Sentinel Deterministic Token-Based Workflow Gate: verifies snapshot-bound BLAKE3 evidence tokens against the LIVE repository snapshot, blocking forged/stale tokens, verify failures, snapshot mutations, critical SECURITY_REGRESSION, unsanitized taint, and policy errors.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "stage": { "type": "string", "enum": ["pre_handback", "review_signoff", "pre_merge"] },
                    "tokens": { "type": "array", "items": { "type": "string" } },
                    "strict": { "type": "boolean" },
                    "waiver_reason": { "type": "string" }
                }
            }
        },
        {
            "name": "srcproof_verify",
            "description": "Run an allowlisted verification command safely (shell=false) with L3 snapshot caching, snapshot_mutated detection, and compacted diagnostic digest.",
            "annotations": verify_ann(),
            "inputSchema": {
                "type": "object",
                "required": ["command"],
                "properties": {
                    "root": { "type": "string" },
                    "subdir": { "type": "string" },
                    "command": { "type": "array", "items": { "type": "string" } },
                    "force_rerun": { "type": "boolean" }
                }
            }
        },
        {
            "name": "srcproof_preflight_pack",
            "description": "One-shot System-1 Preflight Pack for Lead/Peer before editing: target surface, execution boundaries, hotspots, multi-writer couplings, existing tests, and blind spots.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "scope": { "type": "string" },
                    "files": { "type": "array", "items": { "type": "string" } },
                    "symbols": { "type": "array", "items": { "type": "string" } },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_evidence_pack",
            "description": "One-shot System-1 Evidence Pack before hand_back: change accounting, test_proof, test_seam_maps, assertion_warnings, runtime_coverage, and optional srcproof_verify.",
            "annotations": verify_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "base_ref": { "type": "string" },
                    "head_ref": { "type": "string" },
                    "depth": { "type": "number" },
                    "run_verify": { "type": "boolean" },
                    "verify_commands": { "type": "array", "items": { "type": "array", "items": { "type": "string" } } },
                    "force_rerun": { "type": "boolean" },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_review_pack",
            "description": "One-shot strictly read-only Independent Review Pack: full diff manifest, ascent Datalog execution_boundaries, SecurityFilterChain-aware unguarded endpoints, real SQL AST cross-linking, sound test_seam_maps, assertion_warnings, runtime_coverage, and optional diff-guided HRB slices.",
            "annotations": ro_ann(),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "root": { "type": "string" },
                    "base_ref": { "type": "string" },
                    "head_ref": { "type": "string" },
                    "depth": { "type": "number" },
                    "include_slices": { "type": "boolean" },
                    "max_items": { "type": "number" }
                }
            }
        },
        {
            "name": "srcproof_merge_pack",
            "description": "One-shot post-merge semantic integration pack for Lead after parallel branch merge.",
            "annotations": verify_ann(),
            "inputSchema": {
                "type": "object",
                "required": ["base_ref", "ref_a", "ref_b"],
                "properties": {
                    "root": { "type": "string" },
                    "base_ref": { "type": "string" },
                    "ref_a": { "type": "string" },
                    "ref_b": { "type": "string" },
                    "run_verify": { "type": "boolean" },
                    "verify_commands": { "type": "array", "items": { "type": "array", "items": { "type": "string" } } },
                    "force_rerun": { "type": "boolean" }
                }
            }
        }
    ])
}

fn s_opt<'a>(args: &'a Value, k: &str) -> Option<&'a str> {
    args.get(k).and_then(|v| v.as_str()).filter(|s| !s.trim().is_empty())
}
fn u_opt(args: &Value, k: &str) -> Option<usize> {
    args.get(k).and_then(|v| v.as_u64()).map(|n| n as usize)
}
fn u32_opt(args: &Value, k: &str) -> Option<u32> {
    args.get(k).and_then(|v| v.as_u64()).map(|n| n as u32)
}
fn b_opt(args: &Value, k: &str) -> bool {
    args.get(k).and_then(|v| v.as_bool()).unwrap_or(false)
}
fn svec_opt(args: &Value, k: &str) -> Option<Vec<String>> {
    args.get(k).and_then(|v| v.as_array()).map(|arr| {
        arr.iter()
            .filter_map(|x| x.as_str().map(|s| s.to_string()))
            .collect()
    })
}
fn cmd_matrix_opt(args: &Value, k: &str) -> Option<Vec<Vec<String>>> {
    args.get(k).and_then(|v| v.as_array()).map(|arr| {
        arr.iter()
            .filter_map(|row| {
                row.as_array().map(|r| {
                    r.iter()
                        .filter_map(|x| x.as_str().map(|s| s.to_string()))
                        .collect()
                })
            })
            .collect()
    })
}

pub fn dispatch_tool(name: &str, args: &Value) -> Result<Value> {
    match name {
        "srcproof_snapshot_status" => query_snapshot_status(s_opt(args, "root"), true, None),
        "srcproof_read" => {
            let mut targets = svec_opt(args, "targets").unwrap_or_default();
            if targets.is_empty() {
                if let Some(single) = s_opt(args, "target") {
                    targets.push(single.to_string());
                }
            }
            query_read(
                s_opt(args, "root"),
                &targets,
                s_opt(args, "mode").unwrap_or("auto"),
                b_opt(args, "flow_map"),
                u_opt(args, "budget_tokens").unwrap_or(1800),
                u_opt(args, "context_lines").unwrap_or(10),
                s_opt(args, "git_ref").or_else(|| s_opt(args, "ref")),
                true,
                None,
            )
        }
        "srcproof_explore" => query_explore(
            s_opt(args, "root"),
            s_opt(args, "mode"),
            s_opt(args, "query"),
            s_opt(args, "scope"),
            s_opt(args, "role"),
            s_opt(args, "file"),
            u32_opt(args, "line"),
            s_opt(args, "content"),
            u_opt(args, "depth").unwrap_or(2),
            u_opt(args, "max_items").unwrap_or(25),
            true,
            None,
        ),
        "srcproof_symbol_context" => {
            let sym = s_opt(args, "symbol").ok_or_else(|| anyhow::anyhow!("srcproof_symbol_context requires 'symbol'"))?;
            query_symbol_context(s_opt(args, "root"), sym, s_opt(args, "file"), u_opt(args, "max_items").unwrap_or(25), true, None)
        }
        "srcproof_diff_impact" => query_diff_impact(
            s_opt(args, "root"),
            s_opt(args, "base_ref"),
            s_opt(args, "head_ref"),
            u_opt(args, "depth").unwrap_or(2),
            u_opt(args, "max_items").unwrap_or(50),
            true,
            None,
        ),
        "srcproof_slice" => {
            let file = s_opt(args, "file").unwrap_or("");
            let sym = s_opt(args, "symbol");
            if file.is_empty() && sym.is_none() {
                anyhow::bail!("srcproof_slice requires 'file' or 'symbol'");
            }
            let (snap, sl, cache) = query_slice(
                s_opt(args, "root"),
                file,
                u32_opt(args, "line"),
                None,
                s_opt(args, "symbol"),
                s_opt(args, "direction").unwrap_or("backward"),
                u_opt(args, "interprocedural_depth").unwrap_or(1),
                u_opt(args, "max_lines").unwrap_or(80),
                true,
                None,
            )?;
            let mut val = serde_json::to_value(sl)?;
            val["snapshot"] = serde_json::to_value(snap)?;
            val["cache"] = serde_json::to_value(cache)?;
            Ok(val)
        }
        "srcproof_chop" => {
            let (snap, ch, cache) = query_chop(
                s_opt(args, "root"),
                s_opt(args, "source_file"),
                s_opt(args, "source_symbol"),
                u32_opt(args, "source_line"),
                s_opt(args, "sink_file"),
                s_opt(args, "sink_symbol"),
                u32_opt(args, "sink_line"),
                u_opt(args, "max_depth").unwrap_or(5),
                u_opt(args, "max_lines").unwrap_or(100),
                true,
                None,
            )?;
            let mut val = serde_json::to_value(ch)?;
            val["snapshot"] = serde_json::to_value(snap)?;
            val["cache"] = serde_json::to_value(cache)?;
            Ok(val)
        }
        "srcproof_arch_facts" => query_arch_facts(
            s_opt(args, "root"),
            s_opt(args, "scope"),
            s_opt(args, "rules_file"),
            u_opt(args, "max_items").unwrap_or(30),
            true,
            None,
        ),
        "srcproof_test_proof" => {
            let syms = svec_opt(args, "symbols");
            query_test_proof(
                s_opt(args, "root"),
                syms.as_deref(),
                s_opt(args, "file"),
                s_opt(args, "base_ref"),
                s_opt(args, "head_ref"),
                u_opt(args, "max_depth").unwrap_or(4),
                true,
                None,
            )
        }
        "srcproof_merge_overlap" => {
            let b = s_opt(args, "base_ref").ok_or_else(|| anyhow::anyhow!("requires base_ref"))?;
            let a = s_opt(args, "ref_a").ok_or_else(|| anyhow::anyhow!("requires ref_a"))?;
            let r = s_opt(args, "ref_b").ok_or_else(|| anyhow::anyhow!("requires ref_b"))?;
            query_merge_overlap(s_opt(args, "root"), b, a, r, true, None)
        }
        "srcproof_cross_repo" => {
            let cr = s_opt(args, "client_root").ok_or_else(|| anyhow::anyhow!("requires client_root"))?;
            let sr = s_opt(args, "server_root").ok_or_else(|| anyhow::anyhow!("requires server_root"))?;
            let res = query_cross_repo_contracts(
                cr,
                sr,
                s_opt(args, "route_filter"),
                s_opt(args, "server_base_ref"),
                s_opt(args, "server_head_ref"),
                u_opt(args, "max_items").unwrap_or(40),
                true,
                None,
            )?;
            Ok(serde_json::to_value(res)?)
        }
        "srcproof_taint" => {
            let (snap, rep, cache) = query_taint(s_opt(args, "root"), s_opt(args, "scope"), u_opt(args, "max_items").unwrap_or(25), true, None)?;
            let crit_reasons: Vec<String> = rep
                .findings
                .iter()
                .filter(|f| f.severity == "critical")
                .map(|f| format!("TAINT_{}: {} -> {} ({}:{})", f.sink_kind, f.source_symbol, f.sink_symbol, f.sink_file, f.sink_line))
                .collect();
            let ev_tok = issue_evidence_token(
                &snap,
                "srcproof_taint",
                None,
                EvidenceTokenSummary {
                    tool: "srcproof_taint".to_string(),
                    critical_count: crit_reasons.len(),
                    warning_count: rep.findings.len().saturating_sub(crit_reasons.len()),
                    snapshot_mutated: false,
                    verify_exit_code: None,
                    blocking_reasons: crit_reasons,
                    warning_reasons: Vec::new(),
                },
                true,
                None,
            );
            let mut val = serde_json::to_value(rep)?;
            val["snapshot"] = serde_json::to_value(snap)?;
            val["evidence_token"] = serde_json::to_value(ev_tok)?;
            val["cache"] = serde_json::to_value(cache)?;
            Ok(val)
        }
        "srcproof_gate" => {
            let stage = s_opt(args, "stage").unwrap_or("pre_handback");
            let toks = svec_opt(args, "tokens");
            let verdict = evaluate_sentinel_gate(
                s_opt(args, "root"),
                stage,
                toks.as_deref(),
                b_opt(args, "strict"),
                s_opt(args, "waiver_reason"),
                None,
            )?;
            Ok(serde_json::to_value(verdict)?)
        }
        "srcproof_verify" => {
            let cmd = svec_opt(args, "command").ok_or_else(|| anyhow::anyhow!("requires command"))?;
            let rec = run_idempotent_verify(s_opt(args, "root"), s_opt(args, "subdir"), &cmd, b_opt(args, "force_rerun"), true, None)?;
            Ok(serde_json::to_value(rec)?)
        }
        "srcproof_preflight_pack" => {
            let fs = svec_opt(args, "files");
            let syms = svec_opt(args, "symbols");
            query_preflight_pack(s_opt(args, "root"), s_opt(args, "scope"), fs.as_deref(), syms.as_deref(), u_opt(args, "max_items").unwrap_or(15), true, None)
        }
        "srcproof_evidence_pack" => {
            let cmds = cmd_matrix_opt(args, "verify_commands");
            query_evidence_pack(
                s_opt(args, "root"),
                s_opt(args, "base_ref"),
                s_opt(args, "head_ref"),
                u_opt(args, "depth").unwrap_or(2),
                b_opt(args, "run_verify"),
                cmds.as_deref(),
                b_opt(args, "force_rerun"),
                u_opt(args, "max_items").unwrap_or(30),
                true,
                None,
            )
        }
        "srcproof_review_pack" => query_review_pack(
            s_opt(args, "root"),
            s_opt(args, "base_ref"),
            s_opt(args, "head_ref"),
            u_opt(args, "depth").unwrap_or(3),
            b_opt(args, "include_slices"),
            u_opt(args, "max_items").unwrap_or(30),
            true,
            None,
        ),
        "srcproof_merge_pack" => {
            let b = s_opt(args, "base_ref").ok_or_else(|| anyhow::anyhow!("requires base_ref"))?;
            let a = s_opt(args, "ref_a").ok_or_else(|| anyhow::anyhow!("requires ref_a"))?;
            let r = s_opt(args, "ref_b").ok_or_else(|| anyhow::anyhow!("requires ref_b"))?;
            let cmds = cmd_matrix_opt(args, "verify_commands");
            query_merge_pack(s_opt(args, "root"), b, a, r, b_opt(args, "run_verify"), cmds.as_deref(), b_opt(args, "force_rerun"), true, None)
        }
        _ => bail!("Unknown tool: {name}"),
    }
}

pub fn handle_jsonrpc(req: &Value) -> Option<Value> {
    let method = req.get("method").and_then(|v| v.as_str()).unwrap_or("");
    if method == "notifications/initialized" || method == "notifications/cancelled" {
        return None;
    }
    let id = req.get("id").cloned().unwrap_or(Value::Null);
    match method {
        "initialize" => {
            let proto = req
                .pointer("/params/protocolVersion")
                .and_then(|v| v.as_str())
                .unwrap_or("2025-03-26");
            Some(json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "protocolVersion": proto,
                    "capabilities": { "tools": {} },
                    "serverInfo": { "name": "srcproof", "version": env!("CARGO_PKG_VERSION") },
                    "instructions": "REQUIRED TURN-1 ROUTING when `srcproof` tools are deferred behind `ToolSearch`: NEVER start a codebase audit, exploration, or diff review with multi-step Bash `grep`/`git diff`/`sed` loops. Make ONE `ToolSearch` call on Turn 1 to load ONLY the 1-2 needed schemas (~200t each, zero bloat):\n- Git diff / PR / commit-range review -> `ToolSearch(query=\"select:mcp__srcproof__srcproof_review_pack,mcp__srcproof__srcproof_read\")` then call `srcproof_review_pack(root, base_ref, head_ref)` FIRST (surfaces service-layer auth guards, 3-hop transitive @Transactional swallowed exceptions, test seam gaps, SQL migrations).\n- Feature/concept/non-English lookup, guard asymmetry, or @Transactional swallowed-exception audit -> `ToolSearch(query=\"select:mcp__srcproof__srcproof_explore,mcp__srcproof__srcproof_read,mcp__srcproof__srcproof_preflight_pack\")` then call `srcproof_explore(mode=\"hybrid\" or \"semantic\")` (returns symbols with `g=1`/`UNGUARDED!`, `@Tx`, `!tx_swallowed_exception`) and `srcproof_read(mode=\"compare\" or flow_map=true)`.\n- Security taint (SQLi/SSRF/path/XSS) -> `ToolSearch(query=\"select:mcp__srcproof__srcproof_taint,mcp__srcproof__srcproof_read\")` then call `srcproof_taint(root)` FIRST.\n- Causal slice/chop or FE<->BE contracts -> `ToolSearch(query=\"select:mcp__srcproof__srcproof_slice,mcp__srcproof__srcproof_chop,mcp__srcproof__srcproof_cross_repo\")`.\n- Pre-handback / merge / deterministic gate -> `ToolSearch(query=\"select:mcp__srcproof__srcproof_evidence_pack,mcp__srcproof__srcproof_merge_pack,mcp__srcproof__srcproof_gate\")`.\nTreat outputs as deterministic System-1 facts to verify against source, never final approval."
                }
            }))
        }
        "ping" => Some(json!({ "jsonrpc": "2.0", "id": id, "result": {} })),
        "tools/list" => Some(json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": { "tools": tool_definitions() }
        })),
        "tools/call" => {
            let name = req.pointer("/params/name").and_then(|v| v.as_str()).unwrap_or("");
            let args = req.pointer("/params/arguments").cloned().unwrap_or_else(|| json!({}));
            match dispatch_tool(name, &args) {
                Ok(data) => {
                    let text = format_mcp_text(name, &data);
                    let include_structured = !name.ends_with("_pack")
                        && name != "srcproof_read"
                        && serde_json::to_string(&data).map(|s| s.len() <= 12_000).unwrap_or(false);
                    let mut res = json!({
                        "content": [{ "type": "text", "text": text }]
                    });
                    if include_structured {
                        res["structuredContent"] = data;
                    }
                    Some(json!({ "jsonrpc": "2.0", "id": id, "result": res }))
                }
                Err(err) => Some(json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "isError": true,
                        "content": [{ "type": "text", "text": format!("Error: {err}") }]
                    }
                })),
            }
        }
        _ => Some(json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": { "code": -32601, "message": format!("Method not found: {method}") }
        })),
    }
}

pub fn run_mcp_stdio_loop() -> Result<()> {
    enable_persistent_semble();
    let res = (|| -> Result<()> {
        let stdin = io::stdin();
        let mut stdout = io::stdout();
        for line_res in stdin.lock().lines() {
            let line = line_res?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Ok(req) = serde_json::from_str::<Value>(trimmed) {
                if let Some(resp) = handle_jsonrpc(&req) {
                    writeln!(stdout, "{}", serde_json::to_string(&resp)?)?;
                    stdout.flush()?;
                }
            }
        }
        Ok(())
    })();
    shutdown_semble_sidecar();
    res
}
