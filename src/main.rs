mod cache;
mod contracts;
mod coverage;
mod datalog;
mod explore;
mod format;
mod lang;
mod mcp;
mod packs;
mod pdg;
mod policy;
mod queries;
mod read;
mod semantic_diff;
mod semble;
mod sentinel;
mod snapshot;
mod sql;
mod taint;
mod types;
mod verify;

#[cfg(not(windows))]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(unix)]
fn reset_sigpipe() {
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
    }
}

#[cfg(not(unix))]
fn reset_sigpipe() {}

use crate::format::format_mcp_text;
use crate::mcp::{dispatch_tool, run_mcp_stdio_loop};
use crate::read::split_target_list;
use serde_json::{Map, Value, json};
use std::env;
use std::process;

const USAGE: &str = r#"srcproof (v0.1.0) — Agent-Native Smart Read, Program Slicing, Architectural Fact Engine & Sentinel Gate

Modes:
  srcproof mcp                     Run MCP 2025-03-26 JSON-RPC stdio server (18 tools)
  srcproof <command> [flags...]    Run a single CLI query

Commands:
  status          --root <dir>
  read            --root <dir> --targets <f[:sym|range],...> [--mode auto|outline|code|flow_map|compare] [--flow-map] [--budget-tokens <n>] [--context-lines <n>] [--git-ref <ref>]
  explore         --root <dir> [--mode overview|find|access|semantic|hybrid] [--query <q>] [--file <rel> --line <n>] [--content code|docs|config|all] [--scope <dir>] [--role <r>] [--depth <n>] [--max-items <n>]
  symbol-context  --root <dir> --symbol <name> [--file <rel>] [--max-items <n>]
  diff-impact     --root <dir> [--base-ref <r>] [--head-ref <r>] [--depth <n>]
  slice           --root <dir> --file <rel> [--line <n>] [--symbol <name>] [--direction backward|forward|both] [--depth <0-3>]
  chop            --root <dir> [--source-file <f>] [--source-symbol <s>] [--source-line <n>] [--sink-file <f>] [--sink-symbol <s>] [--sink-line <n>] [--max-depth <n>]
  arch-facts      --root <dir> [--scope <prefix>] [--rules-file <path>]
  test-proof      --root <dir> [--file <rel>] [--symbol <name>] [--base-ref <r>] [--head-ref <r>]
  merge-overlap   --root <dir> --base-ref <r> --ref-a <r> --ref-b <r>
  cross-repo      --client-root <dir> --server-root <dir> [--route-filter <str>] [--server-base-ref <r>] [--server-head-ref <r>]
  taint           --root <dir> [--scope <prefix>] [--max-items <n>]
  gate            --root <dir> [--stage pre_handback|review_signoff|pre_merge] [--tokens spt_a,spt_b] [--strict] [--waiver-reason <msg>]
  verify          --root <dir> [--force-rerun] -- <bin> [args...]
  preflight-pack  --root <dir> [--scope <p>] [--files a,b] [--symbols s1,s2]
  evidence-pack   --root <dir> [--base-ref <r>] [--head-ref <r>] [--run-verify]
  review-pack     --root <dir> [--base-ref <r>] [--head-ref <r>] [--include-slices]
  merge-pack      --root <dir> --base-ref <r> --ref-a <r> --ref-b <r> [--run-verify]
  cache-gc        [--keep-snapshots <n>] [--purge-old-versions]

Global Flags:
  --compact       Render token-budgeted LLM text format instead of JSON
  --version, -V   Print version and exit
"#;

fn main() {
    reset_sigpipe();
    let argv: Vec<String> = env::args().skip(1).collect();
    if argv.is_empty() || argv[0] == "mcp" || argv[0] == "--mcp" {
        if let Err(e) = run_mcp_stdio_loop() {
            eprintln!("srcproof mcp error: {e}");
            process::exit(1);
        }
        return;
    }
    let cmd = argv[0].as_str();
    if matches!(cmd, "help" | "--help" | "-h") {
        print!("{USAGE}");
        return;
    }
    if matches!(cmd, "version" | "--version" | "-V") {
        println!("srcproof {}", env!("CARGO_PKG_VERSION"));
        return;
    }

    let mut args_map = Map::new();
    let mut positionals: Vec<String> = Vec::new();
    let mut passthrough: Vec<String> = Vec::new();
    let mut after_dd = false;
    let mut compact = false;
    let mut i = 1usize;
    while i < argv.len() {
        let tok = &argv[i];
        if tok == "--" {
            after_dd = true;
            i += 1;
            continue;
        }
        if after_dd {
            passthrough.push(tok.clone());
            i += 1;
            continue;
        }
        if let Some(raw_k) = tok.strip_prefix("--") {
            let key = raw_k.replace('-', "_");
            if key == "compact" {
                compact = true;
                i += 1;
                continue;
            }
            let val = if i + 1 < argv.len() && !argv[i + 1].starts_with("--") {
                i += 1;
                argv[i].clone()
            } else {
                "true".to_string()
            };
            if val == "true" || val == "false" {
                args_map.insert(key, Value::Bool(val == "true"));
            } else if matches!(
                key.as_str(),
                "line"
                    | "source_line"
                    | "sink_line"
                    | "depth"
                    | "interprocedural_depth"
                    | "max_depth"
                    | "max_lines"
                    | "max_items"
                    | "budget_tokens"
                    | "budget"
                    | "context_lines"
                    | "keep_snapshots"
            ) {
                if let Ok(n) = val.parse::<u64>() {
                    let norm_k = if key == "budget" { "budget_tokens".to_string() } else { key };
                    args_map.insert(norm_k, Value::Number(n.into()));
                }
            } else if key == "targets" || key == "target" {
                let list: Vec<Value> = split_target_list(&val).into_iter().map(|s| json!(s)).collect();
                args_map.insert("targets".to_string(), Value::Array(list));
            } else if matches!(key.as_str(), "files" | "symbols" | "tokens") {
                let list: Vec<Value> = val.split(',').filter(|s| !s.is_empty()).map(|s| json!(s)).collect();
                args_map.insert(key, Value::Array(list));
            } else {
                args_map.insert(key, Value::String(val));
            }
        } else {
            positionals.push(tok.clone());
        }
        i += 1;
    }

    if !positionals.is_empty() {
        match cmd {
            "read" => {
                if !args_map.contains_key("targets") {
                    let list: Vec<Value> = positionals
                        .iter()
                        .flat_map(|p| split_target_list(p))
                        .map(|s| json!(s))
                        .collect();
                    args_map.insert("targets".to_string(), Value::Array(list));
                }
            }
            "explore" => {
                if !args_map.contains_key("query") {
                    args_map.insert("query".to_string(), Value::String(positionals.join(" ")));
                }
            }
            "symbol-context" => {
                if !args_map.contains_key("symbol") {
                    args_map.insert("symbol".to_string(), Value::String(positionals[0].clone()));
                }
            }
            "status" | "taint" | "arch-facts" => {
                if !args_map.contains_key("root") {
                    args_map.insert("root".to_string(), Value::String(positionals[0].clone()));
                }
            }
            _ => {}
        }
    }

    if !passthrough.is_empty() {
        args_map.insert(
            "command".to_string(),
            Value::Array(passthrough.into_iter().map(Value::String).collect()),
        );
    }
    if let Some(b) = args_map.remove("base") {
        args_map.entry("base_ref".to_string()).or_insert(b);
    }
    if let Some(h) = args_map.remove("head") {
        args_map.entry("head_ref".to_string()).or_insert(h);
    }
    if cmd == "slice" {
        if let Some(d) = args_map.remove("depth") {
            args_map.entry("interprocedural_depth".to_string()).or_insert(d);
        }
    }
    if cmd == "test-proof" {
        if let Some(Value::String(s)) = args_map.remove("symbol") {
            let list: Vec<Value> = s.split(',').filter(|x| !x.is_empty()).map(|x| json!(x)).collect();
            args_map.insert("symbols".to_string(), Value::Array(list));
        }
    }

    if cmd == "cache-gc" {
        let keep = args_map
            .get("keep_snapshots")
            .and_then(|v| v.as_u64())
            .unwrap_or(6) as usize;
        let purge_old = args_map
            .get("purge_old_versions")
            .and_then(|v| v.as_bool())
            .unwrap_or(true);
        match crate::cache::SrcproofCache::open(None).and_then(|mut c| c.run_cache_gc(keep, purge_old)) {
            Ok(data) => {
                println!("{}", serde_json::to_string_pretty(&data).unwrap_or_default());
                return;
            }
            Err(e) => {
                eprintln!("Error: {e}");
                process::exit(1);
            }
        }
    }

    let tool = match cmd {
        "status" => "srcproof_snapshot_status",
        "read" => "srcproof_read",
        "explore" => "srcproof_explore",
        "symbol-context" => "srcproof_symbol_context",
        "diff-impact" => "srcproof_diff_impact",
        "slice" => "srcproof_slice",
        "chop" => "srcproof_chop",
        "arch-facts" => "srcproof_arch_facts",
        "test-proof" => "srcproof_test_proof",
        "merge-overlap" => "srcproof_merge_overlap",
        "cross-repo" => "srcproof_cross_repo",
        "taint" => "srcproof_taint",
        "gate" => "srcproof_gate",
        "verify" => "srcproof_verify",
        "preflight-pack" => "srcproof_preflight_pack",
        "evidence-pack" => "srcproof_evidence_pack",
        "review-pack" => "srcproof_review_pack",
        "merge-pack" => "srcproof_merge_pack",
        _ => {
            eprintln!("Unknown command: {cmd}\n\n{USAGE}");
            process::exit(1);
        }
    };

    match dispatch_tool(tool, &Value::Object(args_map)) {
        Ok(data) => {
            if compact {
                println!("{}", format_mcp_text(tool, &data));
            } else {
                println!("{}", serde_json::to_string_pretty(&data).unwrap_or_default());
            }
        }
        Err(e) => {
            eprintln!("Error: {e}");
            process::exit(1);
        }
    }
}
