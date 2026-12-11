# Integrating `srcproof` with Claude Code, Codex CLI, and Multi-Agent Workflows

`srcproof` compiles to a single native Rust binary (`target/release/srcproof`) with **zero Node.js, JDK/JVM, or WASM runtime dependencies**.

## 1. Build & Test

```bash
cargo build --release
cargo test
```

The compiled binary is written to `target/release/srcproof` (run `srcproof mcp` for JSON-RPC 2.0 MCP stdio mode, or `srcproof <command>` for direct CLI queries).

## 2. Configure MCP Clients

- **Claude Code (`~/.claude.json` or `$CLAUDE_CONFIG_DIR/.claude.json`):** add the `mcpServers.srcproof` entry from [mcp.template.json](mcp.template.json), replacing `<SRCPROOF_BIN>` with your local binary path.
- **Codex CLI (`~/.codex/config.toml`):**

```toml
[mcp_servers.srcproof]
command = "<SRCPROOF_BIN>"
args = ["mcp"]
```

## 3. Install the Agent Routing Skill

Point your agent skill loader to [skills/system1-evidence/SKILL.md](skills/system1-evidence/SKILL.md). The skill includes a **Turn-1 Routing** table so clients that defer MCP tool schemas behind `ToolSearch` load the right `srcproof_*` tools before falling back to multi-grep loops.

## 4. Optional `semble` Semantic Sidecar (`mode: "semantic"` & `mode: "hybrid"`)

`srcproof` has zero mandatory runtime dependencies. If you also install [`semble`](https://github.com/MinishLab/semble) (`uv tool install 'semble[mcp]'`), `srcproof_explore` automatically detects `semble` on `PATH` (or `~/.local/bin/semble`, override via `SRCPROOF_SEMBLE_BIN`, disable via `SRCPROOF_SEMBLE_BIN=none`) and runs it as a lazy persistent MCP stdio sidecar inside `srcproof mcp`:

- **`mode: "semantic"` (`query`):** runs neural+Shimmer retrieval (`max_snippet_lines: 0`) in parallel with graph loading, then grounds and deduplicates every hit to its enclosing AST symbol with `~tokens`, HTTP route, auth guards, `@Transactional`, callers/callees, and production-aware ranking.
- **`mode: "semantic"` (`file` + `line`):** runs `find_related` to find semantically similar sibling endpoints/services and automatically flags `GUARD_ASYMMETRY` / `TX_ASYMMETRY` parity anomalies.
- **`mode: "hybrid"` (`query`):** runs `srcproof` structural `find` + `semble` semantic search in parallel and merges them via Reciprocal Rank Fusion (`rrf_k60`).

## 5. Recommended System-1 + Sentinel Workflow

1. **Orient, discover & smart read:** `srcproof_explore` (`overview` / `find` / `semantic` / `hybrid` / `access`) → `srcproof_read` (outline, token-budgeted batch symbols, CFG Flow Map, `git_ref`, `compare`)
2. **Preflight before editing:** `srcproof_preflight_pack`
3. **Causal & security tracing:** `srcproof_slice`, `srcproof_chop`, `srcproof_taint`, `srcproof_cross_repo`
4. **Pre-handback proof:** `srcproof_evidence_pack` (issues BLAKE3 receipt `spt_...`) → `srcproof_gate` (`stage: "pre_handback"`)
5. **Independent Review (strictly read-only):** `srcproof_review_pack` → `srcproof_read` (`git_ref`) on flagged symbols → `srcproof_gate` (`stage: "review_signoff"`)
6. **Post-merge semantic check:** `srcproof_merge_pack` → `srcproof_gate` (`stage: "pre_merge"`)

## 6. Architectural Policy-as-Code (`.srcproof/invariants.json`)

Copy [../examples/spring-boot.invariants.json](../examples/spring-boot.invariants.json) to `.srcproof/invariants.json` in your target repository (or pass `--rules-file <path>` to `srcproof arch-facts`) to evaluate architectural invariants automatically via compiled `ascent!` Datalog.
