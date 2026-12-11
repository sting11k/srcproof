# srcproof

[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

**Agent-Native Program Slicing, Architectural Fact Engine, Smart Reader & Deterministic Sentinel Gate** — compiled into a single native Rust binary with **zero Node.js, zero JDK/JVM, and zero WASM runtime dependencies**.

`srcproof` is built as a deterministic **System-1 instrument** for AI coding and review agents (Claude Code, Codex CLI, multi-agent workflows) to replace repetitive `grep`/`cat` loops, expose correctness/audit theater (mock-only tests, swallowed transactional exceptions, missing auth guards), trace causal dataflow across files and repos, and enforce snapshot-bound verification gates.

## Highlights

- **Single Native Rust Binary (`mimalloc`, pure-Rust `gix`, zlib-rs compressed SQLite WAL + LRU GC + BLAKE3 cache):** cold-indexes ~3,800 Java files in **~1.5 s** (17.7× smaller compressed per-file extract cache, 10s multi-seat `busy_timeout`, automatic LRU snapshot pruning + `srcproof cache-gc`); zero-graph single-file reads run in **1.9–9.5 ms** (MCP) / **7.1–12.9 ms** (CLI); warm graph MCP queries run in **15–62 ms**; cross-repo FE↔BE linking runs in **~27 ms**.
- **Token-Budgeted Smart Read, Historical `gix` `git_ref`, CFG Flow Map & Structural Compare (`srcproof_read`):**
  - Token-aware file outlines (`~tokens`, guards, HTTP routes).
  - Batch multi-symbol / multi-range reads (`File.java:symA,symB`, `File.java:40-60,90-110`, bare `Class.method`) under a **hard `budget_tokens` ceiling** across both Flow Map and code.
  - **CFG-backed Flow Map** (`entry`/`decision`/`loop`/`return`/`throw` + `writes`/`reads`/`calls`) built directly from `CallablePdg`.
  - **In-process `git_ref` reading** via `gix` (read historical blobs, AST outlines, and CFG Flow Maps at any commit — including deleted files — with zero `git show` subprocesses).
  - **2-target Structural Compare** (`mode: "compare"`) exposing `GUARD_ASYMMETRY`, `TX_ASYMMETRY`, and `BOUNDARY_ASYMMETRY`.
- **Graph-Backed Exploration, Fuzzy Search, Grounded Semantic/Hybrid Retrieval & Member Access (`srcproof_explore`):**
  - Directory `overview` with `~token` estimates, production fan-in hotspots, and inter-directory import edges.
  - Tiered symbol/route/file `find` with cross-convention & Damerau-Levenshtein typo-tolerant `Did you mean` + semantic role filters (`controller`, `service`, `repo`, `entity`, `route`, `test`).
  - **Optional [`semble`](https://github.com/MinishLab/semble) Semantic Sidecar (`mode: "semantic"` & `mode: "hybrid"`):** zero mandatory dependencies — when `semble` is installed, `srcproof mcp` lazily keeps a persistent `semble` MCP stdio sidecar warm (**~4–17 ms** semantic queries), runs retrieval in parallel with graph loading, deduplicates chunks per enclosing AST symbol, attaches `~tokens`, HTTP routes, auth guards (`g=1` vs `UNGUARDED!`), `@Transactional`, execution boundaries (`!tx_swallowed_exception`), and callers/callees, merges structural + semantic results via **Reciprocal Rank Fusion (`rrf_k60`)**, and supports `file`+`line` `find_related` sibling scans with automatic **`GUARD_ASYMMETRY` / `TX_ASYMMETRY`** parity alerts.
  - Field/state/member `access` attribution combining indexed `StateEdge` facts with parallel lexical owner scanning.
- **True CFG + Cooper-Harvey-Kennedy Post-Dominator CDG + HRB 2-Pass Slicing & Chopping (`srcproof_slice`, `srcproof_chop`):**
  - Field-sensitive intra-procedural PDG + Horwitz-Reps-Binkley 2-pass context-sensitive inter-procedural slicing and source-to-sink program chopping across files.
- **Compiled `ascent!` Datalog Reasoning (`srcproof_taint`, `srcproof_arch_facts`, `srcproof_review_pack`):**
  - Inter-procedural **Source → Sanitizer → Sink taint analysis** (dynamic SQL, command execution, path traversal, expression evaluation, raw HTML XSS, SSRF) with exact witness call chains.
  - Transitive `@Transactional -> catch(Exception)` detection (`tx_swallowed_exception`, stopping at `REQUIRES_NEW`/`@Async`), Spring AOP self-invocation (`tx_or_async_self_invocation`), **3-hop service-level auth guard propagation**, Spring `SecurityFilterChain` + `WebMvcConfigurer.addInterceptors` (with `static final String` constant resolution and `.excludePathPatterns`), Tarjan SCC cycles, and **Anti-Mock-Theater `Test Seam Map`** (`REAL -> MOCK CUT -> UNREACHED`) + Assertion Reality (`mock_verify_only` / `no_assertion_found`).
  - **Declarative Policy-as-Code** via `.srcproof/invariants.json` (`forbid_dependency`, `require_guard`, `forbid_state_writer`, `forbid_cycles`, `require_real_test`, `max_fan_in`).
- **Deterministic Token-Based Sentinel Gate (`srcproof_gate`):**
  - Packs and `srcproof_verify` persist snapshot-bound BLAKE3 evidence receipts (`spt_...`) in SQLite.
  - `srcproof_gate` validates receipts against the **LIVE** repository snapshot, blocking forged tokens, post-verify edits (`STALE_TOKEN_SNAPSHOT_DRIFT`), workspace mutations (`SNAPSHOT_MUTATED`), `SECURITY_REGRESSION`, critical taint, and policy errors — minting signed `spg_...` gate tokens on `PASS` / audited `WAIVED_PASS`.
- **12 Languages + JVM `.class` Bytecode + SQL AST + Coverage + Cross-Repo Contracts:**
  - **Java** (`tree-sitter-java` + `cafebabe` `.class` bytecode, zero JVM), **TypeScript / JavaScript / Vue 3 / Nuxt 3** (VoidZero `oxc_parser` + `oxc_resolver`), **Python, Go, Rust, C#, Kotlin, C++, C, PHP, Ruby** (native C tree-sitter grammars, zero WASM).
  - **SQL AST** (`sqlparser`) cross-linking migrations to entities/permissions, **JaCoCo / LCOV / Istanbul** runtime coverage overlay, and **`srcproof_cross_repo`** FE↔BE contract matching with breaking-change detection.

## Install & Build

Requires Rust 1.85+ (edition 2024).

```bash
git clone https://github.com/sting11k/srcproof.git
cd srcproof
cargo build --release
cargo test
```

Binary output: `target/release/srcproof`

## Quick Start

### MCP Server Mode (18 Tools, JSON-RPC 2.0 stdio)

```bash
srcproof mcp
```

See [integrations/mcp.template.json](integrations/mcp.template.json), [integrations/AGENT-GUIDE.md](integrations/AGENT-GUIDE.md), and [integrations/skills/system1-evidence/SKILL.md](integrations/skills/system1-evidence/SKILL.md) for Claude Code and Codex CLI setup.

| Category | MCP Tools |
|---|---|
| **Explore & Smart Read** | `srcproof_snapshot_status`, `srcproof_explore`, `srcproof_read`, `srcproof_symbol_context` |
| **Program Slicing & Causal Trace** | `srcproof_slice`, `srcproof_chop`, `srcproof_diff_impact` |
| **Security, Policy & Cross-Repo** | `srcproof_taint`, `srcproof_arch_facts`, `srcproof_test_proof`, `srcproof_merge_overlap`, `srcproof_cross_repo` |
| **System-1 Packs & Sentinel Gate** | `srcproof_preflight_pack`, `srcproof_evidence_pack`, `srcproof_review_pack`, `srcproof_merge_pack`, `srcproof_verify`, `srcproof_gate` |

### CLI Examples

```bash
# Check version & orient in a repository
srcproof --version
srcproof explore --root . --mode overview --depth 2 --compact
srcproof explore send_back_endorsment --root . --compact
srcproof explore "refund approval workflow" --root . --mode semantic --compact
srcproof explore approveOrder --root . --mode hybrid --compact

# Smart outline, hard-budgeted batch read + CFG Flow Map, historical git_ref, or 2-target compare
srcproof read src/OrderController.java --root . --compact
srcproof read src/OrderController.java:approve,reject --root . --flow-map --budget-tokens 1200 --compact
srcproof read src/OrderController.java:approve --root . --git-ref HEAD~1 --flow-map --compact
srcproof read src/OrderController.java:approve,reject --root . --mode compare --compact

# Inter-procedural Datalog taint & architectural policy evaluation
srcproof taint --root . --compact
srcproof arch-facts --root . --rules-file examples/spring-boot.invariants.json --compact

# Strictly read-only Independent Review pack & Sentinel Gate
srcproof review-pack --root . --base HEAD~1 --head HEAD --compact
srcproof gate --root . --stage review_signoff --tokens spt_... --compact

# Cross-repo frontend <-> backend HTTP contract matching & cache maintenance
srcproof cross-repo --client-root ../web-app --server-root ../api-server --compact
srcproof cache-gc --keep-snapshots 4
```

## Benchmarks

Measured on a real production 3,815-file Spring Boot Java backend + 917-file Vue 3/Nuxt 3 frontend (Apple Silicon, strictly read-only):

### Engine & MCP In-Memory Latency

| Operation | Latency | Notes |
|---|---:|---|
| Cold index (3,815 Java files / 917 TS+Vue files) | **1.7 s / 154 ms** | Zero JVM, zero WASM, `mimalloc` + `rayon` |
| Warm `status` / `explore overview` (917f) / `explore find` (3,815f) | **16 ms / 15 ms / 21 ms** | Git fast-path + in-memory LRU + `OnceLock` search index |
| `explore semantic` / `find_related` / `hybrid` RRF (3,815f, warm MCP) | **29 ms / 29 ms / 33 ms** | Parallel graph + persistent `semble` MCP sidecar (`4–17 ms` neural+Shimmer) grounded in AST/guards/tx |
| `read` outline / historical `git_ref` Flow Map / `compare` | **1.9 ms / 2.2 ms / 31 ms** | Zero-graph single-file fast path + pure-Rust `gix` blob AST/CFG (CLI: `7.1 ms` / `5.6 ms`) |
| `read` method + CFG Flow Map (`1,400L` service) / 3-method batch | **9.5 ms / 27 ms** | CLI: `12.9 ms`; 3-method batch **~1,921 tokens** vs ~38,510 raw (**-95.0%**) |
| 8-hop `chop` across 4 files / `taint` (3,815f) / `gate` | **37 ms / 62 ms / 16 ms** | HRB 2-pass PDG / compiled `ascent!` Datalog / BLAKE3 ledger |
| Cross-repo FE ↔ BE (246 calls × 732 routes) | **27 ms** | Links routes, guards, and breaking changes |
| `review_pack` (9-file diff / 708-file merge) | **167 ms / 342 ms** | Diff manifest, semantic diff, seams, SQL, taint |

### Head-to-Head vs `srcwalk v1.8.1` (3,815-file Spring Boot Java Monorepo)

Median of 3 runs on Apple Silicon (both native Rust binaries: `srcproof` 35.2 MB vs `srcwalk` 36.2 MB; strictly read-only):

| Task | `srcwalk v1.8.1` (CLI) | `srcproof v0.1.0` (CLI / MCP) | Delta & Qualitative Notes |
|---|---:|---:|---|
| **File outline** (252L controller) | `11.4 ms` · `628t` | **`7.1 ms` / `1.9 ms`** · `707t` | **1.6× CLI / 6.0× MCP faster**; includes `base_route`, HTTP routes & `g=1` auth guard badges |
| **Context + Flow Map** (1,400L service method) | `91.5 ms` · `1,984t` | **`12.9 ms` / `9.5 ms`** · **`1,271t`** | **7.1× CLI / 9.6× MCP faster, -36% tokens** |
| **Historical `git_ref` Flow Map** | *N/A* | **`5.6 ms` / `2.2 ms`** · `670t` | In-process `gix` blob read + CFG (zero `git show` subprocesses) |
| **Discover exact symbol** (3,815f) | `111.6 ms` · `766t` | **`21.5 ms`** (MCP) · **`571t`** | **5.2× faster, -25% tokens** |
| **Discover typo + `snake_case`** (3,815f) | `159.4 ms` *(ranked IT test)* | **`25.1 ms`** (MCP) *(ranked prod)* | **6.3× faster**, production-first ranking via role & fan-in |
| **Callers / Symbol Context** (3,815f) | `120.0 ms` | **`46.9 ms` / `38.6 ms`** | **2.6× CLI / 3.1× MCP faster** |
| **Full-repo overview** (3,815f) | `41.9 ms` | **`37.6 ms`** (MCP) | Adds `~tokens`, production hotspots & inter-dir edges |
| **Structural compare** (2 endpoints) | `10.1 ms` · `543t` *(syntax-only)* | `31.2 ms` (MCP) · **`482t`** | Detects `GUARD_ASYMMETRY`, polymorphic callees & CFG shape |
| **Large PR review** (708 files) | `7,018.3 ms` · `5,998t` *(diff metadata)* | **`1,196.3 ms` / `342.0 ms`** · **`5,544t`** | **5.9× CLI / 20.5× MCP faster**; flags `SECURITY_REGRESSION`, SQL migrations, test seams & BLAKE3 receipt |

*Trade-off note:* `srcwalk` is stateless (`0 ms` cold index), while `srcproof` pays a one-time ~1.7–2.1 s cold index on a 3,815-file repo (persisted in SQLite WAL thereafter) to unlock whole-repo call/state graphs, compiled Datalog taint/invariants, HRB program slicing/chopping, anti-mock test seam proof, cross-repo contracts, and deterministic Sentinel gates.

### Agent A/B Results (Claude Sonnet, `--permission-mode plan`, read-only)

| Task | Baseline (No-srcproof) | With `srcproof` | Impact |
|---|---|---|---|
| **Large merge triage (708 files)** | 70.7s · 10 tools · 361k cache-read · $0.230 | **26.5–31.6s · 4 tools · 123k read · $0.182** | **2.2–2.7× faster, -66% cache-read, -21% cost** |
| **Whole-repo security taint hunt (3,815 files)** | 37.9s · 16 tools · $0.276 *(missed 4/4 candidate flows)* | **33.8s · 12 tools · $0.235** *(audited all 4 + found 2 adjacent risks)* | **-11% faster, -15% cost, dramatically higher recall** |
| **Cross-repo FE ↔ BE contract audit** | 73.3s · 19 tools · 897k cache-read · $0.422 | **54.9s · 18 tools · 643k read · $0.315** | **-25% faster, -28% cache-read, -25% cost** |
| **Historical 9-file diff review** | 33.1s · 5 tools · 176k cache-read · $0.212 | **29.0s · 5 tools · 130k read · $0.224** | **-12% faster, -26% cache-read** |

## License

[MIT](LICENSE)
