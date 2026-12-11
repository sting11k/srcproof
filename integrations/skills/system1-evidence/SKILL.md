---
name: system1-evidence
description: "Turn-1 System-1 routing for MCP `srcproof` (+ optional `semble`): BEFORE running Bash grep/git-diff sweeps on any non-trivial codebase task, read this skill and load `mcp__srcproof__*` via `ToolSearch` (`srcproof_review_pack` for git diff review, `srcproof_explore` mode='semantic'|'hybrid'|'find' for business-concept or symbol discovery, `srcproof_read` for outlines/CFG Flow Maps/mode='compare' guard & @Transactional parity, `srcproof_taint` for security taint, `srcproof_preflight_pack`/`srcproof_evidence_pack`/`srcproof_gate`). Use for multi-file exploration, parity audits, security hunting, root-cause slicing, pre-handback verification, independent Review, or cross-repo API contracts."
---

# System 1 evidence with srcproof

Use the `srcproof` MCP server as your **Turn-1 deterministic System-1 instrument** BEFORE running broad `Grep`/`Read` sweeps on any non-trivial codebase task. Keep System-2 reasoning — design, root-cause judgment, false-positive refutation, and acceptance — strictly in your own role.

## Turn-1 Routing (call `ToolSearch` FIRST when MCP tools are deferred)

If your client defers `mcp__srcproof__*` schemas behind `ToolSearch`, **do NOT fall back to multi-Grep loops first** — on Turn 1 load the matching `srcproof` tool(s) in **one `ToolSearch` call** before grepping:

| Task / Question | Turn-1 `ToolSearch` select | First calls |
|---|---|---|
| **Security audit / SQLi / path traversal / taint / XSS / SSRF** | `select:mcp__srcproof__srcproof_taint,mcp__srcproof__srcproof_read,mcp__srcproof__srcproof_slice` | Run `srcproof_taint` first to get every Datalog Source→Sink witness across the whole repo, then verify each sink with `srcproof_read` |
| **Architecture / parity / guard / `@Transactional` / swallow / multi-file preflight** | `select:mcp__srcproof__srcproof_preflight_pack,mcp__srcproof__srcproof_read,mcp__srcproof__srcproof_symbol_context` | Run `srcproof_preflight_pack` (scoped to module) + `srcproof_read` (`mode: "compare"` or batch `flow_map: true`) |
| **Independent Review / PR or git diff triage** | `select:mcp__srcproof__srcproof_review_pack,mcp__srcproof__srcproof_read,mcp__srcproof__srcproof_gate` | Run `srcproof_review_pack` (strictly read-only), batch-verify flagged symbols with `srcproof_read` (`git_ref`), then `srcproof_gate` |
| **Fullstack / cross-repo FE ↔ BE API contracts** | `select:mcp__srcproof__srcproof_cross_repo,mcp__srcproof__srcproof_read` | Run `srcproof_cross_repo` (`client_root`, `server_root`) first |
| **Root-cause / dataflow tracing between two symbols or lines** | `select:mcp__srcproof__srcproof_chop,mcp__srcproof__srcproof_slice,mcp__srcproof__srcproof_read` | Run `srcproof_chop` or `srcproof_slice` to isolate causal lines across files |
| **Concept / natural-language / business-prose discovery or sibling parity scan** | `select:mcp__srcproof__srcproof_explore,mcp__srcproof__srcproof_read` | Run `srcproof_explore` (`mode: "semantic"` or `"hybrid"`, or `mode: "semantic"` + `file`+`line` to find similar sibling endpoints with automatic `GUARD_ASYMMETRY`/`TX_ASYMMETRY` alerts), then verify with `srcproof_read` |
| **Repo orientation / exact or fuzzy symbol & field-access search** | `select:mcp__srcproof__srcproof_explore,mcp__srcproof__srcproof_read` | Run `srcproof_explore` (`overview` / `find` / `access`), then `srcproof_read` |
| **Pre-handback proof / post-merge integration** | `select:mcp__srcproof__srcproof_evidence_pack,mcp__srcproof__srcproof_merge_pack,mcp__srcproof__srcproof_gate` | Run pack + `srcproof_gate` against live snapshot |

*(Skip `srcproof` for trivial single-file edits, raw log/config string lookups, or if MCP `srcproof` is genuinely unavailable.)*

## When to call which tool

- **Orienting, fuzzy lookup & grounded semantic search (Lead / Peer / Review):** `srcproof_explore` (`overview` for directory `~tokens` & hotspots; `find` for cross-convention & typo-tolerant `Did you mean`; `access` for field/state/member reads & writes with owner attribution; `semantic` and `hybrid` when `semble` is installed to combine neural+Shimmer concept search or `file`+`line` sibling discovery with AST symbol grounding, HTTP routes, auth guards, `@Transactional`, callers/callees, and automatic `GUARD_ASYMMETRY` / `TX_ASYMMETRY` parity alerts). If MCP `semble` is also enabled directly, reserve standalone `semble` for multi-repo semantic queries (`repo: [...]`), remote GitHub URLs, or pure docs/markdown search (`content: "docs"`), and hand discovered paths straight into `srcproof_read` (`flow_map: true`) or `srcproof_slice` rather than trusting snippets as proof. Keep `Grep` for raw log strings or config literals.
- **Smart reading, Flow Maps & structural parity (Lead / Peer / Review):** `srcproof_read` (`targets: ["File.java"]` for token-aware outline; `targets: ["A.java:foo,bar", "B.java:40-80"]` with hard `budget_tokens`, `flow_map: true`, and optional `git_ref` to read historical commits/deleted files via `gix` without `git show`; `mode: "compare"` on 2 targets to expose `GUARD_ASYMMETRY`, `TX_ASYMMETRY`, `BOUNDARY_ASYMMETRY`).
- **Before editing or splitting parallel work (Lead / Peer):** `srcproof_preflight_pack` scoped to the target directory, files, or symbols (`target_surface`, `execution_boundaries`, `hotspots`, `ownership_couplings`, `existing_tests`).
- **Debugging, security tracing, or causal dataflow (Peer / Review):** `srcproof_slice` (field-sensitive `backward`/`forward`/`both`, `interprocedural_depth: 1–2`) or `srcproof_chop` (`source_symbol` -> `sink_symbol`).
- **Security taint & Policy-as-Code (Peer / Review):** `srcproof_taint` (compiled Datalog Source → Sanitizer → Sink) and `srcproof_arch_facts` with `.srcproof/invariants.json` (`forbid_dependency`, `require_guard`, `forbid_state_writer`, `forbid_cycles`, `require_real_test`, `max_fan_in`).
- **Before `hand_back` (Peer):** `srcproof_evidence_pack` (`run_verify: true`, checking `test_seam_maps` `[SEAM_GAP]`, `assertion_warnings`, `runtime_coverage`, `unresolved_blind_spots`) → `srcproof_gate` (`stage: "pre_handback"`).
- **Independent Review on a frozen snapshot (Review):** `srcproof_review_pack` (strictly read-only; never run mutating `srcproof_verify` on a frozen copy) → `srcproof_read` (`git_ref`) on flagged symbols → `srcproof_gate` (`stage: "review_signoff"`).
- **After integrating parallel branches (Lead):** `srcproof_merge_pack` (`base_ref`, `ref_a`, `ref_b`) → `srcproof_gate` (`stage: "pre_merge"`).
- **Fullstack / cross-repo API contracts (Lead / Peer / Review):** `srcproof_cross_repo` (`client_root`, `server_root`, optional `route_filter`, `server_base_ref`/`server_head_ref`).
- **Running repeated checks (Peer / Lead):** `srcproof_verify` (snapshot-cached by `(snapshot, command)`, raw log in `$TMPDIR`).

## Discipline and hard boundaries

1. **Facts are not verdicts.** `srcproof` output is deterministic System-1 input, never approval or a substitute for reading the actual code and trying to refute false positives.
2. **Inspect every blind spot manually.** `unresolved_calls`, dynamic dispatch, reflection, and `polymorphic_real_path_only` require direct source inspection before claiming safety.
3. **Static proof is not assertion strength.** `exact_real_path` proves a static call chain without a detected mock; still inspect whether tests actually assert the changed behavior.
4. **Check `snapshot_mutated`.** If `srcproof_verify` reports `snapshot_mutated: true`, inspect `new_dirty_files` immediately.
5. **Fallback gracefully.** If MCP `srcproof` is unavailable or fails on a language edge case, continue with standard tools and note the limitation plainly.
