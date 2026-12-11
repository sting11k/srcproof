use crate::lang::build_or_load_graph;
use crate::semantic_diff::{SemanticChangeFinding, compute_semantic_diff};
use crate::snapshot::resolve_root;
use crate::types::{CacheStats, SnapshotInfo, normalize_route_pattern};
use anyhow::Result;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BreakingCrossRepoImpact {
    pub severity: String,
    pub server_change_kind: String,
    pub server_symbol: String,
    pub server_file: String,
    pub before: String,
    pub after: String,
    pub affected_client_file: String,
    pub affected_client_symbol: String,
    pub affected_client_line: u32,
    pub affected_client_route: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrossRepoContractLink {
    pub method: String,
    pub normalized_route: String,
    pub client_repo: String,
    pub client_file: String,
    pub client_symbol: String,
    pub client_line: u32,
    pub client_raw_route: String,
    pub server_repo: String,
    pub server_file: String,
    pub server_symbol: String,
    pub server_line: u32,
    pub server_raw_route: String,
    pub server_guards: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnmatchedClientCall {
    pub method: String,
    pub route: String,
    pub file: String,
    pub symbol: String,
    pub line: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrossRepoResult {
    pub client_snapshot: SnapshotInfo,
    pub server_snapshot: SnapshotInfo,
    pub client_http_calls_total: usize,
    pub server_http_endpoints_total: usize,
    pub linked_contracts_total: usize,
    pub linked_contracts: Vec<CrossRepoContractLink>,
    pub unmatched_client_calls: Vec<UnmatchedClientCall>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub breaking_impacts: Vec<BreakingCrossRepoImpact>,
    pub client_cache: CacheStats,
    pub server_cache: CacheStats,
}

fn client_route_candidates(raw_route: &str) -> Vec<String> {
    let norm = normalize_route_pattern(raw_route);
    let mut cands = vec![norm.clone()];
    if let Some(rest) = norm.strip_prefix("/api/") {
        cands.push(normalize_route_pattern(&format!("/{rest}")));
        if let Some((_, after_gw)) = rest.split_once('/') {
            let stripped_gw = normalize_route_pattern(&format!("/{after_gw}"));
            cands.push(stripped_gw.clone());
            if !stripped_gw.starts_with("/api/") {
                cands.push(normalize_route_pattern(&format!("/api{stripped_gw}")));
            }
        }
    } else if let Some(rest) = norm.strip_prefix("/core/") {
        cands.push(normalize_route_pattern(&format!("/{rest}")));
    }
    cands
}

/// Cross-Repo Contract Graph (`frontend client` ↔ `backend server`):
/// Indexes BOTH frontend (Nuxt/Vue/TS) and backend (Spring/NestJS/FastAPI) natively in Rust,
/// links frontend HTTP calls directly to backend controllers & guards, AND optionally detects
/// breaking cross-repo impacts when `server_base_ref` is provided!
pub fn query_cross_repo_contracts(
    client_root_str: &str,
    server_root_str: &str,
    route_filter: Option<&str>,
    server_base_ref: Option<&str>,
    server_head_ref: Option<&str>,
    max_items: usize,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<CrossRepoResult> {
    let client_root = resolve_root(Some(client_root_str))?;
    let server_root = resolve_root(Some(server_root_str))?;
    let max_items = max_items.clamp(10, 100);

    let client = build_or_load_graph(&client_root, use_cache, cache_path)?;
    let server = build_or_load_graph(&server_root, use_cache, cache_path)?;

    let mut server_by_norm: FxHashMap<String, Vec<(&str, &str, u32, &str, &str, Vec<String>)>> =
        FxHashMap::default();
    let mut server_ep_total = 0usize;

    for sym in &server.graph.symbols {
        if let Some(ep) = &sym.entrypoint {
            if ep.kind == "http" {
                if let Some(ref route) = ep.route {
                    server_ep_total += 1;
                    let norm = normalize_route_pattern(route);
                    let method = ep.method.as_deref().unwrap_or("ANY");
                    server_by_norm.entry(norm).or_default().push((
                        method,
                        route.as_str(),
                        sym.start_line,
                        sym.file.as_str(),
                        sym.qualified_name.as_str(),
                        sym.guards.clone(),
                    ));
                }
            }
        }
    }

    let mut linked = Vec::new();
    let mut unmatched = Vec::new();

    for call in &client.graph.http_client_calls {
        let norm = normalize_route_pattern(&call.route);
        if let Some(flt) = route_filter {
            if !norm.contains(flt) && !call.route.contains(flt) {
                continue;
            }
        }
        // Try exact normalized route match, or match after stripping gateway/proxy prefixes:
        // e.g. `/api/core/api/ho/collection` -> `/api/ho/collection`, `/api/core/partner/{_}` -> `/partner/{_}` or `/api/partner/{_}`
        let mut alt_norms: Vec<String> = Vec::new();
        if let Some(rest) = norm.strip_prefix("/api/") {
            alt_norms.push(normalize_route_pattern(&format!("/{rest}")));
            if let Some((_, after_gw)) = rest.split_once('/') {
                let stripped_gw = normalize_route_pattern(&format!("/{after_gw}"));
                alt_norms.push(stripped_gw.clone());
                if !stripped_gw.starts_with("/api/") {
                    alt_norms.push(normalize_route_pattern(&format!("/api{stripped_gw}")));
                }
            }
        } else if let Some(rest) = norm.strip_prefix("/core/") {
            alt_norms.push(normalize_route_pattern(&format!("/{rest}")));
        }

        let mut matched_any = false;
        let candidates = server_by_norm
            .get(&norm)
            .or_else(|| alt_norms.iter().find_map(|a| server_by_norm.get(a)));

        if let Some(eps) = candidates {
            for (sm, sr, sl, sf, ssym, sguards) in eps {
                if *sm == "ANY" || call.method == "ANY" || *sm == call.method {
                    matched_any = true;
                    linked.push(CrossRepoContractLink {
                        method: call.method.clone(),
                        normalized_route: norm.clone(),
                        client_repo: client.snapshot.root.clone(),
                        client_file: call.file.clone(),
                        client_symbol: call.callable_name.clone(),
                        client_line: call.line,
                        client_raw_route: call.route.clone(),
                        server_repo: server.snapshot.root.clone(),
                        server_file: (*sf).to_string(),
                        server_symbol: (*ssym).to_string(),
                        server_line: *sl,
                        server_raw_route: (*sr).to_string(),
                        server_guards: sguards.clone(),
                    });
                }
            }
        }
        if !matched_any && unmatched.len() < 25 {
            unmatched.push(UnmatchedClientCall {
                method: call.method.clone(),
                route: call.route.clone(),
                file: call.file.clone(),
                symbol: call.callable_name.clone(),
                line: call.line,
            });
        }
    }

    let linked_total = linked.len();
    linked.truncate(max_items);

    // Optional Cross-Repo Breaking Change Impact when `server_base_ref` is supplied!
    let mut breaking_impacts: Vec<BreakingCrossRepoImpact> = Vec::new();
    if server_base_ref.is_some() {
        let sdiff = compute_semantic_diff(&server_root, server_base_ref, server_head_ref, 120);
        let api_changes: Vec<&SemanticChangeFinding> = sdiff
            .findings
            .iter()
            .filter(|f| {
                matches!(
                    f.kind.as_str(),
                    "API_ENDPOINT_REMOVED" | "API_ROUTE_CHANGED" | "SECURITY_REGRESSION"
                ) && f.http_route.is_some()
            })
            .collect();
        for ch in api_changes {
            let Some(ref sr) = ch.http_route else { continue };
            let sm = ch.http_method.as_deref().unwrap_or("ANY");
            let snorm = normalize_route_pattern(sr);
            for call in &client.graph.http_client_calls {
                if sm != "ANY" && call.method != "ANY" && sm != call.method {
                    continue;
                }
                let cands = client_route_candidates(&call.route);
                if cands.iter().any(|c| c == &snorm) {
                    breaking_impacts.push(BreakingCrossRepoImpact {
                        severity: ch.severity.clone(),
                        server_change_kind: ch.kind.clone(),
                        server_symbol: ch.symbol.clone(),
                        server_file: ch.file.clone(),
                        before: ch.before.clone(),
                        after: ch.after.clone(),
                        affected_client_file: call.file.clone(),
                        affected_client_symbol: call.callable_name.clone(),
                        affected_client_line: call.line,
                        affected_client_route: call.route.clone(),
                    });
                }
            }
        }
    }

    Ok(CrossRepoResult {
        client_snapshot: client.snapshot,
        server_snapshot: server.snapshot,
        client_http_calls_total: client.graph.http_client_calls.len(),
        server_http_endpoints_total: server_ep_total,
        linked_contracts_total: linked_total,
        linked_contracts: linked,
        unmatched_client_calls: unmatched,
        breaking_impacts,
        client_cache: client.cache,
        server_cache: server.cache,
    })
}
