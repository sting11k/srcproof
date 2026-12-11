pub mod java;
pub mod polyglot;
pub mod ts_vue;

use crate::cache::{ENGINE_VERSION, SrcproofCache};
use crate::datalog::run_datalog_enrichment;
use crate::snapshot::{bytecode_dirs_signature, discover_files, inspect_snapshot};
use crate::types::{CacheStats, DiscoveredFile, LanguageId, ProjectGraph, SnapshotInfo};
use anyhow::Result;
use rustc_hash::FxHashSet;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

pub struct BuildResult {
    pub snapshot: SnapshotInfo,
    pub graph: Arc<ProjectGraph>,
    pub cache: CacheStats,
}

static MEM_GRAPH_CACHE: OnceLock<Mutex<Vec<(String, Arc<ProjectGraph>)>>> = OnceLock::new();

fn mem_cache_get(key: &str) -> Option<Arc<ProjectGraph>> {
    let lock = MEM_GRAPH_CACHE.get_or_init(|| Mutex::new(Vec::new()));
    let mut guard = lock.lock().ok()?;
    if let Some(pos) = guard.iter().position(|(k, _)| k == key) {
        let item = guard.remove(pos);
        let arc = Arc::clone(&item.1);
        guard.push(item);
        return Some(arc);
    }
    None
}

fn mem_cache_put(key: String, graph: Arc<ProjectGraph>) {
    let lock = MEM_GRAPH_CACHE.get_or_init(|| Mutex::new(Vec::new()));
    if let Ok(mut guard) = lock.lock() {
        if let Some(pos) = guard.iter().position(|(k, _)| k == &key) {
            guard.remove(pos);
        }
        guard.push((key, graph));
        while guard.len() > 6 {
            guard.remove(0);
        }
    }
}

pub fn git_fast_key(snapshot: &SnapshotInfo, bc_sig: &str) -> Option<String> {
    let head = snapshot.head_sha.as_deref()?;
    Some(format!(
        "{ENGINE_VERSION}|{}|{}|{}|{}",
        snapshot.root, head, snapshot.dirty_hash, bc_sig
    ))
}

fn compute_content_fingerprint(root: &Path, files: &[DiscoveredFile], bc_sig: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(ENGINE_VERSION.as_bytes());
    hasher.update(b"|");
    hasher.update(root.to_string_lossy().as_bytes());
    hasher.update(b"|");
    hasher.update(bc_sig.as_bytes());
    for f in files {
        hasher.update(b"\n");
        hasher.update(f.rel_path.as_bytes());
        hasher.update(b":");
        hasher.update(f.blob_sha.as_bytes());
    }
    hasher.finalize().to_hex()[..32].to_string()
}

/// Attempts an O(log N) Git Fast-Path SQLite lookup WITHOUT walking files or loading the full graph!
pub fn try_open_fact_store(
    root: &Path,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Option<(SrcproofCache, String, SnapshotInfo, Instant)> {
    if !use_cache {
        return None;
    }
    let t0 = Instant::now();
    let snapshot = inspect_snapshot(root);
    let bc_sig = bytecode_dirs_signature(root);
    let gkey = git_fast_key(&snapshot, &bc_sig)?;
    let store = SrcproofCache::open(cache_path).ok()?;
    let fp = store.lookup_git_fingerprint(&gkey)?;
    store.get_snapshot_meta(&fp)?;
    Some((store, fp, snapshot, t0))
}

/// Builds or loads the unified polyglot `ProjectGraph` (with Git Fast-Path + SQLite relational persistence
/// + compiled `ascent` Datalog enrichment!).
pub fn build_or_load_graph(
    root: &Path,
    use_cache: bool,
    cache_path: Option<&Path>,
) -> Result<BuildResult> {
    let t0 = Instant::now();
    let snapshot = inspect_snapshot(root);
    let bc_sig = bytecode_dirs_signature(root);
    let gkey_opt = git_fast_key(&snapshot, &bc_sig);

    // Fast path 0: Process-local In-Memory LRU Cache (ZERO SQLite open / PRAGMA on RAM hits!)
    if use_cache {
        if let Some(gkey) = gkey_opt.as_deref() {
            if let Some(graph) = mem_cache_get(gkey) {
                return Ok(BuildResult {
                    snapshot,
                    graph,
                    cache: CacheStats {
                        enabled: true,
                        path: cache_path
                            .map(|p| p.to_path_buf())
                            .unwrap_or_else(crate::cache::default_cache_path)
                            .to_string_lossy()
                            .to_string(),
                        snapshot_hit: true,
                        git_fast_path: true,
                        elapsed_ms: t0.elapsed().as_millis() as u64,
                    },
                });
            }
        }
    }

    let mut store_opt = if use_cache {
        SrcproofCache::open(cache_path).ok()
    } else {
        None
    };

    // Fast path 1: Git snapshot index -> SQLite relational hydration
    if let (Some(store), Some(gkey)) = (store_opt.as_ref(), gkey_opt.as_deref()) {
        if let Some(fp) = store.lookup_git_fingerprint(gkey) {
            if let Ok(Some(graph)) = store.get_snapshot_graph(&fp) {
                let arc = Arc::new(graph);
                mem_cache_put(gkey.to_string(), Arc::clone(&arc));
                mem_cache_put(fp, Arc::clone(&arc));
                return Ok(BuildResult {
                    snapshot,
                    graph: arc,
                    cache: CacheStats {
                        enabled: true,
                        path: store.path.clone(),
                        snapshot_hit: true,
                        git_fast_path: true,
                        elapsed_ms: t0.elapsed().as_millis() as u64,
                    },
                });
            }
        }
    }

    // Discover files & compute content fingerprint
    let files = discover_files(root);
    let fp = compute_content_fingerprint(root, &files, &bc_sig);

    // Fast path 2: Content fingerprint hit (in-memory or SQLite)
    if use_cache {
        if let Some(arc) = mem_cache_get(&fp) {
            if let Some(gkey) = gkey_opt.as_deref() {
                mem_cache_put(gkey.to_string(), Arc::clone(&arc));
            }
            return Ok(BuildResult {
                snapshot,
                graph: arc,
                cache: CacheStats {
                    enabled: true,
                    path: store_opt.as_ref().map(|s| s.path.clone()).unwrap_or_default(),
                    snapshot_hit: true,
                    git_fast_path: false,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                },
            });
        }
    }
    if let Some(store) = store_opt.as_ref() {
        if let Ok(Some(graph)) = store.get_snapshot_graph(&fp) {
            if let Some(gkey) = gkey_opt.as_deref() {
                let _ = store.save_git_fingerprint(gkey, &fp);
            }
            let arc = Arc::new(graph);
            if let Some(gkey) = gkey_opt.as_deref() {
                mem_cache_put(gkey.to_string(), Arc::clone(&arc));
            }
            mem_cache_put(fp, Arc::clone(&arc));
            return Ok(BuildResult {
                snapshot,
                graph: arc,
                cache: CacheStats {
                    enabled: true,
                    path: store.path.clone(),
                    snapshot_hit: true,
                    git_fast_path: false,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                },
            });
        }
    }

    // Cold build: partition files by language family and analyze in parallel!
    let mut java_files = Vec::new();
    let mut ts_vue_files = Vec::new();
    let mut poly_files = Vec::new();
    let mut langs_set = FxHashSet::default();

    let mut graph = ProjectGraph {
        root: root.to_string_lossy().to_string(),
        ..Default::default()
    };

    for f in files {
        langs_set.insert(f.language);
        graph.file_languages.insert(f.rel_path.clone(), f.language);
        if f.is_test {
            graph.test_files.push(f.rel_path.clone());
        }
        graph.files.push(f.rel_path.clone());

        match f.language {
            LanguageId::Java => java_files.push(f),
            LanguageId::Typescript | LanguageId::Javascript | LanguageId::Vue => ts_vue_files.push(f),
            _ => poly_files.push(f),
        }
    }

    let mut langs: Vec<LanguageId> = langs_set.into_iter().collect();
    langs.sort();
    graph.languages = langs;

    java::analyze_java_files(root, &java_files, &mut graph, store_opt.as_mut());
    ts_vue::analyze_ts_vue_files(root, &ts_vue_files, &mut graph, store_opt.as_mut());
    polyglot::analyze_polyglot_files(root, &poly_files, &mut graph);

    // Run compiled `ascent` Datalog fixpoint engine for transitive tx swallows & Spring AOP self-invocation!
    run_datalog_enrichment(&mut graph);

    // Persist relational facts into SQLite!
    let cache_path_str = if let Some(ref mut store) = store_opt {
        let _ = store.put_snapshot_graph(&fp, &graph);
        if let Some(gkey) = gkey_opt.as_deref() {
            let _ = store.save_git_fingerprint(gkey, &fp);
        }
        store.path.clone()
    } else {
        String::new()
    };

    let arc = Arc::new(graph);
    if use_cache {
        if let Some(gkey) = gkey_opt.as_deref() {
            mem_cache_put(gkey.to_string(), Arc::clone(&arc));
        }
        mem_cache_put(fp, Arc::clone(&arc));
    }

    Ok(BuildResult {
        snapshot,
        graph: arc,
        cache: CacheStats {
            enabled: use_cache,
            path: cache_path_str,
            snapshot_hit: false,
            git_fast_path: false,
            elapsed_ms: t0.elapsed().as_millis() as u64,
        },
    })
}
