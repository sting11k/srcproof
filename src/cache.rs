use crate::types::{
    AdapterReport, CallEdge, EntrypointMeta, ExecBoundaryFact, HttpClientCall, ImportEdge,
    LanguageId, MockEdge, ProjectGraph, SecurityRuleFact, SnapshotSummaryStats, StateEdge,
    SymbolNode, TestAssertionFact, UnresolvedCall,
};
use anyhow::{Context, Result};
use flate2::Compression;
use flate2::read::ZlibDecoder;
use flate2::write::ZlibEncoder;
use rayon::prelude::*;
use rusqlite::types::ValueRef;
use rusqlite::{Connection, OptionalExtension, params};
use rustc_hash::FxHashMap;
use serde_json::{Value, json};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const ENGINE_VERSION: &str = "srcproof-0.1.1";
const DEFAULT_MAX_CACHED_SNAPSHOTS: usize = 6;
const DEFAULT_MAX_FILE_EXTRACTS: usize = 15_000;
const LEGACY_EXTRACT_GRACE_MS: i64 = 3_600_000; // 1h grace so older running seats finish cleanly
const ZLIB_MAGIC: &[u8; 2] = b"Z1";

fn max_cached_snapshots() -> usize {
    std::env::var("SRCPROOF_MAX_CACHE_SNAPSHOTS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .map(|n| n.clamp(1, 64))
        .unwrap_or(DEFAULT_MAX_CACHED_SNAPSHOTS)
}

fn compress_extract_payload(json: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity((json.len() / 6).max(64));
    out.extend_from_slice(ZLIB_MAGIC);
    let mut enc = ZlibEncoder::new(out, Compression::fast());
    if enc.write_all(json.as_bytes()).is_ok() {
        if let Ok(finished) = enc.finish() {
            return finished;
        }
    }
    json.as_bytes().to_vec()
}

fn decompress_extract_bytes(raw: &[u8]) -> Option<String> {
    if raw.len() >= 2 && &raw[..2] == ZLIB_MAGIC {
        let mut dec = ZlibDecoder::new(&raw[2..]);
        let mut s = String::new();
        dec.read_to_string(&mut s).ok()?;
        Some(s)
    } else {
        std::str::from_utf8(raw).ok().map(ToString::to_string)
    }
}

const FACT_TABLES: [&str; 11] = [
    "fact_files",
    "fact_symbols",
    "fact_calls",
    "fact_imports",
    "fact_states",
    "fact_mocks",
    "fact_unresolved",
    "fact_exec_boundaries",
    "fact_test_assertions",
    "fact_security_rules",
    "fact_http_clients",
];

pub fn default_cache_path() -> PathBuf {
    if let Ok(dir) = std::env::var("SRCPROOF_CACHE_DIR") {
        if !dir.trim().is_empty() {
            return PathBuf::from(dir).join("srcproof-cache.sqlite");
        }
    }
    dirs::cache_dir()
        .unwrap_or_else(std::env::temp_dir)
        .join("srcproof")
        .join("srcproof-cache.sqlite")
}

fn now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

pub struct SnapshotMetaRecord {
    pub languages: Vec<LanguageId>,
    pub adapters: Vec<AdapterReport>,
    pub stats: SnapshotSummaryStats,
}

pub struct SrcproofCache {
    conn: Connection,
    pub path: String,
}

impl SrcproofCache {
    pub fn open(path: Option<&Path>) -> Result<Self> {
        let p = match path {
            Some(x) => x.to_path_buf(),
            None => default_cache_path(),
        };
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).with_context(|| format!("create cache dir {}", parent.display()))?;
        }
        let conn = Connection::open(&p).with_context(|| format!("open sqlite {}", p.display()))?;
        let _ = conn.busy_timeout(Duration::from_millis(10_000));
        conn.execute_batch(
            "
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA temp_store = MEMORY;
            PRAGMA cache_size = -32000;
            PRAGMA auto_vacuum = INCREMENTAL;
            PRAGMA wal_autocheckpoint = 1000;

            CREATE TABLE IF NOT EXISTS git_snapshot_index (
                git_key TEXT PRIMARY KEY,
                fingerprint TEXT NOT NULL,
                updated_at INTEGER NOT NULL
            );

            CREATE TABLE IF NOT EXISTS snapshot_meta (
                fingerprint TEXT PRIMARY KEY,
                engine_version TEXT NOT NULL,
                root TEXT NOT NULL,
                languages_json TEXT NOT NULL,
                adapters_json TEXT NOT NULL,
                stats_json TEXT NOT NULL,
                updated_at INTEGER NOT NULL
            );

            CREATE TABLE IF NOT EXISTS fact_files (
                fingerprint TEXT NOT NULL,
                path TEXT NOT NULL,
                language TEXT NOT NULL,
                is_test INTEGER NOT NULL,
                PRIMARY KEY (fingerprint, path)
            );

            CREATE TABLE IF NOT EXISTS fact_symbols (
                fingerprint TEXT NOT NULL,
                id TEXT NOT NULL,
                name TEXT NOT NULL,
                qualified_name TEXT NOT NULL,
                kind TEXT NOT NULL,
                language TEXT NOT NULL,
                file TEXT NOT NULL,
                start_line INTEGER NOT NULL,
                end_line INTEGER NOT NULL,
                exported INTEGER NOT NULL,
                container TEXT,
                signature TEXT,
                annotations_json TEXT,
                guards_json TEXT,
                entrypoint_json TEXT,
                PRIMARY KEY (fingerprint, id)
            );
            CREATE INDEX IF NOT EXISTS idx_fs_fp_name ON fact_symbols(fingerprint, name);
            CREATE INDEX IF NOT EXISTS idx_fs_fp_qname ON fact_symbols(fingerprint, qualified_name);
            CREATE INDEX IF NOT EXISTS idx_fs_fp_file ON fact_symbols(fingerprint, file);

            CREATE TABLE IF NOT EXISTS fact_calls (
                fingerprint TEXT NOT NULL,
                from_id TEXT NOT NULL,
                to_id TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                confidence TEXT NOT NULL,
                callee_text TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fc_fp_from ON fact_calls(fingerprint, from_id);
            CREATE INDEX IF NOT EXISTS idx_fc_fp_to ON fact_calls(fingerprint, to_id);

            CREATE TABLE IF NOT EXISTS fact_imports (
                fingerprint TEXT NOT NULL,
                from_file TEXT NOT NULL,
                to_file TEXT NOT NULL,
                specifier TEXT NOT NULL,
                line INTEGER NOT NULL,
                language TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fi_fp_from ON fact_imports(fingerprint, from_file);
            CREATE INDEX IF NOT EXISTS idx_fi_fp_to ON fact_imports(fingerprint, to_file);

            CREATE TABLE IF NOT EXISTS fact_states (
                fingerprint TEXT NOT NULL,
                callable_id TEXT NOT NULL,
                state_id TEXT NOT NULL,
                access TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                confidence TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fst_fp_call ON fact_states(fingerprint, callable_id);
            CREATE INDEX IF NOT EXISTS idx_fst_fp_state ON fact_states(fingerprint, state_id);

            CREATE TABLE IF NOT EXISTS fact_mocks (
                fingerprint TEXT NOT NULL,
                test_file TEXT NOT NULL,
                test_id TEXT,
                target_file TEXT,
                target_symbol_id TEXT,
                target_name TEXT NOT NULL,
                mechanism TEXT NOT NULL,
                line INTEGER NOT NULL,
                confidence TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fm_fp_sym ON fact_mocks(fingerprint, target_symbol_id);
            CREATE INDEX IF NOT EXISTS idx_fm_fp_file ON fact_mocks(fingerprint, target_file);
            CREATE INDEX IF NOT EXISTS idx_fm_fp_test ON fact_mocks(fingerprint, test_file);

            CREATE TABLE IF NOT EXISTS fact_unresolved (
                fingerprint TEXT NOT NULL,
                from_id TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                callee_text TEXT NOT NULL,
                reason TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fu_fp_file ON fact_unresolved(fingerprint, file);

            CREATE TABLE IF NOT EXISTS fact_exec_boundaries (
                fingerprint TEXT NOT NULL,
                kind TEXT NOT NULL,
                callable_id TEXT NOT NULL,
                callable_name TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                detail TEXT NOT NULL,
                confidence TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_feb_fp_file ON fact_exec_boundaries(fingerprint, file);
            CREATE INDEX IF NOT EXISTS idx_feb_fp_call ON fact_exec_boundaries(fingerprint, callable_id);

            CREATE TABLE IF NOT EXISTS fact_test_assertions (
                fingerprint TEXT NOT NULL,
                test_id TEXT NOT NULL,
                test_name TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                real_assert_count INTEGER NOT NULL,
                mock_verify_count INTEGER NOT NULL,
                classification TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fta_fp_id ON fact_test_assertions(fingerprint, test_id);

            CREATE TABLE IF NOT EXISTS fact_security_rules (
                fingerprint TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                http_method TEXT,
                pattern TEXT NOT NULL,
                rule TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fsr_fp ON fact_security_rules(fingerprint);

            CREATE TABLE IF NOT EXISTS file_extract_cache (
                engine_version TEXT NOT NULL,
                lang TEXT NOT NULL,
                rel_path TEXT NOT NULL,
                blob_sha TEXT NOT NULL,
                extract_json TEXT NOT NULL,
                updated_at INTEGER NOT NULL,
                PRIMARY KEY (engine_version, lang, rel_path, blob_sha)
            );
            CREATE INDEX IF NOT EXISTS idx_fec_ev_lang ON file_extract_cache(engine_version, lang);

            CREATE TABLE IF NOT EXISTS evidence_tokens (
                token_id TEXT PRIMARY KEY,
                root TEXT NOT NULL,
                head_sha TEXT,
                dirty_hash TEXT NOT NULL,
                tool TEXT NOT NULL,
                parent_token TEXT,
                summary_json TEXT NOT NULL,
                created_at INTEGER NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_et_root ON evidence_tokens(root, created_at);

            CREATE TABLE IF NOT EXISTS fact_http_clients (
                fingerprint TEXT NOT NULL,
                callable_id TEXT NOT NULL,
                callable_name TEXT NOT NULL,
                file TEXT NOT NULL,
                line INTEGER NOT NULL,
                method TEXT NOT NULL,
                route TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fhc_fp ON fact_http_clients(fingerprint);

            CREATE TABLE IF NOT EXISTS verify_receipts (
                receipt_key TEXT PRIMARY KEY,
                receipt_json TEXT NOT NULL,
                updated_at INTEGER NOT NULL
            );
            ",
        )?;
        Ok(Self {
            conn,
            path: p.to_string_lossy().to_string(),
        })
    }

    pub fn lookup_git_fingerprint(&self, git_key: &str) -> Option<String> {
        self.conn
            .query_row(
                "SELECT fingerprint FROM git_snapshot_index WHERE git_key = ?1",
                params![git_key],
                |row| row.get(0),
            )
            .optional()
            .ok()
            .flatten()
    }

    pub fn save_git_fingerprint(&self, git_key: &str, fingerprint: &str) -> Result<()> {
        self.conn.execute(
            "INSERT INTO git_snapshot_index (git_key, fingerprint, updated_at) VALUES (?1, ?2, ?3)
             ON CONFLICT(git_key) DO UPDATE SET fingerprint = excluded.fingerprint, updated_at = excluded.updated_at",
            params![git_key, fingerprint, now_ms()],
        )?;
        Ok(())
    }

    pub fn get_snapshot_meta(&self, fingerprint: &str) -> Option<SnapshotMetaRecord> {
        let row: Option<(String, String, String)> = self
            .conn
            .query_row(
                "SELECT languages_json, adapters_json, stats_json FROM snapshot_meta WHERE fingerprint = ?1 AND engine_version = ?2",
                params![fingerprint, ENGINE_VERSION],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()
            .ok()
            .flatten();
        let (langs_j, adapters_j, stats_j) = row?;
        Some(SnapshotMetaRecord {
            languages: serde_json::from_str(&langs_j).ok()?,
            adapters: serde_json::from_str(&adapters_j).ok()?,
            stats: serde_json::from_str(&stats_j).ok()?,
        })
    }

    pub fn put_snapshot_graph(&mut self, fingerprint: &str, graph: &ProjectGraph) -> Result<()> {
        let stats = graph.compute_stats();
        let tx = self.conn.transaction()?;
        for tbl in [
            "fact_files",
            "fact_symbols",
            "fact_calls",
            "fact_imports",
            "fact_states",
            "fact_mocks",
            "fact_unresolved",
            "fact_exec_boundaries",
            "fact_test_assertions",
            "fact_security_rules",
            "fact_http_clients",
        ] {
            tx.execute(&format!("DELETE FROM {tbl} WHERE fingerprint = ?1"), params![fingerprint])?;
        }

        tx.execute(
            "INSERT INTO snapshot_meta (fingerprint, engine_version, root, languages_json, adapters_json, stats_json, updated_at)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)
             ON CONFLICT(fingerprint) DO UPDATE SET
               engine_version = excluded.engine_version,
               root = excluded.root,
               languages_json = excluded.languages_json,
               adapters_json = excluded.adapters_json,
               stats_json = excluded.stats_json,
               updated_at = excluded.updated_at",
            params![
                fingerprint,
                ENGINE_VERSION,
                graph.root,
                serde_json::to_string(&graph.languages)?,
                serde_json::to_string(&graph.adapters)?,
                serde_json::to_string(&stats)?,
                now_ms()
            ],
        )?;

        let test_set: rustc_hash::FxHashSet<&str> = graph.test_files.iter().map(|s| s.as_str()).collect();
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_files (fingerprint, path, language, is_test) VALUES (?1, ?2, ?3, ?4)",
            )?;
            for f in &graph.files {
                let lang = graph.file_languages.get(f).map(|l| l.as_str()).unwrap_or("java");
                st.execute(params![fingerprint, f, lang, if test_set.contains(f.as_str()) { 1 } else { 0 }])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT OR REPLACE INTO fact_symbols
                 (fingerprint, id, name, qualified_name, kind, language, file, start_line, end_line, exported, container, signature, annotations_json, guards_json, entrypoint_json)
                 VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12,?13,?14,?15)",
            )?;
            for s in &graph.symbols {
                let ann_j = if s.annotations.is_empty() { None } else { Some(serde_json::to_string(&s.annotations)?) };
                let g_j = if s.guards.is_empty() { None } else { Some(serde_json::to_string(&s.guards)?) };
                let ep_j = s.entrypoint.as_ref().map(serde_json::to_string).transpose()?;
                st.execute(params![
                    fingerprint,
                    s.id,
                    s.name,
                    s.qualified_name,
                    s.kind,
                    s.language.as_str(),
                    s.file,
                    s.start_line,
                    s.end_line,
                    if s.exported { 1 } else { 0 },
                    s.container,
                    s.signature,
                    ann_j,
                    g_j,
                    ep_j
                ])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_calls (fingerprint, from_id, to_id, file, line, confidence, callee_text) VALUES (?1,?2,?3,?4,?5,?6,?7)",
            )?;
            for c in &graph.calls {
                st.execute(params![fingerprint, c.from_id, c.to_id, c.file, c.line, c.confidence, c.callee_text])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_imports (fingerprint, from_file, to_file, specifier, line, language) VALUES (?1,?2,?3,?4,?5,?6)",
            )?;
            for i in &graph.imports {
                st.execute(params![fingerprint, i.from_file, i.to_file, i.specifier, i.line, i.language.as_str()])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_states (fingerprint, callable_id, state_id, access, file, line, confidence) VALUES (?1,?2,?3,?4,?5,?6,?7)",
            )?;
            for se in &graph.state_edges {
                st.execute(params![fingerprint, se.callable_id, se.state_id, se.access, se.file, se.line, se.confidence])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_mocks (fingerprint, test_file, test_id, target_file, target_symbol_id, target_name, mechanism, line, confidence) VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9)",
            )?;
            for m in &graph.mocks {
                st.execute(params![
                    fingerprint,
                    m.test_file,
                    m.test_id,
                    m.target_file,
                    m.target_symbol_id,
                    m.target_name,
                    m.mechanism,
                    m.line,
                    m.confidence
                ])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_unresolved (fingerprint, from_id, file, line, callee_text, reason) VALUES (?1,?2,?3,?4,?5,?6)",
            )?;
            for u in &graph.unresolved_calls {
                st.execute(params![fingerprint, u.from_id, u.file, u.line, u.callee_text, u.reason])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_exec_boundaries (fingerprint, kind, callable_id, callable_name, file, line, detail, confidence) VALUES (?1,?2,?3,?4,?5,?6,?7,?8)",
            )?;
            for eb in &graph.exec_boundaries {
                st.execute(params![
                    fingerprint,
                    eb.kind,
                    eb.callable_id,
                    eb.callable_name,
                    eb.file,
                    eb.line,
                    eb.detail,
                    eb.confidence
                ])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_test_assertions (fingerprint, test_id, test_name, file, line, real_assert_count, mock_verify_count, classification) VALUES (?1,?2,?3,?4,?5,?6,?7,?8)",
            )?;
            for ta in &graph.test_assertions {
                st.execute(params![
                    fingerprint,
                    ta.test_id,
                    ta.test_name,
                    ta.file,
                    ta.line,
                    ta.real_assert_count,
                    ta.mock_verify_count,
                    ta.classification
                ])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_security_rules (fingerprint, file, line, http_method, pattern, rule) VALUES (?1,?2,?3,?4,?5,?6)",
            )?;
            for sr in &graph.security_rules {
                st.execute(params![fingerprint, sr.file, sr.line, sr.http_method, sr.pattern, sr.rule])?;
            }
        }
        {
            let mut st = tx.prepare_cached(
                "INSERT INTO fact_http_clients (fingerprint, callable_id, callable_name, file, line, method, route) VALUES (?1,?2,?3,?4,?5,?6,?7)",
            )?;
            for hc in &graph.http_client_calls {
                st.execute(params![fingerprint, hc.callable_id, hc.callable_name, hc.file, hc.line, hc.method, hc.route])?;
            }
        }

        tx.commit()?;
        let _ = self.prune_old_snapshots(Some(fingerprint), max_cached_snapshots(), false);
        Ok(())
    }

    pub fn prune_old_snapshots(
        &mut self,
        keep_fingerprint: Option<&str>,
        max_snapshots: usize,
        purge_old_versions_immediately: bool,
    ) -> Result<(usize, usize)> {
        let max_keep = max_snapshots.max(1);
        let stale_fps: Vec<String> = {
            let mut stmt = self.conn.prepare(
                "SELECT fingerprint, engine_version FROM snapshot_meta ORDER BY updated_at DESC",
            )?;
            let all_fps: Vec<(String, String)> = stmt
                .query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))?
                .flatten()
                .collect();
            let mut kept = 0usize;
            let mut to_drop = Vec::new();
            for (fp, ev) in all_fps {
                if purge_old_versions_immediately && ev != ENGINE_VERSION && keep_fingerprint != Some(fp.as_str()) {
                    to_drop.push(fp);
                    continue;
                }
                if keep_fingerprint == Some(fp.as_str()) {
                    kept += 1;
                    continue;
                }
                if kept < max_keep {
                    kept += 1;
                } else {
                    to_drop.push(fp);
                }
            }
            to_drop
        };

        let mut dropped_snaps = 0usize;
        let mut dropped_extracts = 0usize;
        let now = now_ms();
        let tx = self.conn.transaction()?;
        for fp in &stale_fps {
            for tbl in FACT_TABLES {
                tx.execute(&format!("DELETE FROM {tbl} WHERE fingerprint = ?1"), params![fp])?;
            }
            tx.execute("DELETE FROM snapshot_meta WHERE fingerprint = ?1", params![fp])?;
            tx.execute("DELETE FROM git_snapshot_index WHERE fingerprint = ?1", params![fp])?;
            dropped_snaps += 1;
        }
        tx.execute(
            "DELETE FROM git_snapshot_index WHERE fingerprint NOT IN (SELECT fingerprint FROM snapshot_meta)",
            [],
        )?;

        if purge_old_versions_immediately {
            dropped_extracts += tx.execute(
                "DELETE FROM file_extract_cache WHERE engine_version != ?1",
                params![ENGINE_VERSION],
            )?;
        } else {
            let cutoff = now.saturating_sub(LEGACY_EXTRACT_GRACE_MS);
            dropped_extracts += tx.execute(
                "DELETE FROM file_extract_cache WHERE engine_version != ?1 AND updated_at < ?2",
                params![ENGINE_VERSION, cutoff],
            )?;
        }

        let cur_count: i64 = tx.query_row(
            "SELECT COUNT(*) FROM file_extract_cache WHERE engine_version = ?1",
            params![ENGINE_VERSION],
            |r| r.get(0),
        )?;
        if cur_count as usize > DEFAULT_MAX_FILE_EXTRACTS {
            let excess = (cur_count as usize) - DEFAULT_MAX_FILE_EXTRACTS;
            dropped_extracts += tx.execute(
                "DELETE FROM file_extract_cache WHERE rowid IN (
                    SELECT rowid FROM file_extract_cache WHERE engine_version = ?1
                    ORDER BY updated_at ASC LIMIT ?2
                )",
                params![ENGINE_VERSION, excess as i64],
            )?;
        }
        tx.commit()?;

        if dropped_snaps > 0 || dropped_extracts > 0 {
            let _ = self.conn.execute_batch("PRAGMA incremental_vacuum(2000);");
        }
        Ok((dropped_snaps, dropped_extracts))
    }

    pub fn run_cache_gc(&mut self, keep_snapshots: usize, purge_old_versions: bool) -> Result<Value> {
        let p = PathBuf::from(&self.path);
        let before_bytes = fs::metadata(&p).map(|m| m.len()).unwrap_or(0);
        let (dropped_snaps, dropped_extracts) =
            self.prune_old_snapshots(None, keep_snapshots.max(1), purge_old_versions)?;
        let _ = self.conn.execute_batch("PRAGMA wal_checkpoint(TRUNCATE); VACUUM; PRAGMA wal_checkpoint(TRUNCATE);");
        let after_bytes = fs::metadata(&p).map(|m| m.len()).unwrap_or(0);
        let snaps_kept: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM snapshot_meta", [], |r| r.get(0))
            .unwrap_or(0);
        let extracts_kept: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM file_extract_cache", [], |r| r.get(0))
            .unwrap_or(0);
        let to_mb = |b: u64| ((b as f64) / 1_048_576.0 * 100.0).round() / 100.0;
        Ok(json!({
            "path": self.path,
            "engine_version": ENGINE_VERSION,
            "before_mb": to_mb(before_bytes),
            "after_mb": to_mb(after_bytes),
            "reclaimed_mb": to_mb(before_bytes.saturating_sub(after_bytes)),
            "snapshots_evicted": dropped_snaps,
            "snapshots_kept": snaps_kept,
            "extracts_evicted": dropped_extracts,
            "extracts_kept": extracts_kept,
        }))
    }

    fn row_to_symbol(r: &rusqlite::Row<'_>) -> rusqlite::Result<SymbolNode> {
        let lang_str: String = r.get(4)?;
        let ann_j: Option<String> = r.get(11)?;
        let g_j: Option<String> = r.get(12)?;
        let ep_j: Option<String> = r.get(13)?;
        Ok(SymbolNode {
            id: r.get(0)?,
            name: r.get(1)?,
            qualified_name: r.get(2)?,
            kind: r.get(3)?,
            language: LanguageId::from_str_opt(&lang_str).unwrap_or(LanguageId::Java),
            file: r.get(5)?,
            start_line: r.get(6)?,
            end_line: r.get(7)?,
            exported: r.get::<_, i32>(8)? != 0,
            container: r.get(9)?,
            signature: r.get(10)?,
            annotations: ann_j.and_then(|s| serde_json::from_str(&s).ok()).unwrap_or_default(),
            guards: g_j.and_then(|s| serde_json::from_str(&s).ok()).unwrap_or_default(),
            entrypoint: ep_j.and_then(|s| serde_json::from_str::<EntrypointMeta>(&s).ok()),
        })
    }

    pub fn get_snapshot_graph(&self, fingerprint: &str) -> Result<Option<ProjectGraph>> {
        let meta_row: Option<(String, String, String)> = self
            .conn
            .query_row(
                "SELECT root, languages_json, adapters_json FROM snapshot_meta WHERE fingerprint = ?1 AND engine_version = ?2",
                params![fingerprint, ENGINE_VERSION],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        let Some((root, langs_j, adapters_j)) = meta_row else {
            return Ok(None);
        };

        let mut g = ProjectGraph {
            root,
            languages: serde_json::from_str(&langs_j)?,
            adapters: serde_json::from_str(&adapters_j)?,
            ..Default::default()
        };

        {
            let mut st = self.conn.prepare(
                "SELECT path, language, is_test FROM fact_files WHERE fingerprint = ?1 ORDER BY path",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                let p: String = r.get(0)?;
                let l_str: String = r.get(1)?;
                let is_t: i32 = r.get(2)?;
                let l = LanguageId::from_str_opt(&l_str).unwrap_or(LanguageId::Java);
                g.file_languages.insert(p.clone(), l);
                if is_t != 0 {
                    g.test_files.push(p.clone());
                }
                g.files.push(p);
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT id, name, qualified_name, kind, language, file, start_line, end_line, exported, container, signature, annotations_json, guards_json, entrypoint_json
                 FROM fact_symbols WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.symbols.push(Self::row_to_symbol(r)?);
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT from_id, to_id, file, line, confidence, callee_text FROM fact_calls WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.calls.push(CallEdge {
                    from_id: r.get(0)?,
                    to_id: r.get(1)?,
                    file: r.get(2)?,
                    line: r.get(3)?,
                    confidence: r.get(4)?,
                    callee_text: r.get(5)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT from_file, to_file, specifier, line, language FROM fact_imports WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                let ls: String = r.get(4)?;
                g.imports.push(ImportEdge {
                    from_file: r.get(0)?,
                    to_file: r.get(1)?,
                    specifier: r.get(2)?,
                    line: r.get(3)?,
                    language: LanguageId::from_str_opt(&ls).unwrap_or(LanguageId::Java),
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT callable_id, state_id, access, file, line, confidence FROM fact_states WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.state_edges.push(StateEdge {
                    callable_id: r.get(0)?,
                    state_id: r.get(1)?,
                    access: r.get(2)?,
                    file: r.get(3)?,
                    line: r.get(4)?,
                    confidence: r.get(5)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT test_file, test_id, target_file, target_symbol_id, target_name, mechanism, line, confidence FROM fact_mocks WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.mocks.push(MockEdge {
                    test_file: r.get(0)?,
                    test_id: r.get(1)?,
                    target_file: r.get(2)?,
                    target_symbol_id: r.get(3)?,
                    target_name: r.get(4)?,
                    mechanism: r.get(5)?,
                    line: r.get(6)?,
                    confidence: r.get(7)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT from_id, file, line, callee_text, reason FROM fact_unresolved WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.unresolved_calls.push(UnresolvedCall {
                    from_id: r.get(0)?,
                    file: r.get(1)?,
                    line: r.get(2)?,
                    callee_text: r.get(3)?,
                    reason: r.get(4)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT kind, callable_id, callable_name, file, line, detail, confidence FROM fact_exec_boundaries WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.exec_boundaries.push(ExecBoundaryFact {
                    kind: r.get(0)?,
                    callable_id: r.get(1)?,
                    callable_name: r.get(2)?,
                    file: r.get(3)?,
                    line: r.get(4)?,
                    detail: r.get(5)?,
                    confidence: r.get(6)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT test_id, test_name, file, line, real_assert_count, mock_verify_count, classification FROM fact_test_assertions WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.test_assertions.push(TestAssertionFact {
                    test_id: r.get(0)?,
                    test_name: r.get(1)?,
                    file: r.get(2)?,
                    line: r.get(3)?,
                    real_assert_count: r.get(4)?,
                    mock_verify_count: r.get(5)?,
                    classification: r.get(6)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT file, line, http_method, pattern, rule FROM fact_security_rules WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.security_rules.push(SecurityRuleFact {
                    file: r.get(0)?,
                    line: r.get(1)?,
                    http_method: r.get(2)?,
                    pattern: r.get(3)?,
                    rule: r.get(4)?,
                });
            }
        }
        {
            let mut st = self.conn.prepare(
                "SELECT callable_id, callable_name, file, line, method, route FROM fact_http_clients WHERE fingerprint = ?1",
            )?;
            let mut rows = st.query(params![fingerprint])?;
            while let Some(r) = rows.next()? {
                g.http_client_calls.push(HttpClientCall {
                    callable_id: r.get(0)?,
                    callable_name: r.get(1)?,
                    file: r.get(2)?,
                    line: r.get(3)?,
                    method: r.get(4)?,
                    route: r.get(5)?,
                });
            }
        }

        Ok(Some(g))
    }

    // --- O(log N) Point-Lookup Queries (NO full graph deserialization!) ---

    pub fn query_symbols_by_name(&self, fingerprint: &str, name: &str, file: Option<&str>) -> Vec<SymbolNode> {
        let mut out = Vec::new();
        let sql = if file.is_some() {
            "SELECT id, name, qualified_name, kind, language, file, start_line, end_line, exported, container, signature, annotations_json, guards_json, entrypoint_json
             FROM fact_symbols WHERE fingerprint = ?1 AND file = ?2 AND (id = ?3 OR qualified_name = ?3 OR name = ?3 OR qualified_name LIKE ?4) LIMIT 30"
        } else {
            "SELECT id, name, qualified_name, kind, language, file, start_line, end_line, exported, container, signature, annotations_json, guards_json, entrypoint_json
             FROM fact_symbols WHERE fingerprint = ?1 AND (id = ?2 OR qualified_name = ?2 OR name = ?2 OR qualified_name LIKE ?3) LIMIT 30"
        };
        let suffix_like = format!("%.{}", name);
        if let Ok(mut st) = self.conn.prepare(sql) {
            let rows_res = if let Some(f) = file {
                st.query(params![fingerprint, f, name, suffix_like])
            } else {
                st.query(params![fingerprint, name, suffix_like])
            };
            if let Ok(mut rows) = rows_res {
                while let Ok(Some(r)) = rows.next() {
                    if let Ok(sym) = Self::row_to_symbol(r) {
                        out.push(sym);
                    }
                }
            }
        }
        out
    }

    pub fn query_symbol_by_id(&self, fingerprint: &str, id: &str) -> Option<SymbolNode> {
        self.conn
            .query_row(
                "SELECT id, name, qualified_name, kind, language, file, start_line, end_line, exported, container, signature, annotations_json, guards_json, entrypoint_json
                 FROM fact_symbols WHERE fingerprint = ?1 AND id = ?2 LIMIT 1",
                params![fingerprint, id],
                Self::row_to_symbol,
            )
            .optional()
            .ok()
            .flatten()
    }

    pub fn query_symbols_by_file(&self, fingerprint: &str, file: &str) -> Vec<SymbolNode> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT id, name, qualified_name, kind, language, file, start_line, end_line, exported, container, signature, annotations_json, guards_json, entrypoint_json
             FROM fact_symbols WHERE fingerprint = ?1 AND file = ?2",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, file]) {
                while let Ok(Some(r)) = rows.next() {
                    if let Ok(sym) = Self::row_to_symbol(r) {
                        out.push(sym);
                    }
                }
            }
        }
        out
    }

    pub fn query_callers_of(&self, fingerprint: &str, to_id: &str, limit: usize) -> Vec<CallEdge> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT from_id, to_id, file, line, confidence, callee_text FROM fact_calls WHERE fingerprint = ?1 AND to_id = ?2 LIMIT ?3",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, to_id, limit as i64]) {
                while let Ok(Some(r)) = rows.next() {
                    if let (Ok(from_id), Ok(to_id), Ok(file), Ok(line), Ok(confidence), Ok(callee_text)) =
                        (r.get(0), r.get(1), r.get(2), r.get(3), r.get(4), r.get(5))
                    {
                        out.push(CallEdge { from_id, to_id, file, line, confidence, callee_text });
                    }
                }
            }
        }
        out
    }

    pub fn query_callees_of(&self, fingerprint: &str, from_id: &str, limit: usize) -> Vec<CallEdge> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT from_id, to_id, file, line, confidence, callee_text FROM fact_calls WHERE fingerprint = ?1 AND from_id = ?2 ORDER BY line ASC LIMIT ?3",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, from_id, limit as i64]) {
                while let Ok(Some(r)) = rows.next() {
                    if let (Ok(from_id), Ok(to_id), Ok(file), Ok(line), Ok(confidence), Ok(callee_text)) =
                        (r.get(0), r.get(1), r.get(2), r.get(3), r.get(4), r.get(5))
                    {
                        out.push(CallEdge { from_id, to_id, file, line, confidence, callee_text });
                    }
                }
            }
        }
        out
    }

    pub fn query_mocks_for_symbol(&self, fingerprint: &str, sym_id: &str, sym_file: &str, container: Option<&str>) -> Vec<MockEdge> {
        let mut out = Vec::new();
        let mut st = match self.conn.prepare(
            "SELECT test_file, test_id, target_file, target_symbol_id, target_name, mechanism, line, confidence
             FROM fact_mocks WHERE fingerprint = ?1 AND (target_symbol_id = ?2 OR target_file = ?3 OR (?4 IS NOT NULL AND target_name = ?4))",
        ) {
            Ok(s) => s,
            Err(_) => return out,
        };
        if let Ok(mut rows) = st.query(params![fingerprint, sym_id, sym_file, container]) {
            while let Ok(Some(r)) = rows.next() {
                if let (Ok(test_file), Ok(test_id), Ok(target_file), Ok(target_symbol_id), Ok(target_name), Ok(mechanism), Ok(line), Ok(confidence)) =
                    (r.get(0), r.get(1), r.get(2), r.get(3), r.get(4), r.get(5), r.get(6), r.get(7))
                {
                    out.push(MockEdge { test_file, test_id, target_file, target_symbol_id, target_name, mechanism, line, confidence });
                }
            }
        }
        out
    }

    pub fn query_states_for_callable(&self, fingerprint: &str, callable_id: &str) -> Vec<StateEdge> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT callable_id, state_id, access, file, line, confidence FROM fact_states WHERE fingerprint = ?1 AND callable_id = ?2 LIMIT 50",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, callable_id]) {
                while let Ok(Some(r)) = rows.next() {
                    if let (Ok(callable_id), Ok(state_id), Ok(access), Ok(file), Ok(line), Ok(confidence)) =
                        (r.get(0), r.get(1), r.get(2), r.get(3), r.get(4), r.get(5))
                    {
                        out.push(StateEdge { callable_id, state_id, access, file, line, confidence });
                    }
                }
            }
        }
        out
    }

    pub fn query_test_assertion_by_id(&self, fingerprint: &str, test_id: &str) -> Option<TestAssertionFact> {
        self.conn
            .query_row(
                "SELECT test_id, test_name, file, line, real_assert_count, mock_verify_count, classification
                 FROM fact_test_assertions WHERE fingerprint = ?1 AND test_id = ?2 LIMIT 1",
                params![fingerprint, test_id],
                |r| {
                    Ok(TestAssertionFact {
                        test_id: r.get(0)?,
                        test_name: r.get(1)?,
                        file: r.get(2)?,
                        line: r.get(3)?,
                        real_assert_count: r.get(4)?,
                        mock_verify_count: r.get(5)?,
                        classification: r.get(6)?,
                    })
                },
            )
            .optional()
            .ok()
            .flatten()
    }

    pub fn query_exec_boundaries_for_callable(&self, fingerprint: &str, callable_id: &str) -> Vec<ExecBoundaryFact> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT kind, callable_id, callable_name, file, line, detail, confidence FROM fact_exec_boundaries WHERE fingerprint = ?1 AND callable_id = ?2",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, callable_id]) {
                while let Ok(Some(r)) = rows.next() {
                    if let (Ok(kind), Ok(callable_id), Ok(callable_name), Ok(file), Ok(line), Ok(detail), Ok(confidence)) =
                        (r.get(0), r.get(1), r.get(2), r.get(3), r.get(4), r.get(5), r.get(6))
                    {
                        out.push(ExecBoundaryFact { kind, callable_id, callable_name, file, line, detail, confidence });
                    }
                }
            }
        }
        out
    }

    pub fn query_imports_from_file(&self, fingerprint: &str, from_file: &str) -> Vec<String> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT DISTINCT to_file FROM fact_imports WHERE fingerprint = ?1 AND from_file = ?2",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, from_file]) {
                while let Ok(Some(r)) = rows.next() {
                    if let Ok(f) = r.get(0) {
                        out.push(f);
                    }
                }
            }
        }
        out
    }

    pub fn query_test_importers_of_file(&self, fingerprint: &str, target_file: &str) -> Vec<String> {
        let mut out = Vec::new();
        if let Ok(mut st) = self.conn.prepare(
            "SELECT DISTINCT i.from_file FROM fact_imports i
             JOIN fact_files f ON f.fingerprint = i.fingerprint AND f.path = i.from_file
             WHERE i.fingerprint = ?1 AND i.to_file = ?2 AND f.is_test = 1 ORDER BY i.from_file",
        ) {
            if let Ok(mut rows) = st.query(params![fingerprint, target_file]) {
                while let Ok(Some(r)) = rows.next() {
                    if let Ok(f) = r.get(0) {
                        out.push(f);
                    }
                }
            }
        }
        out
    }

    pub fn query_is_test_file(&self, fingerprint: &str, file: &str) -> bool {
        self.conn
            .query_row(
                "SELECT is_test FROM fact_files WHERE fingerprint = ?1 AND path = ?2 LIMIT 1",
                params![fingerprint, file],
                |r| r.get::<_, i32>(0),
            )
            .optional()
            .ok()
            .flatten()
            .unwrap_or(0)
            != 0
    }

    // --- L3 Idempotent Verification Receipts ---
    pub fn get_verify_receipt(&self, key: &str) -> Option<String> {
        self.conn
            .query_row(
                "SELECT receipt_json FROM verify_receipts WHERE receipt_key = ?1",
                params![key],
                |r| r.get(0),
            )
            .optional()
            .ok()
            .flatten()
    }

    pub fn set_verify_receipt(&self, key: &str, json: &str) -> Result<()> {
        self.conn.execute(
            "INSERT INTO verify_receipts (receipt_key, receipt_json, updated_at) VALUES (?1, ?2, ?3)
             ON CONFLICT(receipt_key) DO UPDATE SET receipt_json = excluded.receipt_json, updated_at = excluded.updated_at",
            params![key, json, now_ms()],
        )?;
        Ok(())
    }

    // --- Incremental Per-File Blake3 Extract Cache (Targeted + Zlib-rs Compressed) ---
    pub fn load_file_extracts_for(
        &self,
        lang: &str,
        needed: &[(String, String)],
    ) -> FxHashMap<(String, String), String> {
        if needed.is_empty() {
            return FxHashMap::default();
        }
        let mut raw_hits: Vec<(String, String, Vec<u8>)> = Vec::with_capacity(needed.len().min(4096));
        let Ok(mut stmt) = self.conn.prepare(
            "SELECT extract_json FROM file_extract_cache
             WHERE engine_version = ?1 AND lang = ?2 AND rel_path = ?3 AND blob_sha = ?4",
        ) else {
            return FxHashMap::default();
        };
        for (rel_path, blob_sha) in needed {
            let res: rusqlite::Result<Option<Vec<u8>>> = stmt
                .query_row(params![ENGINE_VERSION, lang, rel_path, blob_sha], |r| {
                    match r.get_ref(0)? {
                        ValueRef::Blob(b) => Ok(b.to_vec()),
                        ValueRef::Text(t) => Ok(t.to_vec()),
                        _ => Ok(Vec::new()),
                    }
                })
                .optional();
            if let Ok(Some(bytes)) = res {
                if !bytes.is_empty() {
                    raw_hits.push((rel_path.clone(), blob_sha.clone(), bytes));
                }
            }
        }
        drop(stmt);

        raw_hits
            .into_par_iter()
            .filter_map(|(rp, sha, bytes)| {
                decompress_extract_bytes(&bytes).map(|json| ((rp, sha), json))
            })
            .collect()
    }

    pub fn save_file_extracts(&mut self, lang: &str, entries: &[(String, String, String)]) -> Result<()> {
        if entries.is_empty() {
            return Ok(());
        }
        let compressed: Vec<(&str, &str, Vec<u8>)> = entries
            .par_iter()
            .map(|(rp, sha, json)| (rp.as_str(), sha.as_str(), compress_extract_payload(json)))
            .collect();
        let ts = now_ms();
        let tx = self.conn.transaction()?;
        {
            let mut stmt = tx.prepare(
                "INSERT OR REPLACE INTO file_extract_cache (engine_version, lang, rel_path, blob_sha, extract_json, updated_at)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
            )?;
            for (rel_path, blob_sha, blob) in &compressed {
                stmt.execute(params![ENGINE_VERSION, lang, rel_path, blob_sha, blob, ts])?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    // --- Sentinel Token-Based Evidence Ledger ---
    pub fn put_evidence_token(
        &self,
        token_id: &str,
        root: &str,
        head_sha: Option<&str>,
        dirty_hash: &str,
        tool: &str,
        parent_token: Option<&str>,
        summary_json: &str,
    ) -> Result<()> {
        self.conn.execute(
            "INSERT OR REPLACE INTO evidence_tokens (token_id, root, head_sha, dirty_hash, tool, parent_token, summary_json, created_at)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
            params![token_id, root, head_sha, dirty_hash, tool, parent_token, summary_json, now_ms()],
        )?;
        Ok(())
    }

    pub fn get_evidence_token(&self, token_id: &str) -> Option<(String, Option<String>, String, String, Option<String>, String)> {
        self.conn
            .query_row(
                "SELECT root, head_sha, dirty_hash, tool, parent_token, summary_json FROM evidence_tokens WHERE token_id = ?1",
                params![token_id],
                |r| {
                    Ok((
                        r.get::<_, String>(0)?,
                        r.get::<_, Option<String>>(1)?,
                        r.get::<_, String>(2)?,
                        r.get::<_, String>(3)?,
                        r.get::<_, Option<String>>(4)?,
                        r.get::<_, String>(5)?,
                    ))
                },
            )
            .optional()
            .ok()
            .flatten()
    }

    pub fn list_snapshot_evidence_tokens(
        &self,
        root: &str,
        head_sha: Option<&str>,
        dirty_hash: &str,
    ) -> Vec<(String, String, Option<String>, String)> {
        let mut out = Vec::new();
        let sql = if head_sha.is_some() {
            "SELECT token_id, tool, parent_token, summary_json FROM evidence_tokens
             WHERE root = ?1 AND head_sha = ?2 AND dirty_hash = ?3 ORDER BY created_at DESC LIMIT 30"
        } else {
            "SELECT token_id, tool, parent_token, summary_json FROM evidence_tokens
             WHERE root = ?1 AND head_sha IS NULL AND dirty_hash = ?2 ORDER BY created_at DESC LIMIT 30"
        };
        let Ok(mut stmt) = self.conn.prepare(sql) else {
            return out;
        };
        let map_row = |r: &rusqlite::Row<'_>| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, Option<String>>(2)?,
                r.get::<_, String>(3)?,
            ))
        };
        if let Some(h) = head_sha {
            if let Ok(rows) = stmt.query_map(params![root, h, dirty_hash], map_row) {
                for r in rows.flatten() {
                    out.push(r);
                }
            }
        } else if let Ok(rows) = stmt.query_map(params![root, dirty_hash], map_row) {
            for r in rows.flatten() {
                out.push(r);
            }
        }
        out
    }
}
