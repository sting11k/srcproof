use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::{Value, json};
use std::env;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

#[derive(Debug, Clone)]
pub struct SembleHit {
    pub file_path: String,
    pub start_line: u32,
    pub end_line: u32,
    pub score: f64,
}

#[derive(Debug, Clone)]
pub struct SembleQueryOutput {
    pub hits: Vec<SembleHit>,
    pub transport: &'static str, // "semble-mcp" | "semble-cli"
    pub elapsed_ms: u64,
}

#[derive(Debug, Deserialize)]
struct RawSembleResponse {
    #[serde(default)]
    results: Vec<RawSembleHit>,
}

#[derive(Debug, Deserialize)]
struct RawSembleHit {
    file_path: String,
    start_line: u32,
    end_line: u32,
    #[serde(default)]
    score: f64,
}

static PERSISTENT_MCP_ENABLED: AtomicBool = AtomicBool::new(false);
static SIDECAR: OnceLock<Mutex<Option<SembleMcpSidecar>>> = OnceLock::new();

/// Enable the lazy persistent `semble` MCP stdio sidecar (intended for long-lived `srcproof mcp` server mode).
pub fn enable_persistent_semble() {
    PERSISTENT_MCP_ENABLED.store(true, Ordering::Relaxed);
}

/// Cleanly close the `semble` sidecar child stdin and wait for exit so zero orphan processes remain.
pub fn shutdown_semble_sidecar() {
    if let Some(lock) = SIDECAR.get() {
        if let Ok(mut guard) = lock.lock() {
            if let Some(mut sidecar) = guard.take() {
                sidecar.shutdown();
            }
        }
    }
}

/// Locate the optional `semble` binary (`SRCPROOF_SEMBLE_BIN`, then `PATH`, then `~/.local/bin/semble`).
/// Set `SRCPROOF_SEMBLE_BIN=none` to explicitly disable the bridge.
pub fn find_semble_bin() -> Option<PathBuf> {
    if let Ok(raw) = env::var("SRCPROOF_SEMBLE_BIN") {
        let trimmed = raw.trim();
        if trimmed.is_empty()
            || trimmed.eq_ignore_ascii_case("none")
            || trimmed.eq_ignore_ascii_case("off")
            || trimmed == "0"
        {
            return None;
        }
        let p = PathBuf::from(trimmed);
        return p.is_file().then_some(p);
    }

    let bin_name = if cfg!(windows) { "semble.exe" } else { "semble" };
    if let Some(paths) = env::var_os("PATH") {
        for dir in env::split_paths(&paths) {
            let candidate = dir.join(bin_name);
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }

    if let Some(home) = env::var_os("HOME") {
        let local_bin = PathBuf::from(home).join(".local").join("bin").join(bin_name);
        if local_bin.is_file() {
            return Some(local_bin);
        }
    }
    None
}

pub fn semble_available() -> bool {
    find_semble_bin().is_some()
}

fn normalize_rel_path(raw: &str) -> String {
    let slash = raw.replace('\\', "/");
    slash.trim_start_matches("./").to_string()
}

fn parse_semble_json(raw: &str) -> Result<Vec<SembleHit>> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let parsed: RawSembleResponse = serde_json::from_str(trimmed)
        .with_context(|| format!("failed to parse semble JSON output: {}", &trimmed[..trimmed.len().min(200)]))?;
    Ok(parsed
        .results
        .into_iter()
        .map(|h| SembleHit {
            file_path: normalize_rel_path(&h.file_path),
            start_line: h.start_line.max(1),
            end_line: h.end_line.max(h.start_line.max(1)),
            score: h.score,
        })
        .collect())
}

struct SembleMcpSidecar {
    bin: PathBuf,
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl SembleMcpSidecar {
    fn spawn(bin: &Path) -> Result<Self> {
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .with_context(|| format!("failed to spawn semble MCP sidecar at {}", bin.display()))?;
        let stdin = child.stdin.take().context("semble stdin missing")?;
        let stdout = child.stdout.take().context("semble stdout missing")?;
        let mut sidecar = Self {
            bin: bin.to_path_buf(),
            child,
            stdin: Some(stdin),
            stdout: BufReader::new(stdout),
            next_id: 1,
        };
        sidecar.initialize()?;
        Ok(sidecar)
    }

    fn send_json(&mut self, msg: &Value) -> Result<()> {
        let stdin = self.stdin.as_mut().context("semble stdin already closed")?;
        let line = serde_json::to_string(msg)?;
        stdin.write_all(line.as_bytes())?;
        stdin.write_all(b"\n")?;
        stdin.flush()?;
        Ok(())
    }

    fn read_response_for_id(&mut self, expected_id: u64) -> Result<Value> {
        let mut buf = String::new();
        for _ in 0..64 {
            buf.clear();
            let n = self.stdout.read_line(&mut buf)?;
            if n == 0 {
                bail!("semble MCP sidecar closed stdout unexpectedly");
            }
            let trimmed = buf.trim();
            if trimmed.is_empty() {
                continue;
            }
            let Ok(val) = serde_json::from_str::<Value>(trimmed) else {
                continue;
            };
            if val.get("id").and_then(|v| v.as_u64()) == Some(expected_id) {
                return Ok(val);
            }
        }
        bail!("semble MCP sidecar did not return response for request id {expected_id}");
    }

    fn initialize(&mut self) -> Result<()> {
        let id = self.next_id;
        self.next_id += 1;
        self.send_json(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": {
                    "name": "srcproof-semble-bridge",
                    "version": env!("CARGO_PKG_VERSION")
                }
            }
        }))?;
        let resp = self.read_response_for_id(id)?;
        if let Some(err) = resp.get("error") {
            bail!("semble MCP initialize failed: {err}");
        }
        self.send_json(&json!({
            "jsonrpc": "2.0",
            "method": "notifications/initialized",
            "params": {}
        }))?;
        Ok(())
    }

    fn call_tool(&mut self, tool_name: &str, arguments: Value) -> Result<Vec<SembleHit>> {
        let id = self.next_id;
        self.next_id += 1;
        self.send_json(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "tools/call",
            "params": {
                "name": tool_name,
                "arguments": arguments
            }
        }))?;
        let resp = self.read_response_for_id(id)?;
        if let Some(err) = resp.get("error") {
            bail!("semble MCP error: {err}");
        }
        let result = resp.get("result").context("missing result in semble MCP response")?;
        if result.get("isError").and_then(|v| v.as_bool()).unwrap_or(false) {
            let msg = result
                .pointer("/content/0/text")
                .and_then(|v| v.as_str())
                .unwrap_or("unknown semble tool error");
            bail!("semble MCP tool error: {msg}");
        }
        let text = result
            .pointer("/content/0/text")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        parse_semble_json(text)
    }

    fn shutdown(&mut self) {
        self.stdin.take(); // Drop closes stdin -> semble exits cleanly on EOF
        let _ = self.child.wait();
    }
}

impl Drop for SembleMcpSidecar {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn call_sidecar(bin: &Path, tool_name: &str, arguments: Value) -> Result<Vec<SembleHit>> {
    let lock = SIDECAR.get_or_init(|| Mutex::new(None));
    let mut guard = lock
        .lock()
        .map_err(|_| anyhow::anyhow!("semble sidecar mutex poisoned"))?;

    // Respawn if binary path changed or sidecar not yet started
    let needs_spawn = match guard.as_ref() {
        Some(sc) => sc.bin != bin,
        None => true,
    };
    if needs_spawn {
        if let Some(mut old) = guard.take() {
            old.shutdown();
        }
        *guard = Some(SembleMcpSidecar::spawn(bin)?);
    }

    let first_try = guard
        .as_mut()
        .expect("sidecar spawned")
        .call_tool(tool_name, arguments.clone());
    match first_try {
        Ok(hits) => Ok(hits),
        Err(_) => {
            // One transparent restart if child exited or pipe broke
            if let Some(mut dead) = guard.take() {
                dead.shutdown();
            }
            let mut fresh = SembleMcpSidecar::spawn(bin)?;
            let res = fresh.call_tool(tool_name, arguments);
            *guard = Some(fresh);
            res
        }
    }
}

fn call_cli_search(
    bin: &Path,
    root: &Path,
    query: &str,
    top_k: usize,
    content: Option<&str>,
) -> Result<Vec<SembleHit>> {
    let mut cmd = Command::new(bin);
    cmd.arg("search")
        .arg("--format")
        .arg("json")
        .arg("--max-snippet-lines")
        .arg("0")
        .arg("-k")
        .arg(top_k.to_string());
    if let Some(ct) = content {
        cmd.arg("--content").arg(ct);
    }
    cmd.arg("--").arg(query).arg(root);
    let out = cmd
        .output()
        .with_context(|| format!("failed to execute {}", bin.display()))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        bail!("semble search exited with {}: {}", out.status, stderr.trim());
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_semble_json(&stdout)
}

fn call_cli_related(
    bin: &Path,
    root: &Path,
    file_path: &str,
    line: u32,
    top_k: usize,
    content: Option<&str>,
) -> Result<Vec<SembleHit>> {
    let mut cmd = Command::new(bin);
    cmd.arg("find-related")
        .arg("--format")
        .arg("json")
        .arg("--max-snippet-lines")
        .arg("0")
        .arg("-k")
        .arg(top_k.to_string());
    if let Some(ct) = content {
        cmd.arg("--content").arg(ct);
    }
    cmd.arg("--").arg(file_path).arg(line.to_string()).arg(root);
    let out = cmd
        .output()
        .with_context(|| format!("failed to execute {}", bin.display()))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        bail!("semble find-related exited with {}: {}", out.status, stderr.trim());
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_semble_json(&stdout)
}

pub fn query_semble_search(
    root: &Path,
    query: &str,
    top_k: usize,
    content: Option<&str>,
) -> Result<SembleQueryOutput> {
    let bin = find_semble_bin().ok_or_else(|| {
        anyhow::anyhow!(
            "semble binary not found on PATH (or ~/.local/bin/semble). Install with `uv tool install 'semble[mcp]'` or set SRCPROOF_SEMBLE_BIN."
        )
    })?;
    let t0 = Instant::now();
    if PERSISTENT_MCP_ENABLED.load(Ordering::Relaxed) {
        let mut args = json!({
            "query": query,
            "repo": root.to_string_lossy(),
            "top_k": top_k.max(1),
            "max_snippet_lines": 0
        });
        if let Some(ct) = content {
            args["content"] = json!(ct);
        }
        if let Ok(hits) = call_sidecar(&bin, "search", args) {
            return Ok(SembleQueryOutput {
                hits,
                transport: "semble-mcp",
                elapsed_ms: t0.elapsed().as_millis() as u64,
            });
        }
    }
    let hits = call_cli_search(&bin, root, query, top_k.max(1), content)?;
    Ok(SembleQueryOutput {
        hits,
        transport: "semble-cli",
        elapsed_ms: t0.elapsed().as_millis() as u64,
    })
}

pub fn query_semble_related(
    root: &Path,
    file_path: &str,
    line: u32,
    top_k: usize,
    content: Option<&str>,
) -> Result<SembleQueryOutput> {
    let bin = find_semble_bin().ok_or_else(|| {
        anyhow::anyhow!(
            "semble binary not found on PATH (or ~/.local/bin/semble). Install with `uv tool install 'semble[mcp]'` or set SRCPROOF_SEMBLE_BIN."
        )
    })?;
    let t0 = Instant::now();
    if PERSISTENT_MCP_ENABLED.load(Ordering::Relaxed) {
        let mut args = json!({
            "file_path": file_path,
            "line": line.max(1),
            "repo": root.to_string_lossy(),
            "top_k": top_k.max(1),
            "max_snippet_lines": 0
        });
        if let Some(ct) = content {
            args["content"] = json!(ct);
        }
        if let Ok(hits) = call_sidecar(&bin, "find_related", args) {
            return Ok(SembleQueryOutput {
                hits,
                transport: "semble-mcp",
                elapsed_ms: t0.elapsed().as_millis() as u64,
            });
        }
    }
    let hits = call_cli_related(&bin, root, file_path, line.max(1), top_k.max(1), content)?;
    Ok(SembleQueryOutput {
        hits,
        transport: "semble-cli",
        elapsed_ms: t0.elapsed().as_millis() as u64,
    })
}
