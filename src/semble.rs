use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::{Value, json};
use std::env;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver};
use std::sync::{Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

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

const DEFAULT_SEMBLE_TIMEOUT_MS: u64 = 20_000;
const SHUTDOWN_GRACE_MS: u64 = 1_500;

fn semble_timeout() -> Duration {
    let ms = env::var("SRCPROOF_SEMBLE_TIMEOUT_MS")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .map(|n| n.clamp(100, 120_000))
        .unwrap_or(DEFAULT_SEMBLE_TIMEOUT_MS);
    Duration::from_millis(ms)
}

/// Enable the lazy persistent `semble` MCP stdio sidecar (intended for long-lived `srcproof mcp` server mode).
pub fn enable_persistent_semble() {
    PERSISTENT_MCP_ENABLED.store(true, Ordering::Relaxed);
}

/// Cleanly close the `semble` sidecar child stdin and wait (bounded) so zero orphan or hung processes remain.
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
    rx: Receiver<Option<String>>,
    next_id: u64,
}

fn kill_process_tree(child: &mut Child) {
    #[cfg(unix)]
    {
        let pid = child.id() as libc::pid_t;
        if pid > 0 {
            unsafe {
                libc::kill(-pid, libc::SIGKILL);
            }
        }
    }
    let _ = child.kill();
    let _ = child.wait();
}

impl SembleMcpSidecar {
    fn spawn(bin: &Path) -> Result<Self> {
        let mut cmd = Command::new(bin);
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        #[cfg(unix)]
        cmd.process_group(0);
        let mut child = cmd
            .spawn()
            .with_context(|| format!("failed to spawn semble MCP sidecar at {}", bin.display()))?;
        let stdin = child.stdin.take().context("semble stdin missing")?;
        let stdout = child.stdout.take().context("semble stdout missing")?;
        let (tx, rx) = mpsc::channel::<Option<String>>();
        thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            let mut buf = String::new();
            loop {
                buf.clear();
                match reader.read_line(&mut buf) {
                    Ok(0) | Err(_) => {
                        let _ = tx.send(None);
                        break;
                    }
                    Ok(_) => {
                        if tx.send(Some(buf.clone())).is_err() {
                            break;
                        }
                    }
                }
            }
        });
        let mut sidecar = Self {
            bin: bin.to_path_buf(),
            child,
            stdin: Some(stdin),
            rx,
            next_id: 1,
        };
        if let Err(err) = sidecar.initialize() {
            sidecar.shutdown();
            return Err(err);
        }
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

    fn read_response_for_id(&mut self, expected_id: u64, timeout: Duration) -> Result<Value> {
        let deadline = Instant::now() + timeout;
        for _ in 0..64 {
            let rem = deadline.saturating_duration_since(Instant::now());
            if rem.is_zero() {
                bail!("semble MCP sidecar timed out after {}ms", timeout.as_millis());
            }
            match self.rx.recv_timeout(rem) {
                Ok(Some(line)) => {
                    let trimmed = line.trim();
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
                Ok(None) => bail!("semble MCP sidecar closed stdout unexpectedly"),
                Err(mpsc::RecvTimeoutError::Timeout) => {
                    bail!("semble MCP sidecar timed out after {}ms", timeout.as_millis());
                }
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    bail!("semble MCP sidecar reader disconnected");
                }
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
        let init_timeout = semble_timeout().min(Duration::from_millis(10_000));
        let resp = self.read_response_for_id(id, init_timeout)?;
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
        let resp = self.read_response_for_id(id, semble_timeout())?;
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
        let deadline = Instant::now() + Duration::from_millis(SHUTDOWN_GRACE_MS);
        loop {
            match self.child.try_wait() {
                Ok(Some(_)) => return,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        kill_process_tree(&mut self.child);
                        return;
                    }
                    thread::sleep(Duration::from_millis(20));
                }
                Err(_) => return,
            }
        }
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
        Err(first_err) => {
            if let Some(mut dead) = guard.take() {
                dead.shutdown();
            }
            // Do not blindly retry a timeout (would double wait time)
            if first_err.to_string().contains("timed out") {
                return Err(first_err);
            }
            let mut fresh = SembleMcpSidecar::spawn(bin)?;
            let res = fresh.call_tool(tool_name, arguments);
            if res.is_ok() {
                *guard = Some(fresh);
            } else {
                fresh.shutdown();
            }
            res
        }
    }
}

fn run_command_with_timeout(mut cmd: Command, timeout: Duration) -> Result<(Vec<u8>, Vec<u8>)> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    cmd.process_group(0);
    let mut child = cmd.spawn()?;
    let mut stdout_pipe = child.stdout.take().context("child stdout missing")?;
    let mut stderr_pipe = child.stderr.take().context("child stderr missing")?;

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe.read_to_end(&mut buf);
        buf
    });

    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait()? {
            Some(st) => break st,
            None => {
                if Instant::now() >= deadline {
                    kill_process_tree(&mut child);
                    // Detach reader threads on timeout so no lingering fd can ever wedge the caller
                    drop(out_handle);
                    drop(err_handle);
                    bail!("semble CLI timed out after {}ms", timeout.as_millis());
                }
                thread::sleep(Duration::from_millis(15));
            }
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    if !status.success() {
        let err_txt = String::from_utf8_lossy(&stderr);
        bail!("semble exited with {}: {}", status, err_txt.trim());
    }
    Ok((stdout, stderr))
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
    let (stdout, _) = run_command_with_timeout(cmd, semble_timeout())?;
    let stdout_s = String::from_utf8_lossy(&stdout);
    parse_semble_json(&stdout_s)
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
    let (stdout, _) = run_command_with_timeout(cmd, semble_timeout())?;
    let stdout_s = String::from_utf8_lossy(&stdout);
    parse_semble_json(&stdout_s)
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
        match call_sidecar(&bin, "search", args) {
            Ok(hits) => {
                return Ok(SembleQueryOutput {
                    hits,
                    transport: "semble-mcp",
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                });
            }
            Err(err) if err.to_string().contains("timed out") => return Err(err),
            Err(_) => {}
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
        match call_sidecar(&bin, "find_related", args) {
            Ok(hits) => {
                return Ok(SembleQueryOutput {
                    hits,
                    transport: "semble-mcp",
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                });
            }
            Err(err) if err.to_string().contains("timed out") => return Err(err),
            Err(_) => {}
        }
    }
    let hits = call_cli_related(&bin, root, file_path, line.max(1), top_k.max(1), content)?;
    Ok(SembleQueryOutput {
        hits,
        transport: "semble-cli",
        elapsed_ms: t0.elapsed().as_millis() as u64,
    })
}
