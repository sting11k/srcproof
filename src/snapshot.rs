use crate::types::{DiffHunk, DiscoveredFile, LanguageId, SnapshotInfo, is_likely_test_path};
use anyhow::{Context, Result, bail};
use ignore::WalkBuilder;
use rayon::prelude::*;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn resolve_root(root: Option<&str>) -> Result<PathBuf> {
    let raw = match root {
        Some(r) if !r.trim().is_empty() => PathBuf::from(r),
        _ => std::env::current_dir().context("resolve current_dir")?,
    };
    fs::canonicalize(&raw).with_context(|| format!("canonicalize root {}", raw.display()))
}

pub fn to_posix_rel(root: &Path, abs: &Path) -> String {
    let rel = abs.strip_prefix(root).unwrap_or(abs);
    rel.to_string_lossy().replace('\\', "/")
}

/// Strictly blocks path traversal and symlink escapes outside `root`.
pub fn assert_inside_root(root: &Path, target: &str) -> Result<PathBuf> {
    let joined = if Path::new(target).is_absolute() {
        PathBuf::from(target)
    } else {
        root.join(target)
    };
    let canon_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let canon_target = fs::canonicalize(&joined)
        .with_context(|| format!("path does not exist or cannot be resolved: {target}"))?;
    if !canon_target.starts_with(&canon_root) {
        bail!(
            "Path escapes workspace root: {} (root={})",
            canon_target.display(),
            canon_root.display()
        );
    }
    Ok(canon_target)
}

/// Ultra-fast read-only HEAD/branch metadata via `gix` (~0.3ms, skips 3,800-file worktree status scan).
/// Used ONLY by direct single-file `srcproof_read` fast paths that do not mint Sentinel evidence tokens.
pub fn inspect_snapshot_fast_head(root: &Path) -> SnapshotInfo {
    let root_str = root.to_string_lossy().to_string();
    let Ok(repo) = gix::open_opts(root, gix::open::Options::isolated())
        .or_else(|_| gix::discover(root))
    else {
        return SnapshotInfo {
            root: root_str,
            is_git: false,
            head_sha: None,
            branch: None,
            dirty_count: 0,
            dirty_hash: "non-git".to_string(),
        };
    };
    let head_sha = repo.head_id().ok().map(|id| id.to_hex().to_string());
    let branch = repo
        .head_name()
        .ok()
        .flatten()
        .map(|name| name.shorten().to_string());
    SnapshotInfo {
        root: root_str,
        is_git: true,
        head_sha,
        branch,
        dirty_count: 0,
        dirty_hash: "fast".to_string(),
    }
}

/// Pure-Rust in-process Git snapshot inspection using `gix` (zero `git` subprocess spawn!).
/// Falls back cleanly to non-git metadata if not inside a Git repo.
pub fn inspect_snapshot(root: &Path) -> SnapshotInfo {
    let root_str = root.to_string_lossy().to_string();
    let Ok(repo) = gix::open_opts(root, gix::open::Options::isolated())
        .or_else(|_| gix::discover(root))
    else {
        return SnapshotInfo {
            root: root_str,
            is_git: false,
            head_sha: None,
            branch: None,
            dirty_count: 0,
            dirty_hash: "non-git".to_string(),
        };
    };

    let head_sha = repo
        .head_id()
        .ok()
        .map(|id| id.to_hex().to_string());

    let branch = repo
        .head_name()
        .ok()
        .flatten()
        .map(|name| name.shorten().to_string());

    // Fast in-process status check via gix (index <-> worktree + collapsed untracked dirs)
    let mut dirty_entries: Vec<String> = Vec::new();
    if let Ok(platform) = repo.status(gix::progress::Discard) {
        let platform = platform.untracked_files(gix::status::UntrackedFiles::Collapsed);
        if let Ok(iter) = platform.into_iter(Vec::<gix::bstr::BString>::new()) {
            for item in iter.flatten() {
                match item {
                    gix::status::Item::IndexWorktree(iw) => {
                        let p = iw.rela_path().to_string();
                        dirty_entries.push(format!("W:{p}"));
                    }
                    gix::status::Item::TreeIndex(ti) => {
                        let p = ti.location().to_string();
                        dirty_entries.push(format!("I:{p}"));
                    }
                }
                if dirty_entries.len() >= 2000 {
                    break;
                }
            }
        }
    }

    dirty_entries.sort();
    let dirty_count = dirty_entries.len();
    let dirty_hash = if dirty_count == 0 {
        "clean".to_string()
    } else {
        let mut hasher = blake3::Hasher::new();
        for e in &dirty_entries {
            hasher.update(e.as_bytes());
            // Hash file mtime/len for modified worktree files so edits invalidate fast-path!
            if let Some(rel) = e.strip_prefix("W:") {
                if let Ok(meta) = fs::metadata(root.join(rel)) {
                    hasher.update(&meta.len().to_le_bytes());
                    if let Ok(mtime) = meta.modified() {
                        if let Ok(dur) = mtime.duration_since(std::time::UNIX_EPOCH) {
                            hasher.update(&dur.as_nanos().to_le_bytes());
                        }
                    }
                }
            }
            hasher.update(b"\n");
        }
        hasher.finalize().to_hex()[..16].to_string()
    };

    SnapshotInfo {
        root: root_str,
        is_git: true,
        head_sha,
        branch,
        dirty_count,
        dirty_hash,
    }
}

/// Fast `.gitignore`-aware parallel file discovery + BLAKE3 content hashing.
pub fn discover_files(root: &Path) -> Vec<DiscoveredFile> {
    let mut raw_paths: Vec<(PathBuf, String, LanguageId)> = Vec::new();
    let walker = WalkBuilder::new(root)
        .hidden(true)
        .git_ignore(true)
        .git_global(false)
        .git_exclude(true)
        .filter_entry(|ent| {
            let name = ent.file_name().to_string_lossy();
            !matches!(
                name.as_ref(),
                ".git"
                    | "node_modules"
                    | "target"
                    | "build"
                    | "dist"
                    | ".nuxt"
                    | ".output"
                    | ".next"
                    | "vendor"
                    | "__pycache__"
                    | ".venv"
                    | "venv"
                    | ".gradle"
                    | ".idea"
                    | "coverage"
            )
        })
        .build();

    for entry in walker.flatten() {
        if !entry.file_type().map(|ft| ft.is_file()).unwrap_or(false) {
            continue;
        }
        let abs = entry.into_path();
        let rel = to_posix_rel(root, &abs);
        if rel.ends_with(".d.ts") || rel.ends_with(".min.js") {
            continue;
        }
        if let Some(lang) = LanguageId::from_extension(&rel) {
            raw_paths.push((abs, rel, lang));
        }
    }

    let mut files: Vec<DiscoveredFile> = raw_paths
        .into_par_iter()
        .filter_map(|(abs, rel, lang)| {
            let meta = fs::metadata(&abs).ok()?;
            // Skip gigantic generated files (> 2MB)
            if meta.len() > 2 * 1024 * 1024 {
                return None;
            }
            let bytes = fs::read(&abs).ok()?;
            // Skip binary-disguised files (NUL byte in first 512 bytes)
            if bytes.iter().take(512).any(|&b| b == 0) {
                return None;
            }
            let blob_sha = blake3::hash(&bytes).to_hex()[..32].to_string();
            let is_test = is_likely_test_path(&rel);
            Some(DiscoveredFile {
                abs_path: abs.to_string_lossy().to_string(),
                rel_path: rel,
                language: lang,
                blob_sha,
                is_test,
            })
        })
        .collect();

    files.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
    files
}

/// Fast signature of compiled bytecode directories (so `.class` builds invalidate cache cleanly).
pub fn bytecode_dirs_signature(root: &Path) -> String {
    let mut entries = Vec::new();
    let check_sub = |dir: &Path, out: &mut Vec<String>| {
        for suffix in [
            "target/classes",
            "target/test-classes",
            "build/classes/java/main",
            "build/classes/java/test",
        ] {
            let p = dir.join(suffix);
            if let Ok(meta) = fs::metadata(&p) {
                if meta.is_dir() {
                    let mtime = meta
                        .modified()
                        .ok()
                        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                        .map(|d| d.as_secs())
                        .unwrap_or(0);
                    out.push(format!("{}:{}", to_posix_rel(root, &p), mtime));
                }
            }
        }
    };
    check_sub(root, &mut entries);
    if let Ok(rd) = fs::read_dir(root) {
        for ent in rd.flatten() {
            if ent.file_type().map(|f| f.is_dir()).unwrap_or(false) {
                let name = ent.file_name().to_string_lossy().to_string();
                if !name.starts_with('.') && name != "node_modules" {
                    check_sub(&ent.path(), &mut entries);
                }
            }
        }
    }
    entries.sort();
    if entries.is_empty() {
        "no-bytecode".to_string()
    } else {
        blake3::hash(entries.join("|").as_bytes()).to_hex()[..16].to_string()
    }
}

/// Pure-Rust in-process read of a historical file blob at `git_ref` via `gix` (zero `git show` subprocess).
pub fn git_read_file_at_ref(root: &Path, git_ref: &str, rel_path: &str) -> Result<String> {
    let norm = rel_path.replace('\\', "/").trim_start_matches("./").to_string();
    if norm.is_empty() || norm.starts_with('/') || norm.split('/').any(|s| s == "..") {
        bail!("Path `{rel_path}` escapes workspace root");
    }
    let repo = gix::open_opts(root, gix::open::Options::isolated())
        .or_else(|_| gix::discover(root))
        .map_err(|e| anyhow::anyhow!("Cannot open git repo at `{}`: {e}", root.display()))?;
    let obj_id = repo
        .rev_parse_single(git_ref)
        .map_err(|e| anyhow::anyhow!("Invalid git_ref `{git_ref}`: {e}"))?;
    let tree = obj_id
        .object()
        .map_err(|e| anyhow::anyhow!("Cannot load object for `{git_ref}`: {e}"))?
        .peel_to_tree()
        .map_err(|e| anyhow::anyhow!("Cannot peel `{git_ref}` to tree: {e}"))?;
    let entry = tree
        .lookup_entry_by_path(&norm)
        .map_err(|e| anyhow::anyhow!("Error looking up `{norm}` at `{git_ref}`: {e}"))?
        .ok_or_else(|| anyhow::anyhow!("File `{norm}` not found at git_ref `{git_ref}`"))?;
    let blob = entry
        .object()
        .map_err(|e| anyhow::anyhow!("Cannot read blob `{norm}` at `{git_ref}`: {e}"))?;
    Ok(String::from_utf8_lossy(&blob.data).into_owned())
}

/// Lists matching paths in `git_ref` ending with `suffix` when a bare filename isn't in HEAD graph (e.g. deleted file).
pub fn git_find_path_at_ref(root: &Path, git_ref: &str, suffix: &str) -> Option<String> {
    let norm = suffix.replace('\\', "/").trim_start_matches("./").to_string();
    if norm.is_empty() || norm.starts_with('/') || norm.split('/').any(|s| s == "..") {
        return None;
    }
    let repo = gix::open_opts(root, gix::open::Options::isolated())
        .or_else(|_| gix::discover(root))
        .ok()?;
    let tree = repo.rev_parse_single(git_ref).ok()?.object().ok()?.peel_to_tree().ok()?;
    if tree.lookup_entry_by_path(&norm).ok().flatten().is_some() {
        return Some(norm);
    }
    // Fallback to `git ls-tree -r --name-only` only for bare-name resolution of deleted files
    let out = Command::new("git")
        .args(["ls-tree", "-r", "--name-only", git_ref])
        .current_dir(root)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let want = format!("/{norm}");
    let hits: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| *l == norm || l.ends_with(&want))
        .map(|s| s.to_string())
        .collect();
    if hits.len() == 1 {
        Some(hits[0].clone())
    } else {
        None
    }
}

pub fn git_diff_changed_files(root: &Path, base_ref: Option<&str>, head_ref: Option<&str>) -> Vec<String> {
    let mut args = vec!["diff", "--name-only"];
    let range;
    match (base_ref, head_ref) {
        (Some(b), Some(h)) => {
            range = format!("{b}..{h}");
            args.push(&range);
        }
        (Some(b), None) => args.push(b),
        (None, Some(h)) => args.push(h),
        (None, None) => args.push("HEAD"),
    }
    let mut files: Vec<String> = Vec::new();
    if let Ok(out) = Command::new("git").args(&args).current_dir(root).output() {
        if out.status.success() {
            for line in String::from_utf8_lossy(&out.stdout).lines() {
                let t = line.trim();
                if !t.is_empty() {
                    files.push(t.replace('\\', "/"));
                }
            }
        }
    }
    // Include untracked files when diffing working tree
    if head_ref.is_none() {
        if let Ok(out) = Command::new("git")
            .args(["ls-files", "--others", "--exclude-standard"])
            .current_dir(root)
            .output()
        {
            if out.status.success() {
                for line in String::from_utf8_lossy(&out.stdout).lines() {
                    let t = line.trim();
                    if !t.is_empty() {
                        files.push(t.replace('\\', "/"));
                    }
                }
            }
        }
    }
    files.sort();
    files.dedup();
    files
}

pub fn git_diff_hunks(root: &Path, base_ref: Option<&str>, head_ref: Option<&str>) -> Vec<DiffHunk> {
    let mut args = vec!["diff", "--unified=0", "--no-color"];
    let range;
    match (base_ref, head_ref) {
        (Some(b), Some(h)) => {
            range = format!("{b}..{h}");
            args.push(&range);
        }
        (Some(b), None) => args.push(b),
        (None, Some(h)) => args.push(h),
        (None, None) => args.push("HEAD"),
    }
    let mut hunks = Vec::new();
    if let Ok(out) = Command::new("git").args(&args).current_dir(root).output() {
        if out.status.success() {
            let text = String::from_utf8_lossy(&out.stdout);
            let mut cur_file: Option<String> = None;
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("+++ b/") {
                    cur_file = Some(rest.trim().replace('\\', "/"));
                } else if line.starts_with("+++ /dev/null") {
                    cur_file = None;
                } else if line.starts_with("@@ ") {
                    if let (Some(file), Some(plus_idx)) = (&cur_file, line.find('+')) {
                        let tail = &line[plus_idx + 1..];
                        let end_tok = tail.find(' ').unwrap_or(tail.len());
                        let spec = &tail[..end_tok];
                        let (start_s, count_s) = match spec.split_once(',') {
                            Some((a, b)) => (a, Some(b)),
                            None => (spec, None),
                        };
                        if let Ok(start) = start_s.parse::<u32>() {
                            let count = count_s.and_then(|c| c.parse::<u32>().ok()).unwrap_or(1);
                            let s = start.max(1);
                            let e = if count == 0 { s } else { s + count - 1 };
                            hunks.push(DiffHunk {
                                file: file.clone(),
                                start_line: s,
                                end_line: e,
                            });
                        }
                    }
                }
            }
        }
    }
    // Untracked files count as whole-file hunks when diffing working tree
    if head_ref.is_none() {
        if let Ok(out) = Command::new("git")
            .args(["ls-files", "--others", "--exclude-standard"])
            .current_dir(root)
            .output()
        {
            if out.status.success() {
                for line in String::from_utf8_lossy(&out.stdout).lines() {
                    let rel = line.trim().replace('\\', "/");
                    if rel.is_empty() {
                        continue;
                    }
                    if let Ok(content) = fs::read_to_string(root.join(&rel)) {
                        let line_cnt = content.lines().count().max(1) as u32;
                        hunks.push(DiffHunk {
                            file: rel,
                            start_line: 1,
                            end_line: line_cnt,
                        });
                    }
                }
            }
        }
    }
    hunks
}

/// Fetches compact unified=2 diff snippets ONLY for the specified hotspot files (`<15ms`),
/// bounded tightly per file so `review_pack` stays concise and saves extra `git show` turns.
pub fn git_diff_snippets_for_files(
    root: &Path,
    base_ref: Option<&str>,
    head_ref: Option<&str>,
    files: &[String],
    max_lines_per_file: usize,
) -> Vec<(String, String)> {
    if files.is_empty() {
        return Vec::new();
    }
    let mut args = vec!["diff", "--unified=2", "--no-color"];
    let range;
    match (base_ref, head_ref) {
        (Some(b), Some(h)) => {
            range = format!("{b}..{h}");
            args.push(&range);
        }
        (Some(b), None) => args.push(b),
        (None, Some(h)) => args.push(h),
        (None, None) => args.push("HEAD"),
    }
    args.push("--");
    for f in files {
        args.push(f.as_str());
    }
    let Ok(out) = Command::new("git").args(&args).current_dir(root).output() else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut results: Vec<(String, String)> = Vec::new();
    let mut cur_file: Option<String> = None;
    let mut cur_lines: Vec<String> = Vec::new();
    let mut in_hunk = false;

    let flush = |cf: &mut Option<String>, cl: &mut Vec<String>, out_vec: &mut Vec<(String, String)>| {
        if let Some(f) = cf.take() {
            if !cl.is_empty() {
                out_vec.push((f, cl.join("\n")));
            }
        }
        cl.clear();
    };

    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("+++ b/") {
            flush(&mut cur_file, &mut cur_lines, &mut results);
            cur_file = Some(rest.trim().replace('\\', "/"));
            in_hunk = false;
        } else if line.starts_with("diff --git ") {
            flush(&mut cur_file, &mut cur_lines, &mut results);
            in_hunk = false;
        } else if line.starts_with("@@ ") {
            in_hunk = true;
            if cur_lines.len() < max_lines_per_file {
                cur_lines.push(line.to_string());
            }
        } else if in_hunk && cur_lines.len() < max_lines_per_file {
            let trimmed = if line.len() > 140 {
                format!("{}...", &line[..line.floor_char_boundary(137)])
            } else {
                line.to_string()
            };
            cur_lines.push(trimmed);
        }
    }
    flush(&mut cur_file, &mut cur_lines, &mut results);

    // Fallback snippet preview for brand-new untracked hotspot files when diffing working tree
    if head_ref.is_none() {
        let seen: std::collections::HashSet<&str> = results.iter().map(|(f, _)| f.as_str()).collect();
        let missing: Vec<&String> = files.iter().filter(|f| !seen.contains(f.as_str())).collect();
        for rel in missing {
            if let Ok(abs) = assert_inside_root(root, rel) {
                if let Ok(content) = fs::read_to_string(&abs) {
                    let mut preview = Vec::new();
                    let total_lines = content.lines().count();
                    preview.push(format!("@@ -0,0 +1,{total_lines} @@ (untracked)"));
                    for line in content.lines().take(max_lines_per_file.saturating_sub(1)) {
                        let clipped = if line.len() > 139 {
                            format!("+{}...", &line[..line.floor_char_boundary(136)])
                        } else {
                            format!("+{line}")
                        };
                        preview.push(clipped);
                    }
                    results.push((rel.clone(), preview.join("\n")));
                }
            }
        }
    }
    results
}
