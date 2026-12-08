use std::collections::{HashMap, HashSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use aho_corasick::AhoCorasick;
use deno_task_shell::parser::{
    self, CommandInner, IoFile, PipelineInner, Sequence, SequentialList, WordPart,
};
use deno_task_shell::{
    execute_with_pipes, pipe, EnvChange, ExecuteResult, KillSignal, ShellCommand,
    ShellCommandContext, ShellPipeReader, ShellPipeWriter, ShellState, SignalKind,
};
use futures::future::LocalBoxFuture;
use futures::FutureExt;
use glob::Pattern;
use grep_matcher::{Captures, Matcher};
use grep_regex::RegexMatcherBuilder;
use grep_searcher::{BinaryDetection, SearcherBuilder, Sink, SinkContext, SinkContextKind, SinkMatch};
use ignore::{WalkBuilder, WalkState};

use crate::builtins_code::{JqCommand, OutlineCommand, SliceCommand};
use crate::builtins_text::{
    AwkCommand, CompactCommand, CutCommand, DuCommand, EnvCommand, FoldCommand, NlCommand,
    PathUtilCommand, PathUtilKind, PrintfCommand, StatCommand, TeeCommand, TouchCommand, TrCommand,
    WhichCommand, XargsCommand,
};
use crate::diff::{self, DiffOp};
use crate::output;
use crate::runner_win::{self, OwnedHandle};
use crate::web;
use crate::workspace_cache::{self, CachedFileEntry, DirWatcher};

static ACTIVE_WALKS: AtomicUsize = AtomicUsize::new(0);

struct WalkPermit;
impl WalkPermit {
    fn acquire() -> Self {
        ACTIVE_WALKS.fetch_add(1, Ordering::Relaxed);
        Self
    }
    fn threads(&self) -> usize {
        let cpus = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4);
        let active = ACTIVE_WALKS.load(Ordering::Relaxed).max(1);
        (cpus / active).clamp(1, 8)
    }
}
impl Drop for WalkPermit {
    fn drop(&mut self) {
        ACTIVE_WALKS.fetch_sub(1, Ordering::Relaxed);
    }
}

/// Execution telemetry collected during a shell run.
#[derive(Debug, Clone)]
pub struct SourceRef {
    pub url: String,
    pub cache_path: Option<PathBuf>,
    pub kind: String,
    pub query: Option<String>,
    pub keep_links: bool,
    #[allow(dead_code)]
    pub filtered: bool,
}

#[derive(Debug, Default)]
pub struct ExecStats {
    pub used_builtin: AtomicBool,
    pub used_external: AtomicBool,
    pub reaped_helpers: AtomicUsize,
    pub timed_out: AtomicBool,
    pub abort_flag: AtomicBool,
    pub web_tag: Mutex<Option<String>>,
    pub hint: Mutex<Option<String>>,
    pub source_ref: Mutex<Option<SourceRef>>,
    pub web_raw_bytes: AtomicUsize,
    pub web_hits: AtomicUsize,
    pub web_cached_hits: AtomicUsize,
}

/// Output of a single `run_command` execution.
#[derive(Debug, Clone)]
pub struct RunOutput {
    pub stdout: String,
    pub stderr: String,
    pub exit_code: i32,
    pub elapsed_ms: u128,
    pub elapsed_us: u128,
    pub used_builtin: bool,
    pub used_external: bool,
    pub reaped_helpers: usize,
    pub timed_out: bool,
    pub web_tag: Option<String>,
    pub hint: Option<String>,
    pub source_ref: Option<SourceRef>,
    pub web_raw_bytes: usize,
    pub web_hits: usize,
    pub web_cached_hits: usize,
}

impl RunOutput {
    pub fn timing_footer(&self) -> String {
        let time_str = if self.web_tag.is_some() && self.elapsed_us < 1000 {
            format!("{:.1}ms", self.elapsed_us as f64 / 1000.0)
        } else {
            format!("{}ms", self.elapsed_ms)
        };
        let label = match (&self.web_tag, self.used_builtin, self.used_external) {
            (Some(tag), _, false) => tag.clone(),
            (_, _, false) => "built-in".to_string(),
            (_, false, true) => "external".to_string(),
            (_, true, true) => "mixed".to_string(),
        };
        let mut parts = vec![time_str, label];
        if self.reaped_helpers == 1 {
            parts.push("closed 1 background helper".to_string());
        } else if self.reaped_helpers > 1 {
            parts.push(format!("closed {} background helpers", self.reaped_helpers));
        }
        if let Some(ref h) = self.hint {
            if !h.is_empty() {
                parts.push(h.clone());
            }
        }
        if self.timed_out {
            parts.push("timed out".to_string());
        } else if self.exit_code != 0 {
            parts.push(format!("exit {}", self.exit_code));
        }
        format!("[{}]", parts.join(" · "))
    }

    pub fn format_output(&self) -> String {
        let mut out = String::new();
        if !self.stdout.is_empty() {
            out.push_str(&self.stdout);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        if !self.stderr.is_empty() {
            if !out.is_empty() {
                out.push_str("[stderr]\n");
            }
            out.push_str(&self.stderr);
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out.push_str(&self.timing_footer());
        out
    }
}

/// Single job in a `run_batch` fan-out or DAG.
#[derive(Debug, Clone)]
pub struct BatchJob {
    pub id: Option<String>,
    pub cmd: String,
    pub cwd: Option<String>,
    pub timeout_ms: Option<u64>,
    pub after: Vec<String>,
    pub after_any: Vec<String>,
}

/// Result of a `run_batch` execution.
#[derive(Debug, Clone)]
pub struct BatchOutput {
    pub results: Vec<Result<RunOutput, String>>,
    pub total_elapsed_ms: u128,
}

impl BatchOutput {
    pub fn format_output(&self, cmds: &[BatchJob]) -> String {
        let mut out = String::new();
        let mut builtin_count = 0usize;
        let mut external_count = 0usize;
        let mut error_count = 0usize;

        for (i, (job, res)) in cmds.iter().zip(self.results.iter()).enumerate() {
            if i > 0 {
                out.push_str("\n\n");
            }
            out.push_str(&format!("=== [{}] {} ===\n", i + 1, job.cmd));
            match res {
                Ok(run) => {
                    if run.used_external {
                        external_count += 1;
                    } else {
                        builtin_count += 1;
                    }
                    if run.exit_code != 0 || run.timed_out {
                        error_count += 1;
                    }
                    out.push_str(&run.format_output());
                }
                Err(err) => {
                    error_count += 1;
                    out.push_str(&format!("error: {err}\n[0ms · error]"));
                }
            }
        }

        let total = self.results.len();
        let mut footer_parts = vec![
            format!("{}ms", self.total_elapsed_ms),
            format!("{total} jobs"),
        ];
        if external_count == 0 {
            footer_parts.push(format!("{builtin_count} built-in"));
        } else if builtin_count == 0 {
            footer_parts.push(format!("{external_count} external"));
        } else {
            footer_parts.push(format!("{builtin_count} built-in, {external_count} external"));
        }
        if error_count > 0 {
            footer_parts.push(format!("{error_count} failed"));
        }
        out.push_str(&format!("\n\n[{}]", footer_parts.join(" · ")));
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PathAccess {
    Read,
    Write,
    Unlink,
}

#[derive(Clone)]
pub(crate) struct ExecCtx {
    pub stats: Arc<ExecStats>,
    pub root: Option<PathBuf>,
    pub abort_event: Option<Arc<OwnedHandle>>,
    pub allowed_read_files: Arc<Vec<PathBuf>>,
}

impl ExecCtx {
    pub fn resolve_path(
        &self,
        cwd: &Path,
        raw: &str,
        access: PathAccess,
    ) -> Result<PathBuf, String> {
        let candidate = resolve_arg_path(cwd, raw);
        match &self.root {
            Some(r) => match check_path_within_root_access(r, &candidate, access) {
                Ok(p) => Ok(p),
                Err(err) => {
                    if access == PathAccess::Read && !self.allowed_read_files.is_empty() {
                        if let Ok(canon) = canonicalize_clean(&candidate) {
                            if self.allowed_read_files.iter().any(|allowed| {
                                path_starts_with_ci(allowed, &canon)
                                    && path_starts_with_ci(&canon, allowed)
                            }) {
                                return Ok(canon);
                            }
                        }
                    }
                    Err(err)
                }
            },
            None => Ok(candidate),
        }
    }
}

/// Normalizes `/f/...`, `F:/...`, and `F:\...` into a native Windows `PathBuf`.
pub fn normalize_windows_path(raw: &str) -> PathBuf {
    let trimmed = raw.trim();
    let bytes = trimmed.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'/' && bytes[1].is_ascii_alphabetic() {
        if bytes.len() == 2 {
            let drive = (bytes[1] as char).to_ascii_uppercase();
            return PathBuf::from(format!("{drive}:\\"));
        }
        if bytes[2] == b'/' || bytes[2] == b'\\' {
            let drive = (bytes[1] as char).to_ascii_uppercase();
            let rest = trimmed[3..].replace('/', "\\");
            return PathBuf::from(format!("{drive}:\\{rest}"));
        }
    }
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        let drive = (bytes[0] as char).to_ascii_uppercase();
        let rest = &trimmed[2..];
        let normalized_rest = rest.replace('/', "\\");
        if normalized_rest.is_empty() {
            return PathBuf::from(format!("{drive}:\\"));
        }
        return PathBuf::from(format!("{drive}:{normalized_rest}"));
    }
    PathBuf::from(trimmed.replace('/', "\\"))
}

/// Canonicalizes an existing path and strips the Windows `\\?\` verbatim prefix.
pub fn canonicalize_clean(path: &Path) -> io::Result<PathBuf> {
    let canon = fs::canonicalize(path)?;
    let s = canon.to_string_lossy();
    if let Some(stripped) = s.strip_prefix(r"\\?\UNC\") {
        Ok(PathBuf::from(format!(r"\\{stripped}")))
    } else if let Some(stripped) = s.strip_prefix(r"\\?\") {
        Ok(PathBuf::from(stripped))
    } else {
        Ok(canon)
    }
}

/// Resolves and canonicalizes a `--root` fence directory.
pub fn resolve_root_dir(raw: &str) -> anyhow::Result<PathBuf> {
    if raw.trim().is_empty() {
        anyhow::bail!("root path cannot be empty");
    }
    let abs = resolve_cwd(Some(raw))?;
    let clean = canonicalize_clean(&abs)?;
    if !clean.is_dir() {
        anyhow::bail!("root path is not a directory: {}", clean.display());
    }
    Ok(clean)
}

fn normalize_lexical_components(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            Component::Normal(s) => out.push(s),
        }
    }
    out
}

fn path_starts_with_ci(candidate: &Path, root: &Path) -> bool {
    let c_comps: Vec<String> = candidate
        .components()
        .map(|c| c.as_os_str().to_string_lossy().to_ascii_lowercase())
        .collect();
    let r_comps: Vec<String> = root
        .components()
        .map(|c| c.as_os_str().to_string_lossy().to_ascii_lowercase())
        .collect();
    c_comps.len() >= r_comps.len() && c_comps[..r_comps.len()] == r_comps[..]
}

fn blocked_root_err() -> String {
    "[blocked by --root: path escapes allowed root]".to_string()
}

/// Fail-closed root containment check for Read, Write, and Unlink operations.
pub(crate) fn check_path_within_root_access(
    root: &Path,
    candidate: &Path,
    access: PathAccess,
) -> Result<PathBuf, String> {
    use std::path::Component;
    let clean_root = canonicalize_clean(root).map_err(|_| blocked_root_err())?;

    // Reject drive-relative paths like `D:foo` unless already joined cleanly
    let mut comps = candidate.components();
    if let Some(Component::Prefix(pref)) = comps.next() {
        if !candidate.has_root() {
            let _ = pref;
            return Err(blocked_root_err());
        }
    }

    let abs = std::path::absolute(candidate).map_err(|_| blocked_root_err())?;
    let raw_comps: Vec<Component<'_>> = abs.components().collect();
    let mut cur = PathBuf::new();

    for (idx, comp) in raw_comps.iter().enumerate() {
        let is_last = idx + 1 == raw_comps.len();
        match comp {
            Component::Prefix(p) => cur.push(p.as_os_str()),
            Component::RootDir => cur.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if !cur.pop() {
                    return Err(blocked_root_err());
                }
            }
            Component::Normal(seg) => {
                cur.push(seg);
                match fs::symlink_metadata(&cur) {
                    Ok(meta) => {
                        let is_sym = meta.file_type().is_symlink();
                        if is_last && access == PathAccess::Unlink && is_sym {
                            // Removing/moving a symlink inside root: verify its parent resolves inside root.
                            let parent = cur.parent().ok_or_else(blocked_root_err)?;
                            let clean_parent =
                                canonicalize_clean(parent).map_err(|_| blocked_root_err())?;
                            if !path_starts_with_ci(&clean_parent, &clean_root) {
                                return Err(blocked_root_err());
                            }
                            return Ok(clean_parent.join(seg));
                        }
                        if is_sym || meta.is_dir() || is_last {
                            // Canonicalize existing directory / reparse point right away so a later `..`
                            // cannot lexically undo a junction that crossed out of root.
                            cur = canonicalize_clean(&cur).map_err(|_| blocked_root_err())?;
                        } else {
                            // Non-dir file in intermediate position: fail closed.
                            cur = canonicalize_clean(&cur).map_err(|_| blocked_root_err())?;
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(_) => return Err(blocked_root_err()),
                }
            }
        }
    }

    let final_clean = normalize_lexical_components(&cur);
    if path_starts_with_ci(&final_clean, &clean_root) {
        Ok(final_clean)
    } else {
        Err(blocked_root_err())
    }
}

/// Ensures `candidate` (existing or not yet created) stays inside canonical `root`.
pub fn check_path_within_root(root: &Path, candidate: &Path) -> Result<PathBuf, String> {
    check_path_within_root_access(root, candidate, PathAccess::Write)
}

/// Resolves an optional `cwd` string without `\\?\` verbatim prefixes.
pub fn resolve_cwd(cwd: Option<&str>) -> anyhow::Result<PathBuf> {
    let base = std::env::current_dir()?;
    let target = match cwd {
        Some(raw) if !raw.trim().is_empty() => {
            let p = normalize_windows_path(raw);
            if p.is_absolute() {
                p
            } else {
                base.join(p)
            }
        }
        _ => base,
    };
    let abs = std::path::absolute(&target)?;
    Ok(abs)
}

pub(crate) fn resolve_arg_path(cwd: &Path, raw: &str) -> PathBuf {
    use std::path::Component;
    let p = normalize_windows_path(raw);
    if p.is_absolute() || matches!(p.components().next(), Some(Component::Prefix(_))) {
        p
    } else {
        cwd.join(p)
    }
}

/// Normalizes `/f/...`, `/dev/null`, and `F:\...` tokens inside a POSIX command string
/// before passing it to `deno_task_shell::parser::parse`.
pub fn preprocess_command(cmd: &str) -> String {
    let bytes = cmd.as_bytes();
    let mut out = String::with_capacity(cmd.len() + 8);
    let mut i = 0;
    let mut in_single_quote = false;
    let mut in_double_quote = false;

    while i < bytes.len() {
        let ch = cmd[i..].chars().next().unwrap();
        let ch_len = ch.len_utf8();

        if ch == '\'' && !in_double_quote {
            in_single_quote = !in_single_quote;
            out.push(ch);
            i += ch_len;
            continue;
        }

        if in_single_quote {
            out.push(ch);
            i += ch_len;
            continue;
        }

        if in_double_quote
            && ch == '\\'
            && i + 1 < bytes.len()
            && matches!(bytes[i + 1], b'\\' | b'"')
        {
            out.push('\\');
            out.push(bytes[i + 1] as char);
            i += 2;
            continue;
        }

        if ch == '"' {
            in_double_quote = !in_double_quote;
            out.push(ch);
            i += ch_len;
            continue;
        }

        // Convert MSYS/Git-Bash drive path `/f/foo` or `/dev/null` at a token boundary
        let at_boundary = i == 0
            || matches!(
                bytes[i - 1],
                b' ' | b'\t' | b'\n' | b'\r' | b'=' | b'>' | b'<' | b'(' | b'"' | b';' | b',' | b'|' | b'&'
            );

        if at_boundary && !in_double_quote && bytes[i..].starts_with(b"/dev/null") {
            let after = bytes.get(i + 9).copied();
            if after.is_none()
                || matches!(
                    after,
                    Some(b' ' | b'\t' | b'\n' | b'\r' | b';' | b'|' | b'&' | b')' | b'>' | b'<')
                )
            {
                out.push_str("NUL");
                i += 9;
                continue;
            }
        }

        if at_boundary
            && !in_double_quote
            && ch == '/'
            && i + 2 < bytes.len()
            && bytes[i + 1].is_ascii_alphabetic()
            && bytes[i + 2] == b'/'
        {
            let drive = (bytes[i + 1] as char).to_ascii_uppercase();
            out.push(drive);
            out.push(':');
            out.push('/');
            i += 3;
            continue;
        }

        // Convert `F:\foo\bar` outside single quotes to `F:/foo/bar` so POSIX parser
        // does not strip backslashes as escape sequences. Inside double quotes, continue
        // across spaces and parentheses until the closing `"` or newline.
        if at_boundary
            && ch.is_ascii_alphabetic()
            && i + 2 < bytes.len()
            && bytes[i + 1] == b':'
            && (bytes[i + 2] == b'\\' || bytes[i + 2] == b'/')
        {
            let drive = ch.to_ascii_uppercase();
            out.push(drive);
            out.push(':');
            out.push('/');
            i += 3;
            while i < bytes.len() {
                let next = cmd[i..].chars().next().unwrap();
                let stop = if in_double_quote {
                    if next == '\\' && i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                        break;
                    }
                    matches!(next, '"' | '\n' | '\r')
                } else {
                    matches!(next, ' ' | '\t' | '\n' | '\r' | '|' | '&' | ';' | '>' | '<' | ')' | '"' | '\'')
                };
                if stop {
                    break;
                }
                if next == '\\' {
                    out.push('/');
                } else {
                    out.push(next);
                }
                i += next.len_utf8();
            }
            continue;
        }

        out.push(ch);
        i += ch_len;
    }

    out
}

pub fn is_builtin_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "awk"
            | "basename"
            | "cat"
            | "cd"
            | "compact"
            | "cp"
            | "cut"
            | "diff"
            | "dirname"
            | "du"
            | "echo"
            | "env"
            | "exit"
            | "export"
            | "fd"
            | "fetch"
            | "find"
            | "fold"
            | "grep"
            | "head"
            | "jq"
            | "ls"
            | "mkdir"
            | "mv"
            | "nl"
            | "outline"
            | "printf"
            | "pwd"
            | "realpath"
            | "rg"
            | "rm"
            | "sed"
            | "set"
            | "shopt"
            | "sleep"
            | "slice"
            | "sort"
            | "stat"
            | "tail"
            | "tee"
            | "test"
            | "["
            | "touch"
            | "tr"
            | "true"
            | "false"
            | ":"
            | "uniq"
            | "unset"
            | "wc"
            | "websearch"
            | "which"
            | "xargs"
    )
}

fn parse_head_limit_from_pipeline(inner: &PipelineInner) -> Option<usize> {
    if let PipelineInner::Command(c) = inner {
        if let CommandInner::Simple(s) = &c.inner {
            let first = s
                .args
                .first()
                .and_then(literal_word_text)
                .map(|v| v.to_ascii_lowercase());
            if first.as_deref() == Some("head") {
                let rest: Vec<String> = s.args.iter().skip(1).filter_map(literal_word_text).collect();
                if rest.is_empty() {
                    return Some(10);
                }
                if rest.len() == 2 && (rest[0] == "-n" || rest[0] == "--lines") {
                    return rest[1].parse::<usize>().ok();
                }
                if rest.len() == 1 {
                    if let Some(n) = rest[0].strip_prefix("-n") {
                        return n.parse::<usize>().ok();
                    }
                    if let Some(n) = rest[0].strip_prefix('-') {
                        if n.chars().all(|ch| ch.is_ascii_digit()) {
                            return n.parse::<usize>().ok();
                        }
                    }
                }
            }
        }
    }
    None
}

type FetchPipeSpec = (Vec<String>, bool, Option<usize>);
type CachedByteRecord = (PathBuf, u64, u128, Arc<Vec<u8>>);
type SharedCachedByteRecords = Arc<Mutex<Vec<CachedByteRecord>>>;

#[derive(Default)]
struct AstWalkInfo {
    has_builtin: bool,
    externals: Vec<String>,
    builtin_aliases: HashSet<String>,
    fetch_pipes: Vec<FetchPipeSpec>,
    has_unpiped_fetch: bool,
    is_single_fetch: bool,
    sim_cwd: Option<PathBuf>,
    subst_depth: usize,
    extra_env_upper: HashSet<String>,
}

fn check_redirect_within_root(
    redirect: &Option<parser::Redirect>,
    sim_cwd: Option<&Path>,
    root: Option<&Path>,
) -> Result<(), String> {
    let (Some(redir), Some(r)) = (redirect.as_ref(), root) else {
        return Ok(());
    };
    match &redir.io_file {
        IoFile::Fd(_) => Ok(()),
        IoFile::Word(w) => {
            let Some(raw) = literal_word_text(w) else {
                return Err(
                    "[blocked by --root: dynamic shell redirection is not allowed under --root]"
                        .to_string(),
                );
            };
            if raw.eq_ignore_ascii_case("NUL") {
                return Ok(());
            }
            let p = normalize_windows_path(&raw);
            let cand = if p.is_absolute() || matches!(p.components().next(), Some(std::path::Component::Prefix(_))) {
                p
            } else if let Some(cur) = sim_cwd {
                cur.join(p)
            } else {
                return Err(
                    "[blocked by --root: relative redirection after dynamic/conditional cd is not allowed under --root]"
                        .to_string(),
                );
            };
            check_path_within_root_access(r, &cand, PathAccess::Write)?;
            Ok(())
        }
    }
}

fn collect_ast_commands(
    list: &SequentialList,
    cwd: &Path,
    root: Option<&Path>,
    info: &mut AstWalkInfo,
) -> Result<(), String> {
    if info.sim_cwd.is_none() {
        info.sim_cwd = Some(cwd.to_path_buf());
    }
    if list.items.len() == 1 {
        if let Sequence::Pipeline(p) = &list.items[0].sequence {
            if let PipelineInner::Command(c) = &p.inner {
                if c.redirect.is_none() {
                    if let CommandInner::Simple(s) = &c.inner {
                        let first_lower = s
                            .args
                            .first()
                            .and_then(literal_word_text)
                            .map(|v| v.to_ascii_lowercase());
                        if first_lower.as_deref() == Some("fetch") {
                            info.is_single_fetch = true;
                        }
                    }
                }
            }
        }
    }
    for item in &list.items {
        collect_sequence(&item.sequence, cwd, root, info)?;
    }
    Ok(())
}

fn collect_sequence(
    seq: &Sequence,
    cwd: &Path,
    root: Option<&Path>,
    info: &mut AstWalkInfo,
) -> Result<(), String> {
    match seq {
        Sequence::ShellVar(ev) => {
            if root.is_some() && ev.name.eq_ignore_ascii_case("PWD") {
                return Err(
                    "[blocked by --root: direct PWD assignment is not allowed under --root]"
                        .to_string(),
                );
            }
            if ev.name.bytes().any(|b| b.is_ascii_lowercase()) {
                if info.subst_depth > 0 {
                    return Err(format!(
                        "lowercase assignment `{}=` inside $(...) is not supported: use an UPPERCASE name",
                        ev.name
                    ));
                }
                let upper = ev.name.to_ascii_uppercase();
                if upper == "PWD"
                    || std::env::var_os(&ev.name).is_some()
                    || info.extra_env_upper.contains(&upper)
                {
                    return Err(format!(
                        "`{}=` collides with an environment variable (names are case-insensitive on Windows): use another name, or `export` to override it",
                        ev.name
                    ));
                }
            }
            info.has_builtin = true;
            collect_word_subcommands(&ev.value, cwd, root, info)?;
        }
        Sequence::Pipeline(p) => collect_pipeline_inner(&p.inner, cwd, root, info)?,
        Sequence::BooleanList(b) => {
            let before = info.sim_cwd.clone();
            collect_sequence(&b.current, cwd, root, info)?;
            if b.op == parser::BooleanListOperator::Or && info.sim_cwd != before {
                info.sim_cwd = None;
            }
            collect_sequence(&b.next, cwd, root, info)?;
            if b.op == parser::BooleanListOperator::Or && info.sim_cwd != before {
                info.sim_cwd = None;
            }
        }
    }
    Ok(())
}

fn collect_pipeline_inner(
    inner: &PipelineInner,
    cwd: &Path,
    root: Option<&Path>,
    info: &mut AstWalkInfo,
) -> Result<(), String> {
    match inner {
        PipelineInner::Command(c) => {
            check_redirect_within_root(&c.redirect, info.sim_cwd.as_deref(), root)?;
            if let CommandInner::Simple(s) = &c.inner {
                let first_lower = s
                    .args
                    .first()
                    .and_then(literal_word_text)
                    .map(|v| v.to_ascii_lowercase());
                if first_lower.as_deref() == Some("fetch") {
                    info.has_unpiped_fetch = true;
                }
            }
            collect_command(&c.inner, cwd, root, info)?;
        }
        PipelineInner::PipeSequence(ps) => {
            check_redirect_within_root(&ps.current.redirect, info.sim_cwd.as_deref(), root)?;
            if let CommandInner::Simple(s) = &ps.current.inner {
                let first_lower = s
                    .args
                    .first()
                    .and_then(literal_word_text)
                    .map(|v| v.to_ascii_lowercase());
                if first_lower.as_deref() == Some("fetch") {
                    let arg_key: Vec<String> = s
                        .args
                        .iter()
                        .skip(1)
                        .filter_map(literal_word_text)
                        .collect();
                    let head_limit = parse_head_limit_from_pipeline(&ps.next);
                    info.fetch_pipes.push((arg_key, true, head_limit));
                }
            }
            collect_command(&ps.current.inner, cwd, root, info)?;
            collect_pipeline_inner(&ps.next, cwd, root, info)?;
        }
    }
    Ok(())
}

fn collect_command(
    inner: &CommandInner,
    cwd: &Path,
    root: Option<&Path>,
    info: &mut AstWalkInfo,
) -> Result<(), String> {
    match inner {
        CommandInner::Simple(simple) => {
            for ev in &simple.env_vars {
                if root.is_some() && ev.name.eq_ignore_ascii_case("PWD") {
                    return Err(
                        "[blocked by --root: direct PWD assignment is not allowed under --root]"
                            .to_string(),
                    );
                }
                collect_word_subcommands(&ev.value, cwd, root, info)?;
            }
            for w in &simple.args {
                collect_word_subcommands(w, cwd, root, info)?;
            }
            if let Some(first) = simple.args.first() {
                if let Some(name) = literal_word_text(first) {
                    if is_builtin_name(&name) {
                        info.has_builtin = true;
                        let lower = name.to_ascii_lowercase();
                        if name != lower {
                            info.builtin_aliases.insert(name.clone());
                        }
                        if let Some(r) = root {
                            if lower == "export" {
                                for arg_w in simple.args.iter().skip(1) {
                                    if let Some(raw) = literal_word_text(arg_w) {
                                        let var_name = raw.split('=').next().unwrap_or("");
                                        if var_name.eq_ignore_ascii_case("PWD") {
                                            return Err(
                                                "[blocked by --root: cannot export PWD under --root]"
                                                    .to_string(),
                                            );
                                        }
                                    }
                                }
                            } else if lower == "cd" {
                                if simple.args.len() == 1 {
                                    info.sim_cwd = Some(r.to_path_buf());
                                } else if simple.args.len() == 2 {
                                    if let Some(raw) = literal_word_text(&simple.args[1]) {
                                        if raw == "-" {
                                            info.sim_cwd = None;
                                        } else if let Some(ref cur) = info.sim_cwd {
                                            let cand = resolve_arg_path(cur, &raw);
                                            if let Ok(ok_dir) = check_path_within_root_access(r, &cand, PathAccess::Read) {
                                                info.sim_cwd = Some(ok_dir);
                                            } else {
                                                info.sim_cwd = None;
                                            }
                                        }
                                    } else {
                                        info.sim_cwd = None;
                                    }
                                } else {
                                    info.sim_cwd = None;
                                }
                            }
                        }
                    } else if !info.externals.contains(&name) {
                        info.externals.push(name);
                    }
                } else {
                    info.sim_cwd = None;
                }
            }
        }
        CommandInner::Subshell(sub) => {
            let saved_cwd = info.sim_cwd.clone();
            collect_ast_commands(sub, cwd, root, info)?;
            info.sim_cwd = saved_cwd;
        }
    }
    Ok(())
}

fn collect_word_subcommands(
    word: &parser::Word,
    cwd: &Path,
    root: Option<&Path>,
    info: &mut AstWalkInfo,
) -> Result<(), String> {
    for part in word.parts() {
        match part {
            WordPart::Command(sub) => {
                info.subst_depth += 1;
                let res = collect_ast_commands(sub, cwd, root, info);
                info.subst_depth -= 1;
                res?;
            }
            WordPart::Quoted(inner) => {
                for p in inner {
                    if let WordPart::Command(sub) = p {
                        info.subst_depth += 1;
                        let res = collect_ast_commands(sub, cwd, root, info);
                        info.subst_depth -= 1;
                        res?;
                    }
                }
            }
            WordPart::Brace(words) => {
                for w in words {
                    collect_word_subcommands(w, cwd, root, info)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// `deno_task_shell` uppercases variable names on read (`get_var`) and `export`,
/// whereas `Sequence::ShellVar` stores them verbatim. Uppercasing assignment names
/// keeps `$name` expansion consistent on Windows.
fn uppercase_var_names(list: &mut SequentialList) {
    for item in &mut list.items {
        uppercase_sequence(&mut item.sequence);
    }
}

fn uppercase_sequence(seq: &mut Sequence) {
    match seq {
        Sequence::ShellVar(ev) => ev.name.make_ascii_uppercase(),
        Sequence::Pipeline(p) => uppercase_pipeline(&mut p.inner),
        Sequence::BooleanList(b) => {
            uppercase_sequence(&mut b.current);
            uppercase_sequence(&mut b.next);
        }
    }
}

fn uppercase_pipeline(inner: &mut PipelineInner) {
    match inner {
        PipelineInner::Command(c) => {
            if let CommandInner::Subshell(sub) = &mut c.inner {
                uppercase_var_names(sub);
            }
        }
        PipelineInner::PipeSequence(ps) => {
            if let CommandInner::Subshell(sub) = &mut ps.current.inner {
                uppercase_var_names(sub);
            }
            uppercase_pipeline(&mut ps.next);
        }
    }
}

fn literal_word_text(word: &parser::Word) -> Option<String> {
    let mut s = String::new();
    for part in word.parts() {
        match part {
            WordPart::Text(t) => s.push_str(t),
            WordPart::Quoted(inner) => {
                for p in inner {
                    if let WordPart::Text(t) = p {
                        s.push_str(t);
                    } else {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    Some(s)
}

fn build_custom_commands(
    ctx: &ExecCtx,
    info: &AstWalkInfo,
    deadline: Option<Instant>,
) -> HashMap<String, Rc<dyn ShellCommand>> {
    let mut map: HashMap<String, Rc<dyn ShellCommand>> = HashMap::new();
    map.insert("rg".to_string(), Rc::new(SearchCommand { is_rg: true, ctx: ctx.clone() }));
    map.insert("grep".to_string(), Rc::new(SearchCommand { is_rg: false, ctx: ctx.clone() }));
    map.insert("fd".to_string(), Rc::new(FdCommand { ctx: ctx.clone() }));
    map.insert("find".to_string(), Rc::new(FindCommand { ctx: ctx.clone() }));
    map.insert("ls".to_string(), Rc::new(LsCommand { ctx: ctx.clone() }));
    map.insert("cat".to_string(), Rc::new(CatCommand { ctx: ctx.clone() }));
    map.insert("head".to_string(), Rc::new(HeadCommand { ctx: ctx.clone() }));
    map.insert("tail".to_string(), Rc::new(TailCommand { ctx: ctx.clone() }));
    map.insert("wc".to_string(), Rc::new(WcCommand { ctx: ctx.clone() }));
    map.insert("sort".to_string(), Rc::new(SortCommand { ctx: ctx.clone() }));
    map.insert("uniq".to_string(), Rc::new(UniqCommand { ctx: ctx.clone() }));
    map.insert("sed".to_string(), Rc::new(SedCommand { ctx: ctx.clone() }));
    map.insert("diff".to_string(), Rc::new(DiffCommand { ctx: ctx.clone() }));
    map.insert("[".to_string(), Rc::new(BracketTestCommand { stats: ctx.stats.clone() }));
    map.insert("cut".to_string(), Rc::new(CutCommand { ctx: ctx.clone() }));
    map.insert("tr".to_string(), Rc::new(TrCommand { stats: ctx.stats.clone() }));
    map.insert("tee".to_string(), Rc::new(TeeCommand { ctx: ctx.clone() }));
    map.insert("xargs".to_string(), Rc::new(XargsCommand { ctx: ctx.clone() }));
    map.insert("nl".to_string(), Rc::new(NlCommand { ctx: ctx.clone() }));
    map.insert("stat".to_string(), Rc::new(StatCommand { ctx: ctx.clone() }));
    map.insert("du".to_string(), Rc::new(DuCommand { ctx: ctx.clone() }));
    map.insert("basename".to_string(), Rc::new(PathUtilCommand { ctx: ctx.clone(), kind: PathUtilKind::Basename }));
    map.insert("dirname".to_string(), Rc::new(PathUtilCommand { ctx: ctx.clone(), kind: PathUtilKind::Dirname }));
    map.insert("realpath".to_string(), Rc::new(PathUtilCommand { ctx: ctx.clone(), kind: PathUtilKind::Realpath }));
    map.insert("touch".to_string(), Rc::new(TouchCommand { ctx: ctx.clone() }));
    map.insert("printf".to_string(), Rc::new(PrintfCommand { stats: ctx.stats.clone() }));
    map.insert("which".to_string(), Rc::new(WhichCommand { stats: ctx.stats.clone() }));
    map.insert("env".to_string(), Rc::new(EnvCommand { ctx: ctx.clone() }));
    map.insert("fold".to_string(), Rc::new(FoldCommand { ctx: ctx.clone() }));
    map.insert("compact".to_string(), Rc::new(CompactCommand { ctx: ctx.clone() }));
    map.insert("awk".to_string(), Rc::new(AwkCommand { ctx: ctx.clone() }));
    map.insert("jq".to_string(), Rc::new(JqCommand { ctx: ctx.clone() }));
    map.insert("outline".to_string(), Rc::new(OutlineCommand { ctx: ctx.clone() }));
    map.insert("slice".to_string(), Rc::new(SliceCommand { ctx: ctx.clone() }));
    map.insert(
        "fetch".to_string(),
        Rc::new(FetchCommand {
            ctx: ctx.clone(),
            fetch_pipes: Arc::new(info.fetch_pipes.clone()),
            has_unpiped_fetch: info.has_unpiped_fetch,
            is_single_fetch: info.is_single_fetch,
        }),
    );
    map.insert("websearch".to_string(), Rc::new(WebsearchCommand { stats: ctx.stats.clone() }));
    map.insert("mkdir".to_string(), Rc::new(GuardedMkdirCommand { ctx: ctx.clone() }));
    map.insert("rm".to_string(), Rc::new(GuardedRmCommand { ctx: ctx.clone() }));
    map.insert("cp".to_string(), Rc::new(GuardedCpCommand { ctx: ctx.clone() }));
    map.insert("mv".to_string(), Rc::new(GuardedMvCommand { ctx: ctx.clone() }));
    map.insert("unset".to_string(), Rc::new(WindowsUnsetCommand { stats: ctx.stats.clone() }));
    if let Some(ref root_dir) = ctx.root {
        map.insert("cd".to_string(), Rc::new(GuardedCdCommand { stats: ctx.stats.clone(), root: root_dir.clone() }));
    }
    for alias in &info.builtin_aliases {
        let lower = alias.to_ascii_lowercase();
        if let Some(target) = map.get(&lower).cloned() {
            map.insert(alias.clone(), target);
        }
    }
    for ext_name in &info.externals {
        if !map.contains_key(ext_name) {
            map.insert(
                ext_name.clone(),
                Rc::new(ExternalWinCommand {
                    command_name: ext_name.clone(),
                    ctx: ctx.clone(),
                    deadline,
                }),
            );
        }
    }
    map
}

struct WindowsUnsetCommand {
    stats: Arc<ExecStats>,
}

impl ShellCommand for WindowsUnsetCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        let mut after_dashdash = false;
        let mut names = Vec::new();
        for arg in arg_strings(&context.args) {
            if !after_dashdash && arg == "--" {
                after_dashdash = true;
                continue;
            }
            if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
                for ch in arg[1..].chars() {
                    if ch != 'v' {
                        let _ = context.stderr.write_line(&format!("unset: unsupported flag: -{ch}"));
                        return Box::pin(futures::future::ready(ExecuteResult::Continue(
                            1,
                            Vec::new(),
                            Vec::new(),
                        )));
                    }
                }
                continue;
            }
            names.push(arg);
        }
        let mut changes = Vec::new();
        for name in names {
            let upper = name.to_ascii_uppercase();
            changes.push(EnvChange::UnsetVar(OsString::from(&upper)));
            if upper != name {
                changes.push(EnvChange::UnsetVar(OsString::from(&name)));
            }
        }
        Box::pin(futures::future::ready(ExecuteResult::Continue(
            0,
            changes,
            Vec::new(),
        )))
    }
}

async fn write_pipes_async(
    mut stdout: ShellPipeWriter,
    mut stderr: ShellPipeWriter,
    out: Vec<u8>,
    err: Vec<u8>,
) {
    if out.is_empty() && err.is_empty() {
        return;
    }
    let _ = tokio::task::spawn_blocking(move || {
        if !out.is_empty() {
            let _ = stdout.write_all(&out);
        }
        if !err.is_empty() {
            let _ = stderr.write_all(&err);
        }
    })
    .await;
}

struct FetchCommand {
    ctx: ExecCtx,
    fetch_pipes: Arc<Vec<FetchPipeSpec>>,
    has_unpiped_fetch: bool,
    is_single_fetch: bool,
}

impl ShellCommand for FetchCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        let fetch_pipes = self.fetch_pipes.clone();
        let has_unpiped_fetch = self.has_unpiped_fetch;
        let is_single_fetch = self.is_single_fetch;
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdout = context.stdout;
            let mut stderr = context.stderr;

            let (is_piped, pipe_lines) = if let Some((_, piped, lines)) =
                fetch_pipes.iter().find(|(ak, _, _)| *ak == args)
            {
                (*piped, *lines)
            } else if !has_unpiped_fetch && fetch_pipes.len() == 1 {
                (fetch_pipes[0].1, fetch_pipes[0].2)
            } else {
                (false, None)
            };

            let opts = match parse_fetch_args(&args, &cwd, pipe_lines.map(|n| (1, n)), &ctx) {
                Ok(o) => o,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    let code = if msg.starts_with("[blocked by --root") { 1 } else { 2 };
                    return ExecuteResult::from_exit_code(code);
                }
            };

            let out_saved = opts.out_file.clone();
            let res = web::fetch_url(opts).await;
            if let Some(p) = out_saved {
                if res.exit_code == 0 {
                    workspace_cache::global().invalidate_file_mutation(&p, true);
                }
            }
            if let Ok(mut tag) = ctx.stats.web_tag.lock() {
                *tag = Some(res.web_tag);
            }
            ctx.stats.web_hits.fetch_add(1, Ordering::Relaxed);
            ctx.stats.web_raw_bytes.fetch_add(res.original_bytes, Ordering::Relaxed);
            if res.from_cache {
                ctx.stats.web_cached_hits.fetch_add(1, Ordering::Relaxed);
            }
            if is_single_fetch && !is_piped {
                if let Ok(mut sr) = ctx.stats.source_ref.lock() {
                    *sr = res.source_ref;
                }
            }
            write_pipes_async(stdout, stderr, res.stdout.into_bytes(), res.stderr.into_bytes()).await;
            ExecuteResult::from_exit_code(res.exit_code)
        }
        .boxed_local()
    }
}

fn parse_fetch_line_range(v: &str) -> Result<(usize, usize), String> {
    if let Some((a, b)) = v.split_once('-') {
        let start: usize = a
            .trim()
            .parse()
            .map_err(|_| format!("fetch: invalid --lines '{v}' (expected N or START-END)"))?;
        let end: usize = b
            .trim()
            .parse()
            .map_err(|_| format!("fetch: invalid --lines '{v}' (expected N or START-END)"))?;
        if start == 0 || end < start {
            return Err(format!(
                "fetch: invalid --lines '{v}' (expected 1 <= START <= END)"
            ));
        }
        Ok((start, end))
    } else {
        let n: usize = v
            .trim()
            .parse()
            .map_err(|_| format!("fetch: invalid --lines '{v}' (expected N or START-END)"))?;
        if n == 0 {
            return Err(format!("fetch: invalid --lines '{v}' (must be >= 1)"));
        }
        Ok((1, n))
    }
}

fn parse_fetch_args(
    args: &[String],
    cwd: &Path,
    default_lines: Option<(usize, usize)>,
    ctx: &ExecCtx,
) -> Result<web::FetchOptions, String> {
    let mut url: Option<String> = None;
    let mut raw = false;
    let mut fresh = false;
    let mut keep_links = false;
    let mut max_chars = 0usize;
    let mut lines = default_lines;
    let mut find: Option<String> = None;
    let mut section: Option<String> = None;
    let mut query: Option<String> = None;
    let mut timeout_ms: Option<u64> = None;
    let mut out_file: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        match arg.as_str() {
            "--raw" => raw = true,
            "--fresh" => fresh = true,
            "--links" => keep_links = true,
            "--max-chars" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: --max-chars requires a number")?;
                max_chars = v.parse().map_err(|_| format!("fetch: invalid --max-chars '{v}'"))?;
            }
            "--lines" | "-n" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: --lines requires N or START-END")?;
                lines = Some(parse_fetch_line_range(v)?);
            }
            "--find" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: --find requires a regex")?;
                find = Some(v.clone());
            }
            "--section" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: --section requires a heading query")?;
                section = Some(v.clone());
            }
            "--query" | "--q" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: --query requires search terms")?;
                query = Some(v.clone());
            }
            "--timeout" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: --timeout requires milliseconds")?;
                timeout_ms = Some(v.parse().map_err(|_| format!("fetch: invalid --timeout '{v}'"))?);
            }
            "-o" | "--output" => {
                i += 1;
                let v = args.get(i).ok_or("fetch: -o requires a file path")?;
                out_file = Some(ctx.resolve_path(cwd, v, PathAccess::Write)?);
            }
            s if s.starts_with("--max-chars=") => {
                let v = &s[12..];
                max_chars = v.parse().map_err(|_| format!("fetch: invalid --max-chars '{v}'"))?;
            }
            s if s.starts_with("--lines=") => {
                let v = &s[8..];
                lines = Some(parse_fetch_line_range(v)?);
            }
            s if s.starts_with("--find=") => find = Some(s[7..].to_string()),
            s if s.starts_with("--section=") => section = Some(s[10..].to_string()),
            s if s.starts_with("--query=") => query = Some(s[8..].to_string()),
            s if s.starts_with("--q=") => query = Some(s[4..].to_string()),
            s if s.starts_with("--timeout=") => {
                let v = &s[10..];
                timeout_ms = Some(v.parse().map_err(|_| format!("fetch: invalid --timeout '{v}'"))?);
            }
            s if s.starts_with("-o") && s.len() > 2 => {
                out_file = Some(ctx.resolve_path(cwd, &s[2..], PathAccess::Write)?);
            }
            s if s.starts_with('-') => {
                return Err(format!("fetch: unsupported flag '{s}'"));
            }
            _ => {
                if url.is_some() {
                    return Err(format!("fetch: unexpected extra argument '{arg}'"));
                }
                url = Some(arg.clone());
            }
        }
        i += 1;
    }

    let url = url.ok_or_else(|| "fetch: missing URL (usage: fetch <url> [--raw] [--fresh] [--links] [--lines A-B] [--find RE] [--section HD] [--query Q] [-o FILE])".to_string())?;
    Ok(web::FetchOptions {
        url,
        raw,
        fresh,
        keep_links,
        max_chars,
        lines,
        find,
        section,
        query,
        timeout_ms,
        out_file,
    })
}

struct WebsearchCommand {
    stats: Arc<ExecStats>,
}

impl ShellCommand for WebsearchCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        let stats = self.stats.clone();
        async move {
            let args = arg_strings(&context.args);
            let stdout = context.stdout;
            let mut stderr = context.stderr;

            let env = context.state.env_vars().clone();
            let opts = match parse_websearch_args(&args) {
                Ok(o) => o,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    return ExecuteResult::from_exit_code(2);
                }
            };

            let res = web::run_websearch_with_env(opts, &env).await;
            if let Ok(mut tag) = stats.web_tag.lock() {
                *tag = Some(res.web_tag);
            }
            stats.web_hits.fetch_add(res.fetched_pages.max(1), Ordering::Relaxed);
            stats.web_raw_bytes.fetch_add(res.original_bytes, Ordering::Relaxed);
            stats.web_cached_hits.fetch_add(res.cached_hits, Ordering::Relaxed);
            write_pipes_async(stdout, stderr, res.stdout.into_bytes(), res.stderr.into_bytes()).await;
            ExecuteResult::from_exit_code(res.exit_code)
        }
        .boxed_local()
    }
}

fn parse_websearch_args(args: &[String]) -> Result<web::SearchOptions, String> {
    let mut query_parts: Vec<String> = Vec::new();
    let mut limit: usize = 8;
    let mut fetch_count: usize = 0;
    let mut max_chars: Option<usize> = None;
    let mut fresh = false;
    let mut timeout_ms: Option<u64> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        match arg.as_str() {
            "--fresh" => fresh = true,
            "-n" | "--limit" => {
                i += 1;
                let v = args.get(i).ok_or("websearch: -n requires a number")?;
                limit = v.parse().map_err(|_| format!("websearch: invalid -n '{v}'"))?;
            }
            "--fetch" => {
                i += 1;
                let v = args.get(i).ok_or("websearch: --fetch requires a number")?;
                fetch_count = v.parse().map_err(|_| format!("websearch: invalid --fetch '{v}'"))?;
            }
            "--max-chars" => {
                i += 1;
                let v = args.get(i).ok_or("websearch: --max-chars requires a number")?;
                max_chars = Some(v.parse().map_err(|_| format!("websearch: invalid --max-chars '{v}'"))?);
            }
            "--timeout" => {
                i += 1;
                let v = args.get(i).ok_or("websearch: --timeout requires milliseconds")?;
                timeout_ms = Some(v.parse().map_err(|_| format!("websearch: invalid --timeout '{v}'"))?);
            }
            s if s.starts_with("--fetch=") => {
                let v = &s[8..];
                fetch_count = v.parse().map_err(|_| format!("websearch: invalid --fetch '{v}'"))?;
            }
            s if s.starts_with("--max-chars=") => {
                let v = &s[12..];
                max_chars = Some(v.parse().map_err(|_| format!("websearch: invalid --max-chars '{v}'"))?);
            }
            s if s.starts_with("--timeout=") => {
                let v = &s[10..];
                timeout_ms = Some(v.parse().map_err(|_| format!("websearch: invalid --timeout '{v}'"))?);
            }
            s if s.starts_with("-n") && s.len() > 2 => {
                let v = &s[2..];
                limit = v.parse().map_err(|_| format!("websearch: invalid -n '{v}'"))?;
            }
            s if s.starts_with('-') => {
                return Err(format!("websearch: unsupported flag '{s}'"));
            }
            _ => query_parts.push(arg.clone()),
        }
        i += 1;
    }

    if query_parts.is_empty() {
        return Err("websearch: missing query (usage: websearch <query> [-n 8] [--fetch N] [--max-chars N])".to_string());
    }
    let effective_limit = limit.max(fetch_count).max(1);
    Ok(web::SearchOptions {
        query: query_parts.join(" "),
        limit: effective_limit,
        fetch_count,
        max_chars,
        fresh,
        timeout_ms,
    })
}

struct PipeReadAdapter(ShellPipeReader);

impl io::Read for PipeReadAdapter {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.read(buf)
    }
}

struct ExternalWinCommand {
    command_name: String,
    ctx: ExecCtx,
    deadline: Option<Instant>,
}

impl ShellCommand for ExternalWinCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_external.store(true, Ordering::Relaxed);
        let command_name = self.command_name.clone();
        let ctx = self.ctx.clone();
        let deadline = self.deadline;

        async move {
            if let Some(code) = context.state.kill_signal().aborted_code() {
                return ExecuteResult::from_exit_code(code);
            }
            let cwd = context.state.cwd().clone();
            let env = context.state.env_vars().clone();
            let args = context.args;
            let has_stdin = stdin_is_connected(&context.stdin);
            let stdin_opt = if has_stdin {
                Some(PipeReadAdapter(context.stdin))
            } else {
                None
            };
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;

            let stats_for_ext = ctx.stats.clone();
            let abort_ev = ctx.abort_event.clone();
            let code = tokio::task::spawn_blocking(move || {
                let exe = match runner_win::resolve_executable(OsStr::new(&command_name), &cwd, &env) {
                    Ok(p) => p,
                    Err(msg) => {
                        let _ = stderr.write_line(&msg);
                        return if msg.contains("command not found") { 127 } else { 1 };
                    }
                };
                match runner_win::run_external(
                    &exe,
                    &args,
                    &cwd,
                    &env,
                    stdin_opt,
                    deadline,
                    &stats_for_ext.abort_flag,
                    abort_ev.as_deref(),
                ) {
                    Ok(ext) => {
                        if ext.reaped_helpers > 0 {
                            stats_for_ext
                                .reaped_helpers
                                .fetch_add(ext.reaped_helpers, Ordering::Relaxed);
                        }
                        if ext.timed_out {
                            stats_for_ext.timed_out.store(true, Ordering::Relaxed);
                        }
                        if !ext.stdout.is_empty() {
                            let _ = stdout.write_all(&ext.stdout);
                        }
                        if !ext.stderr.is_empty() {
                            let _ = stderr.write_all(&ext.stderr);
                        }
                        ext.exit_code
                    }
                    Err(msg) => {
                        let _ = stderr.write_line(&msg);
                        1
                    }
                }
            })
            .await
            .unwrap_or(1);

            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

/// Runs a single command string in `deno_task_shell` with embedded multi-threaded built-ins.
pub async fn run_command(
    cmd: &str,
    cwd: Option<&str>,
    timeout_ms: Option<u64>,
) -> anyhow::Result<RunOutput> {
    run_command_with_root(cmd, cwd, timeout_ms, None).await
}

/// Runs a single command string, optionally fenced inside canonical `root`.
pub async fn run_command_with_root(
    cmd: &str,
    cwd: Option<&str>,
    timeout_ms: Option<u64>,
    root: Option<&Path>,
) -> anyhow::Result<RunOutput> {
    run_command_with_root_and_env(cmd, cwd, timeout_ms, root, None).await
}

fn quick_error_output(start: Instant, msg: &str, exit_code: i32) -> RunOutput {
    let elapsed = start.elapsed();
    RunOutput {
        stdout: String::new(),
        stderr: if msg.ends_with('\n') {
            msg.to_string()
        } else {
            format!("{msg}\n")
        },
        exit_code,
        elapsed_ms: elapsed.as_millis(),
        elapsed_us: elapsed.as_micros(),
        used_builtin: true,
        used_external: false,
        reaped_helpers: 0,
        timed_out: false,
        web_tag: None,
        hint: None,
        source_ref: None,
        web_raw_bytes: 0,
        web_hits: 0,
        web_cached_hits: 0,
    }
}

async fn run_command_with_root_and_env(
    cmd: &str,
    cwd: Option<&str>,
    timeout_ms: Option<u64>,
    root: Option<&Path>,
    extra_env: Option<&HashMap<OsString, OsString>>,
) -> anyhow::Result<RunOutput> {
    run_command_with_root_env_and_files(cmd, cwd, timeout_ms, root, extra_env, Vec::new()).await
}

async fn run_command_with_root_env_and_files(
    cmd: &str,
    cwd: Option<&str>,
    timeout_ms: Option<u64>,
    root: Option<&Path>,
    extra_env: Option<&HashMap<OsString, OsString>>,
    allowed_read_files: Vec<PathBuf>,
) -> anyhow::Result<RunOutput> {
    let start = Instant::now();
    let root_owned = root
        .map(|r| canonicalize_clean(r).map_err(|_| blocked_root_err()))
        .transpose()
        .map_err(anyhow::Error::msg)?;
    let resolved_cwd = match (&root_owned, cwd) {
        (Some(r), None) => r.clone(),
        (Some(r), Some(raw)) if raw.trim().is_empty() => r.clone(),
        (Some(r), Some(raw)) => {
            let candidate = resolve_arg_path(r, raw);
            match check_path_within_root_access(r, &candidate, PathAccess::Read) {
                Ok(ok_path) => ok_path,
                Err(msg) => return Ok(quick_error_output(start, &msg, 1)),
            }
        }
        (None, _) => resolve_cwd(cwd)?,
    };
    if root_owned.is_some() && !resolved_cwd.is_dir() {
        return Ok(quick_error_output(
            start,
            &format!("cwd is not an existing directory: {}", resolved_cwd.display()),
            1,
        ));
    }

    let normalized_cmd = preprocess_command(cmd);
    let mut list = parser::parse(&normalized_cmd)
        .map_err(|e| anyhow::anyhow!("shell parse error: {e}"))?;

    let mut ast_info = AstWalkInfo::default();
    if let Some(extra) = extra_env {
        ast_info.extra_env_upper = extra
            .keys()
            .map(|k| k.to_string_lossy().to_ascii_uppercase())
            .collect();
    }
    if let Err(msg) = collect_ast_commands(&list, &resolved_cwd, root_owned.as_deref(), &mut ast_info) {
        return Ok(quick_error_output(start, &msg, 1));
    }
    uppercase_var_names(&mut list);

    let stats = Arc::new(ExecStats::default());
    if ast_info.has_builtin {
        stats.used_builtin.store(true, Ordering::Relaxed);
    }
    if !ast_info.externals.is_empty() {
        stats.used_external.store(true, Ordering::Relaxed);
    }

    let abort_event = if timeout_ms.is_some() {
        runner_win::create_manual_reset_event().ok().map(Arc::new)
    } else {
        None
    };

    let mut env_vars = runner_win::cached_process_env();
    if let Some(extra) = extra_env {
        for (k, v) in extra {
            let stale_key = env_vars
                .keys()
                .find(|existing| existing.to_string_lossy().eq_ignore_ascii_case(&k.to_string_lossy()))
                .cloned();
            if let Some(sk) = stale_key {
                env_vars.remove(&sk);
            }
            env_vars.insert(k.clone(), v.clone());
        }
    }
    let handle = tokio::runtime::Handle::current();
    let stats_for_thread = stats.clone();
    let deadline = timeout_ms.map(|ms| Instant::now() + Duration::from_millis(ms));
    let ctx = ExecCtx {
        stats: stats_for_thread.clone(),
        root: root_owned,
        abort_event: abort_event.clone(),
        allowed_read_files: Arc::new(allowed_read_files),
    };

    let (exit_code, stdout, stderr) = tokio::task::spawn_blocking(move || -> anyhow::Result<(i32, String, String)> {
        let local = tokio::task::LocalSet::new();
        handle.block_on(local.run_until(async move {
            let custom_commands = build_custom_commands(&ctx, &ast_info, deadline);
            let kill_signal = KillSignal::default();
            let state = ShellState::new(env_vars, resolved_cwd, custom_commands, kill_signal.clone());

            let stdin = match File::open("NUL") {
                Ok(f) => ShellPipeReader::from_std(f),
                Err(_) => {
                    let (r, w) = pipe();
                    drop(w);
                    r
                }
            };
            let (stdout_r, stdout_w) = pipe();
            let (stderr_r, stderr_w) = pipe();

            let stdout_handle = tokio::task::spawn_blocking(move || {
                let mut buf = Vec::new();
                let _ = stdout_r.pipe_to(&mut buf);
                runner_win::decode_win_bytes(&buf)
            });
            let stderr_handle = tokio::task::spawn_blocking(move || {
                let mut buf = Vec::new();
                let _ = stderr_r.pipe_to(&mut buf);
                runner_win::decode_win_bytes(&buf)
            });

            let exec_fut = execute_with_pipes(list, state, stdin, stdout_w, stderr_w);
            let exit_code = if let Some(ms) = timeout_ms {
                let stats_timer = stats_for_thread.clone();
                let kill_timer = kill_signal.clone();
                let ev_timer = abort_event.clone();
                let timer_handle = tokio::task::spawn_local(async move {
                    tokio::time::sleep(Duration::from_millis(ms)).await;
                    stats_timer.timed_out.store(true, Ordering::Relaxed);
                    stats_timer.abort_flag.store(true, Ordering::Relaxed);
                    if let Some(ref ev) = ev_timer {
                        runner_win::signal_event(ev);
                    }
                    kill_timer.send(SignalKind::SIGKILL);
                });
                let code = match tokio::time::timeout(Duration::from_millis(ms.saturating_add(200)), exec_fut).await {
                    Ok(code) => {
                        if stats_for_thread.timed_out.load(Ordering::Relaxed) {
                            124
                        } else {
                            code
                        }
                    }
                    Err(_) => {
                        stats_for_thread.timed_out.store(true, Ordering::Relaxed);
                        stats_for_thread.abort_flag.store(true, Ordering::Relaxed);
                        if let Some(ref ev) = abort_event {
                            runner_win::signal_event(ev);
                        }
                        kill_signal.send(SignalKind::SIGKILL);
                        124
                    }
                };
                timer_handle.abort();
                code
            } else {
                exec_fut.await
            };

            let stdout = stdout_handle.await.unwrap_or_default();
            let stderr = stderr_handle.await.unwrap_or_default();
            Ok((exit_code, stdout, stderr))
        }))
    })
    .await??;

    let elapsed = start.elapsed();
    let elapsed_ms = elapsed.as_millis();
    let elapsed_us = elapsed.as_micros();
    let web_tag = stats.web_tag.lock().ok().and_then(|g| g.clone());
    let hint = stats.hint.lock().ok().and_then(|g| g.clone());
    let source_ref = stats.source_ref.lock().ok().and_then(|g| g.clone());
    Ok(RunOutput {
        stdout,
        stderr,
        exit_code,
        elapsed_ms,
        elapsed_us,
        used_builtin: stats.used_builtin.load(Ordering::Relaxed),
        used_external: stats.used_external.load(Ordering::Relaxed),
        reaped_helpers: stats.reaped_helpers.load(Ordering::Relaxed),
        timed_out: stats.timed_out.load(Ordering::Relaxed),
        web_tag,
        hint,
        source_ref,
        web_raw_bytes: stats.web_raw_bytes.load(Ordering::Relaxed),
        web_hits: stats.web_hits.load(Ordering::Relaxed),
        web_cached_hits: stats.web_cached_hits.load(Ordering::Relaxed),
    })
}

/// Runs N independent commands in parallel across CPU threads.
pub async fn run_batch(jobs: Vec<BatchJob>, max_concurrency: Option<usize>) -> BatchOutput {
    run_batch_with_root(jobs, max_concurrency, None).await
}

/// Runs N commands in parallel, optionally fenced inside canonical `root`.
pub async fn run_batch_with_root(
    jobs: Vec<BatchJob>,
    max_concurrency: Option<usize>,
    root: Option<&Path>,
) -> BatchOutput {
    run_batch_with_opts(jobs, max_concurrency, root, false).await
}

#[derive(Clone)]
struct JobDone {
    ok: bool,
    out_val: String,
    file_val: Option<PathBuf>,
}

struct BatchTempCleaner(Arc<parking_lot::Mutex<Vec<PathBuf>>>);

impl Drop for BatchTempCleaner {
    fn drop(&mut self) {
        let paths = std::mem::take(&mut *self.0.lock());
        for p in paths {
            let _ = fs::remove_file(p);
        }
    }
}

fn validate_batch_dag(jobs: &[BatchJob]) -> Result<(), String> {
    let mut id_to_idx: HashMap<&str, usize> = HashMap::new();
    let mut id_lower: HashSet<String> = HashSet::new();
    for (i, job) in jobs.iter().enumerate() {
        if let Some(ref id) = job.id {
            if id.is_empty() || !id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return Err(format!(
                    "invalid job id '{id}' (must match [A-Za-z0-9_]+)"
                ));
            }
            if !id_lower.insert(id.to_ascii_lowercase()) {
                return Err(format!("duplicate job id '{id}' (case-insensitive collision on Windows)"));
            }
            id_to_idx.insert(id.as_str(), i);
        }
    }
    for job in jobs {
        for dep in job.after.iter().chain(job.after_any.iter()) {
            if !id_to_idx.contains_key(dep.as_str()) {
                return Err(format!("unknown dependency id '{dep}'"));
            }
        }
    }
    // Kahn's topological check for cycles
    let n = jobs.len();
    let mut indeg = vec![0usize; n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, job) in jobs.iter().enumerate() {
        let mut seen = HashSet::new();
        for dep in job.after.iter().chain(job.after_any.iter()) {
            let d = id_to_idx[dep.as_str()];
            if seen.insert(d) {
                indeg[i] += 1;
                rev[d].push(i);
            }
        }
    }
    let mut q: VecDeque<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut visited = 0usize;
    while let Some(u) = q.pop_front() {
        visited += 1;
        for &v in &rev[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push_back(v);
            }
        }
    }
    if visited != n {
        return Err("dependency cycle detected in run_batch `after` graph".into());
    }
    Ok(())
}

/// Runs N commands in parallel or topological DAG order, with optional fail-fast cancellation.
pub async fn run_batch_with_opts(
    jobs: Vec<BatchJob>,
    max_concurrency: Option<usize>,
    root: Option<&Path>,
    fail_fast: bool,
) -> BatchOutput {
    let start = Instant::now();
    let default_conc = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(8)
        .min(32);
    let conc = max_concurrency.unwrap_or(default_conc).clamp(1, 32);

    let has_dag = jobs
        .iter()
        .any(|j| !j.after.is_empty() || !j.after_any.is_empty() || j.id.is_some());

    if !has_dag && !fail_fast {
        let sem = Arc::new(tokio::sync::Semaphore::new(conc));
        let futs = jobs.into_iter().map(|job| {
            let sem = sem.clone();
            async move {
                let _permit = sem
                    .acquire()
                    .await
                    .map_err(|e| format!("semaphore error: {e}"))?;
                run_command_with_root(&job.cmd, job.cwd.as_deref(), job.timeout_ms, root)
                    .await
                    .map_err(|e| e.to_string())
            }
        });
        let results = futures::future::join_all(futs).await;
        return BatchOutput {
            results,
            total_elapsed_ms: start.elapsed().as_millis(),
        };
    }

    if let Err(err) = validate_batch_dag(&jobs) {
        let results = jobs.iter().map(|_| Err(err.clone())).collect();
        return BatchOutput {
            results,
            total_elapsed_ms: start.elapsed().as_millis(),
        };
    }

    let n = jobs.len();
    let sem = Arc::new(tokio::sync::Semaphore::new(conc));
    let notify = Arc::new(tokio::sync::Notify::new());
    let aborted = Arc::new(AtomicBool::new(false));
    let id_map: Arc<HashMap<String, usize>> = Arc::new(
        jobs.iter()
            .enumerate()
            .filter_map(|(i, j)| j.id.as_ref().map(|id| (id.clone(), i)))
            .collect(),
    );
    let referenced_ids: Arc<HashSet<usize>> = Arc::new(
        jobs.iter()
            .flat_map(|j| j.after.iter().chain(j.after_any.iter()))
            .filter_map(|dep| id_map.get(dep).copied())
            .collect(),
    );
    let temp_files = Arc::new(parking_lot::Mutex::new(Vec::<PathBuf>::new()));
    let _temp_cleaner = BatchTempCleaner(temp_files.clone());
    let done_states: Arc<parking_lot::Mutex<Vec<Option<JobDone>>>> =
        Arc::new(parking_lot::Mutex::new(vec![None; n]));

    let futs = jobs.into_iter().map(|job| {
        let sem = sem.clone();
        let notify = notify.clone();
        let aborted = aborted.clone();
        let id_map = id_map.clone();
        let referenced_ids = referenced_ids.clone();
        let temp_files = temp_files.clone();
        let done_states = done_states.clone();
        let my_idx = job
            .id
            .as_ref()
            .and_then(|id| id_map.get(id).copied());

        async move {
            let mut dep_env: HashMap<OsString, OsString> = HashMap::new();
            let mut dep_allowed_files: Vec<PathBuf> = Vec::new();
            let mut skip_reason: Option<String> = None;
            let has_after_any = !job.after_any.is_empty();

            if !job.after.is_empty() || has_after_any {
                loop {
                    let mut notified = std::pin::pin!(notify.notified());
                    notified.as_mut().enable();
                    {
                        let guard = done_states.lock();
                        let mut all_ready = true;
                        for dep_id in &job.after {
                            let d_idx = id_map[dep_id];
                            match &guard[d_idx] {
                                None => {
                                    all_ready = false;
                                }
                                Some(st) if !st.ok => {
                                    skip_reason = Some(format!("skipped: dependency '{dep_id}' failed"));
                                    break;
                                }
                                Some(st) => {
                                    dep_env.insert(OsString::from(format!("OUT_{dep_id}")), OsString::from(&st.out_val));
                                    if let Some(ref fp) = st.file_val {
                                        dep_env.insert(
                                            OsString::from(format!("FILE_{dep_id}")),
                                            fp.as_os_str().to_os_string(),
                                        );
                                        dep_allowed_files.push(fp.clone());
                                    }
                                }
                            }
                        }
                        if skip_reason.is_none() {
                            for dep_id in &job.after_any {
                                let d_idx = id_map[dep_id];
                                match &guard[d_idx] {
                                    None => {
                                        all_ready = false;
                                    }
                                    Some(st) => {
                                        dep_env.insert(OsString::from(format!("OUT_{dep_id}")), OsString::from(&st.out_val));
                                        if let Some(ref fp) = st.file_val {
                                            dep_env.insert(
                                                OsString::from(format!("FILE_{dep_id}")),
                                                fp.as_os_str().to_os_string(),
                                            );
                                            dep_allowed_files.push(fp.clone());
                                        }
                                    }
                                }
                            }
                        }
                        if skip_reason.is_some() || all_ready {
                            break;
                        }
                    }
                    if fail_fast && !has_after_any && aborted.load(Ordering::Relaxed) {
                        skip_reason = Some("skipped: fail_fast aborted batch".to_string());
                        break;
                    }
                    notified.await;
                }
            }

            let res: Result<RunOutput, String> = if let Some(reason) = skip_reason {
                Err(reason)
            } else if fail_fast && !has_after_any && aborted.load(Ordering::Relaxed) {
                Err("skipped: fail_fast aborted batch".to_string())
            } else {
                let _permit = sem
                    .acquire()
                    .await
                    .map_err(|e| format!("semaphore error: {e}"))?;
                if fail_fast && !has_after_any && aborted.load(Ordering::Relaxed) {
                    Err("skipped: fail_fast aborted batch".to_string())
                } else {
                    run_command_with_root_env_and_files(
                        &job.cmd,
                        job.cwd.as_deref(),
                        job.timeout_ms,
                        root,
                        if dep_env.is_empty() { None } else { Some(&dep_env) },
                        dep_allowed_files,
                    )
                    .await
                    .map_err(|e| e.to_string())
                }
            };

            let ok = res
                .as_ref()
                .map(|r| r.exit_code == 0 && !r.timed_out)
                .unwrap_or(false);
            if fail_fast && !ok {
                aborted.store(true, Ordering::Relaxed);
            }

            if let Some(idx) = my_idx {
                let (out_val, file_val) = match &res {
                    Ok(r) => {
                        let trimmed = r.stdout.trim_end().to_string();
                        let file_opt = if referenced_ids.contains(&idx) || trimmed.len() > 4096 {
                            crate::output::save_overflow_file(&r.stdout).ok().map(|p| {
                                let canon = canonicalize_clean(&p).unwrap_or(p);
                                temp_files.lock().push(canon.clone());
                                canon
                            })
                        } else {
                            None
                        };
                        let env_val = if trimmed.len() > 16_384 {
                            trimmed[..output::floor_char_boundary(&trimmed, 16_384)].to_string()
                        } else {
                            trimmed
                        };
                        (env_val, file_opt)
                    }
                    Err(_) => (String::new(), None),
                };
                done_states.lock()[idx] = Some(JobDone {
                    ok,
                    out_val,
                    file_val,
                });
                notify.notify_waiters();
            } else if fail_fast && !ok {
                notify.notify_waiters();
            }

            res
        }
    });

    let results = futures::future::join_all(futs).await;
    BatchOutput {
        results,
        total_elapsed_ms: start.elapsed().as_millis(),
    }
}

pub(crate) fn stdin_is_connected(stdin: &ShellPipeReader) -> bool {
    match stdin {
        ShellPipeReader::OsPipe(_) => true,
        ShellPipeReader::StdFile(file) => file
            .metadata()
            .map(|m| m.file_type().is_file())
            .unwrap_or(false),
    }
}

pub(crate) fn arg_strings(args: &[OsString]) -> Vec<String> {
    args.iter()
        .map(|a| a.to_string_lossy().into_owned())
        .collect()
}

pub(crate) fn format_path_display(base: &Path, path: &Path) -> String {
    if let Ok(rel) = path.strip_prefix(base) {
        let s = rel.to_string_lossy().replace('\\', "/");
        return if s.is_empty() { ".".to_string() } else { s };
    }
    let b_s = base.to_string_lossy().replace('/', "\\");
    let b_trim = b_s.trim_end_matches('\\');
    let p_s = path.to_string_lossy().replace('/', "\\");
    let b_low = b_trim.to_ascii_lowercase();
    let p_low = p_s.to_ascii_lowercase();
    if p_low == b_low {
        return ".".to_string();
    }
    if p_low.starts_with(&format!("{b_low}\\")) && p_s.is_char_boundary(b_trim.len() + 1) {
        let s = p_s[b_trim.len() + 1..].replace('\\', "/");
        return if s.is_empty() { ".".to_string() } else { s };
    }
    let s = path.to_string_lossy().replace('\\', "/");
    if s.is_empty() { ".".to_string() } else { s }
}

fn type_extensions(ty: &str) -> &'static [&'static str] {
    match ty {
        "rs" | "rust" => &["rs"],
        "py" | "python" => &["py", "pyi"],
        "js" => &["js", "mjs", "cjs", "jsx"],
        "ts" => &["ts", "mts", "cts", "tsx"],
        "luau" | "lua" => &["luau", "lua"],
        "c" => &["c", "h"],
        "cpp" => &["cpp", "cc", "cxx", "hpp", "hh", "h"],
        "json" => &["json", "jsonc"],
        "toml" => &["toml"],
        "md" | "markdown" => &["md", "mdx"],
        "sh" => &["sh", "bash", "zsh"],
        "yaml" | "yml" => &["yaml", "yml"],
        "html" => &["html", "htm"],
        "css" => &["css", "scss"],
        _ => &[],
    }
}

// ============================================================================
// Built-in: `[` (delegates to `deno_task_shell`'s built-in `test`)
// ============================================================================

struct BracketTestCommand {
    stats: Arc<ExecStats>,
}

impl ShellCommand for BracketTestCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        if context.args.last().and_then(|s| s.to_str()) != Some("]") {
            let mut stderr = context.stderr;
            let _ = stderr.write_line("[: missing ']'");
            return Box::pin(futures::future::ready(ExecuteResult::from_exit_code(2)));
        }
        context.args.pop();
        if let Some(test_cmd) = context.state.resolve_custom_command(OsStr::new("test")) {
            test_cmd.execute(context)
        } else {
            Box::pin(futures::future::ready(ExecuteResult::from_exit_code(2)))
        }
    }
}

// ============================================================================
// Built-in: `rg` / `grep` (parallel `ignore` + `grep-searcher` + `grep-regex`)
// ============================================================================

fn is_default_noise_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | "node_modules" | "__pycache__" | ".venv" | ".mypy_cache" | ".pytest_cache"
    )
}

fn root_has_gitignore(roots: &[PathBuf]) -> bool {
    roots.iter().any(|r| {
        r.join(".gitignore").is_file() || r.join(".git").exists() || r.join(".ignore").is_file()
    })
}

fn emit_skipped_hint(stats: &ExecStats, skipped: usize, flag_hint: &str) {
    if skipped > 0 {
        if let Ok(mut h) = stats.hint.lock() {
            *h = Some(format!("{skipped} hidden/ignored skipped (pass {flag_hint} for all)"));
        }
    }
}

struct SearchCommand {
    is_rg: bool,
    ctx: ExecCtx,
}

impl ShellCommand for SearchCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let is_rg = self.is_rg;
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let has_stdin = stdin_is_connected(&context.stdin);
            let mut stdin = context.stdin;

            let code = tokio::task::spawn_blocking(move || {
                match run_search_sync(is_rg, &args, &cwd, has_stdin, &mut stdin, &ctx) {
                    Ok((code, out, err)) => {
                        if !out.is_empty() {
                            let _ = stdout.write_all(out.as_bytes());
                        }
                        if !err.is_empty() {
                            let _ = stderr.write_all(err.as_bytes());
                        }
                        code
                    }
                    Err((code, err)) => {
                        let _ = stderr.write_line(&err);
                        code
                    }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

struct SearchSink<'a> {
    matcher: &'a grep_regex::RegexMatcher,
    prefix_name: Option<&'a str>,
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    line_nums: bool,
    out: &'a mut String,
    count: u64,
    found_any: Option<&'a AtomicBool>,
}

fn trim_crlf_bytes(mut s: &[u8]) -> &[u8] {
    while s.last().is_some_and(|&b| b == b'\n' || b == b'\r') {
        s = &s[..s.len() - 1];
    }
    s
}

impl Sink for SearchSink<'_> {
    type Error = io::Error;

    fn matched(
        &mut self,
        _searcher: &grep_searcher::Searcher,
        mat: &SinkMatch<'_>,
    ) -> Result<bool, Self::Error> {
        self.count += 1;
        if let Some(flag) = self.found_any {
            flag.store(true, Ordering::Relaxed);
        }
        if self.quiet || self.files_with_matches {
            return Ok(false);
        }
        if self.count_only {
            return Ok(true);
        }
        let line_bytes = trim_crlf_bytes(mat.bytes());
        let lnum = mat.line_number().unwrap_or(0);
        if self.only_matching && !self.invert_match {
            let _ = self.matcher.find_iter(line_bytes, |m| {
                let snip = String::from_utf8_lossy(&line_bytes[m.start()..m.end()]);
                match (self.prefix_name, self.line_nums) {
                    (Some(p), true) => self.out.push_str(&format!("{p}:{lnum}:{snip}\n")),
                    (Some(p), false) => self.out.push_str(&format!("{p}:{snip}\n")),
                    (None, true) => self.out.push_str(&format!("{lnum}:{snip}\n")),
                    (None, false) => self.out.push_str(&format!("{snip}\n")),
                }
                true
            });
        } else {
            let text = String::from_utf8_lossy(line_bytes);
            match (self.prefix_name, self.line_nums) {
                (Some(p), true) => self.out.push_str(&format!("{p}:{lnum}:{text}\n")),
                (Some(p), false) => self.out.push_str(&format!("{p}:{text}\n")),
                (None, true) => self.out.push_str(&format!("{lnum}:{text}\n")),
                (None, false) => self.out.push_str(&format!("{text}\n")),
            }
        }
        Ok(true)
    }

    fn context(
        &mut self,
        _searcher: &grep_searcher::Searcher,
        ctx: &SinkContext<'_>,
    ) -> Result<bool, Self::Error> {
        if self.quiet || self.count_only || self.files_with_matches || self.only_matching {
            return Ok(true);
        }
        if !matches!(ctx.kind(), SinkContextKind::Before | SinkContextKind::After) {
            return Ok(true);
        }
        let line_bytes = trim_crlf_bytes(ctx.bytes());
        let text = String::from_utf8_lossy(line_bytes);
        let lnum = ctx.line_number().unwrap_or(0);
        match (self.prefix_name, self.line_nums) {
            (Some(p), true) => self.out.push_str(&format!("{p}-{lnum}-{text}\n")),
            (Some(p), false) => self.out.push_str(&format!("{p}-{text}\n")),
            (None, true) => self.out.push_str(&format!("{lnum}-{text}\n")),
            (None, false) => self.out.push_str(&format!("{text}\n")),
        }
        Ok(true)
    }

    fn context_break(&mut self, _searcher: &grep_searcher::Searcher) -> Result<bool, Self::Error> {
        if !self.quiet && !self.count_only && !self.files_with_matches && !self.only_matching {
            self.out.push_str("--\n");
        }
        Ok(true)
    }
}

#[allow(clippy::too_many_arguments)]
fn search_slice_matches(
    matcher: &grep_regex::RegexMatcher,
    buf: &[u8],
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    line_nums: bool,
    before_ctx: usize,
    after_ctx: usize,
    max_count: Option<u64>,
    prefix_name: Option<&str>,
) -> Result<(u64, String), String> {
    let mut searcher = SearcherBuilder::new()
        .binary_detection(BinaryDetection::quit(b'\x00'))
        .line_terminator(grep_matcher::LineTerminator::crlf())
        .line_number(true)
        .invert_match(invert_match)
        .before_context(before_ctx)
        .after_context(after_ctx)
        .max_matches(max_count)
        .build();
    let mut out = String::new();
    let mut sink = SearchSink {
        matcher,
        prefix_name,
        invert_match,
        only_matching,
        quiet,
        count_only,
        files_with_matches,
        line_nums,
        out: &mut out,
        count: 0,
        found_any: None,
    };
    searcher
        .search_slice(matcher, buf, &mut sink)
        .map_err(|e| format!("search error: {e}"))?;
    let count = sink.count;
    Ok((count, out))
}

fn run_search_sync(
    is_rg: bool,
    args: &[String],
    cwd: &Path,
    has_stdin: bool,
    stdin: &mut ShellPipeReader,
    ctx: &ExecCtx,
) -> Result<(i32, String, String), (i32, String)> {
    let stats = &ctx.stats;
    let cmd_name = if is_rg { "rg" } else { "grep" };
    let mut ignore_case = false;
    let mut smart_case = false;
    let mut fixed_strings = false;
    let mut word_regexp = false;
    let mut invert_match = false;
    let mut show_line_numbers: Option<bool> = None;
    let mut files_with_matches = false;
    let mut count_only = false;
    let mut per_pattern_counts = false;
    let mut files_mode = false;
    let mut quiet = false;
    let mut only_matching = false;
    let mut hidden = !is_rg;
    let mut no_ignore = !is_rg;
    let mut force_heading: Option<bool> = None;
    let mut max_count: Option<u64> = None;
    let mut max_depth: Option<usize> = None;
    let mut before_ctx: usize = 0;
    let mut after_ctx: usize = 0;
    let mut globs: Vec<(bool, Pattern)> = Vec::new();
    let mut types: Vec<String> = Vec::new();
    let mut patterns: Vec<String> = Vec::new();
    let mut positional: Vec<String> = Vec::new();
    let mut after_dashdash = false;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            i += 1;
            continue;
        }
        if !after_dashdash && arg.starts_with("--") {
            match arg.as_str() {
                "--ignore-case" => ignore_case = true,
                "--smart-case" => smart_case = true,
                "--fixed-strings" => fixed_strings = true,
                "--word-regexp" => word_regexp = true,
                "--invert-match" => invert_match = true,
                "--line-number" => show_line_numbers = Some(true),
                "--no-line-number" => show_line_numbers = Some(false),
                "--files-with-matches" => files_with_matches = true,
                "--count" => count_only = true,
                "--counts" => per_pattern_counts = true,
                "--files" => files_mode = true,
                "--quiet" => quiet = true,
                "--only-matching" => only_matching = true,
                "--hidden" => hidden = true,
                "--no-ignore" => no_ignore = true,
                "--with-filename" => force_heading = Some(true),
                "--no-filename" => force_heading = Some(false),
                "--no-ignore-vcs" => no_ignore = true,
                "--sort" => {
                    if args.get(i + 1).is_some_and(|v| !v.starts_with('-')) {
                        i += 1;
                    }
                }
                "--recursive" | "--extended-regexp" | "--no-heading" | "--heading" | "--column"
                | "--stats" | "--color" | "--text" | "--case-sensitive" => {}
                s if s.starts_with("--color=") || s.starts_with("--sort=") => {}
                "--glob" => {
                    i += 1;
                    let g = args.get(i).ok_or((2, format!("{cmd_name}: --glob requires a value")))?;
                    push_glob(&mut globs, g)?;
                }
                "--type" => {
                    i += 1;
                    let t = args.get(i).ok_or((2, format!("{cmd_name}: --type requires a value")))?;
                    types.push(t.to_ascii_lowercase());
                }
                "--max-count" => {
                    i += 1;
                    let v = args.get(i).ok_or((2, format!("{cmd_name}: --max-count requires a number")))?;
                    max_count = Some(v.parse().map_err(|_| (2, format!("{cmd_name}: invalid max-count '{v}'")))?);
                }
                "--max-depth" => {
                    i += 1;
                    let v = args.get(i).ok_or((2, format!("{cmd_name}: --max-depth requires a number")))?;
                    max_depth = Some(v.parse().map_err(|_| (2, format!("{cmd_name}: invalid max-depth '{v}'")))?);
                }
                "--before-context" => {
                    i += 1;
                    let v = args.get(i).ok_or((2, format!("{cmd_name}: --before-context requires a number")))?;
                    before_ctx = v.parse().map_err(|_| (2, format!("{cmd_name}: invalid context '{v}'")))?;
                }
                "--after-context" => {
                    i += 1;
                    let v = args.get(i).ok_or((2, format!("{cmd_name}: --after-context requires a number")))?;
                    after_ctx = v.parse().map_err(|_| (2, format!("{cmd_name}: invalid context '{v}'")))?;
                }
                "--context" => {
                    i += 1;
                    let v = args.get(i).ok_or((2, format!("{cmd_name}: --context requires a number")))?;
                    let n: usize = v.parse().map_err(|_| (2, format!("{cmd_name}: invalid context '{v}'")))?;
                    before_ctx = n;
                    after_ctx = n;
                }
                "--regexp" => {
                    i += 1;
                    let p = args.get(i).ok_or((2, format!("{cmd_name}: --regexp requires a pattern")))?;
                    patterns.push(p.clone());
                }
                s if s.starts_with("--glob=") => push_glob(&mut globs, &s[7..])?,
                s if s.starts_with("--type=") => types.push(s[7..].to_ascii_lowercase()),
                s if s.starts_with("--max-count=") => {
                    max_count = Some(s[12..].parse().map_err(|_| (2, format!("{cmd_name}: invalid max-count")))?);
                }
                s if s.starts_with("--max-depth=") => {
                    max_depth = Some(s[12..].parse().map_err(|_| (2, format!("{cmd_name}: invalid max-depth")))?);
                }
                _ => return Err((2, format!("{cmd_name}: unsupported flag '{arg}'"))),
            }
            i += 1;
            continue;
        }

        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            let chars: Vec<char> = arg[1..].chars().collect();
            let mut j = 0;
            while j < chars.len() {
                match chars[j] {
                    'i' => ignore_case = true,
                    'S' => smart_case = true,
                    'F' => fixed_strings = true,
                    'w' => word_regexp = true,
                    'v' => invert_match = true,
                    'n' => show_line_numbers = Some(true),
                    'N' => show_line_numbers = Some(false),
                    'l' => files_with_matches = true,
                    'c' => count_only = true,
                    'q' => quiet = true,
                    'o' => only_matching = true,
                    'H' => force_heading = Some(true),
                    'h' | 'I' => force_heading = Some(false),
                    's' => {
                        ignore_case = false;
                        smart_case = false;
                    }
                    '.' => hidden = true,
                    'u' => no_ignore = true,
                    'r' | 'R' | 'E' | 'a' => {}
                    'g' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-g")?;
                        push_glob(&mut globs, &val)?;
                        break;
                    }
                    't' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-t")?;
                        types.push(val.to_ascii_lowercase());
                        break;
                    }
                    'm' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-m")?;
                        max_count = Some(val.parse().map_err(|_| (2, format!("{cmd_name}: invalid -m '{val}'")))?);
                        break;
                    }
                    'A' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-A")?;
                        after_ctx = val.parse().map_err(|_| (2, format!("{cmd_name}: invalid -A '{val}'")))?;
                        break;
                    }
                    'B' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-B")?;
                        before_ctx = val.parse().map_err(|_| (2, format!("{cmd_name}: invalid -B '{val}'")))?;
                        break;
                    }
                    'C' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-C")?;
                        let n: usize = val.parse().map_err(|_| (2, format!("{cmd_name}: invalid -C '{val}'")))?;
                        before_ctx = n;
                        after_ctx = n;
                        break;
                    }
                    'e' => {
                        let val = take_short_val(&chars, j, args, &mut i, cmd_name, "-e")?;
                        patterns.push(val);
                        break;
                    }
                    other => return Err((2, format!("{cmd_name}: unsupported flag '-{other}'"))),
                }
                j += 1;
            }
            i += 1;
            continue;
        }

        positional.push(arg.clone());
        i += 1;
    }

    let mut pos_iter = positional.into_iter();
    if !files_mode && patterns.is_empty() {
        let pat = pos_iter
            .next()
            .ok_or_else(|| (2, format!("{cmd_name}: missing search pattern")))?;
        patterns.push(pat);
    }
    let path_args: Vec<String> = pos_iter.collect();

    if files_mode {
        let roots: Vec<PathBuf> = if path_args.is_empty() {
            vec![ctx
                .resolve_path(cwd, ".", PathAccess::Read)
                .map_err(|m| (1, m))?]
        } else {
            path_args
                .iter()
                .map(|p| ctx.resolve_path(cwd, p, PathAccess::Read).map_err(|m| (1, m)))
                .collect::<Result<Vec<_>, _>>()?
        };
        return run_rg_files(&roots, cwd, hidden, no_ignore, max_depth, &globs, &types, stats);
    }

    let roots: Vec<PathBuf> = if path_args.is_empty() && has_stdin {
        Vec::new()
    } else if path_args.is_empty() {
        vec![ctx
            .resolve_path(cwd, ".", PathAccess::Read)
            .map_err(|m| (1, m))?]
    } else {
        path_args
            .iter()
            .map(|p| ctx.resolve_path(cwd, p, PathAccess::Read).map_err(|m| (1, m)))
            .collect::<Result<Vec<_>, _>>()?
    };

    if per_pattern_counts {
        return run_rg_counts(
            &roots,
            &patterns,
            fixed_strings,
            ignore_case,
            smart_case,
            word_regexp,
            hidden,
            no_ignore,
            max_depth,
            &globs,
            &types,
            has_stdin,
            stdin,
        );
    }

    let mut builder = RegexMatcherBuilder::new();
    builder.fixed_strings(fixed_strings);
    builder.crlf(true);
    // Enable `(?m)` so `^` and `$` match every line boundary rather than whole-buffer ends.
    builder.multi_line(true);
    if ignore_case {
        builder.case_insensitive(true);
    } else if smart_case {
        builder.case_smart(true);
    }
    if word_regexp {
        builder.word(true);
    }
    let matcher = builder
        .build_many(&patterns)
        .map_err(|e| (2, format!("{cmd_name}: invalid pattern: {e}")))?;

    // Piped stdin search when no path arguments are given and stdin is connected
    if path_args.is_empty() && has_stdin {
        let mut buf = Vec::new();
        stdin
            .clone()
            .pipe_to(&mut buf)
            .map_err(|e| (2, format!("{cmd_name}: stdin read error: {e}")))?;
        let line_nums = show_line_numbers.unwrap_or(false);
        let (match_count, mut out) = search_slice_matches(
            &matcher,
            &buf,
            invert_match,
            only_matching,
            quiet,
            count_only,
            files_with_matches,
            line_nums,
            before_ctx,
            after_ctx,
            max_count,
            None,
        )
        .map_err(|e| (2, format!("{cmd_name}: {e}")))?;
        if quiet {
            return Ok((if match_count > 0 { 0 } else { 1 }, String::new(), String::new()));
        }
        if count_only {
            out = format!("{match_count}\n");
        } else if files_with_matches && match_count > 0 {
            out = "(standard input)\n".to_string();
        }
        return Ok((if match_count > 0 { 0 } else { 1 }, out, String::new()));
    }

    if !is_rg && path_args.is_empty() {
        return Err((2, "grep: no input paths or stdin provided".to_string()));
    }

    let single_file = roots.len() == 1 && roots[0].is_file();
    let show_prefix = force_heading.unwrap_or(!single_file);
    let line_nums = show_line_numbers.unwrap_or(is_rg);

    // Hot cache fast path when searching a single watched directory
    if roots.len() == 1 && roots[0].is_dir() {
        if let Some(tree) = workspace_cache::global().get_tree(&roots[0], hidden, no_ignore, max_depth) {
            return search_cached_tree(
                &tree.entries,
                cwd,
                &matcher,
                &types,
                &globs,
                invert_match,
                only_matching,
                quiet,
                count_only,
                files_with_matches,
                show_prefix,
                line_nums,
                before_ctx,
                after_ctx,
                max_count,
            );
        }
    }

    let permit = WalkPermit::acquire();
    let apply_default_noise = !no_ignore && !root_has_gitignore(&roots);
    let cache = workspace_cache::global();
    let walk_ticket: Option<(Arc<DirWatcher>, u64)> =
        if roots.len() == 1 && roots[0].is_dir() && !quiet && cache.is_enabled() {
            cache.begin_watched_walk(&roots[0])
        } else {
            None
        };
    let record_tree = walk_ticket.is_some();
    let wb = build_walk(&roots, is_rg, hidden, no_ignore, max_depth, apply_default_noise, permit.threads());

    let results: Arc<Mutex<Vec<(String, String)>>> = Arc::new(Mutex::new(Vec::new()));
    let collected_tree: Arc<Mutex<Vec<CachedFileEntry>>> = Arc::new(Mutex::new(Vec::new()));
    let collected_bytes: SharedCachedByteRecords = Arc::new(Mutex::new(Vec::new()));
    let errors: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let found_any = Arc::new(AtomicBool::new(false));
    let globs = Arc::new(globs);
    let types = Arc::new(types);
    let cwd_owned = cwd.to_path_buf();
    let base_root = roots.first().cloned().unwrap_or_else(|| cwd.to_path_buf());

    struct FlushSearch {
        local: Vec<(String, String)>,
        local_tree: Vec<CachedFileEntry>,
        local_bytes: Vec<CachedByteRecord>,
        local_bytes_total: usize,
        local_errs: Vec<String>,
        shared: Arc<Mutex<Vec<(String, String)>>>,
        shared_tree: Arc<Mutex<Vec<CachedFileEntry>>>,
        shared_bytes: SharedCachedByteRecords,
        shared_errs: Arc<Mutex<Vec<String>>>,
    }
    impl Drop for FlushSearch {
        fn drop(&mut self) {
            if !self.local.is_empty() {
                if let Ok(mut g) = self.shared.lock() {
                    g.append(&mut self.local);
                }
            }
            if !self.local_tree.is_empty() {
                if let Ok(mut g) = self.shared_tree.lock() {
                    g.append(&mut self.local_tree);
                }
            }
            if !self.local_bytes.is_empty() {
                if let Ok(mut g) = self.shared_bytes.lock() {
                    g.append(&mut self.local_bytes);
                }
            }
            if !self.local_errs.is_empty() {
                if let Ok(mut g) = self.shared_errs.lock() {
                    g.append(&mut self.local_errs);
                }
            }
        }
    }

    wb.build_parallel().run(|| {
        let matcher = matcher.clone();
        let results = results.clone();
        let collected_tree = collected_tree.clone();
        let collected_bytes = collected_bytes.clone();
        let errors = errors.clone();
        let found_any = found_any.clone();
        let globs = globs.clone();
        let types = types.clone();
        let cwd_owned = cwd_owned.clone();
        let base_root = base_root.clone();
        let mut flush = FlushSearch {
            local: Vec::new(),
            local_tree: Vec::new(),
            local_bytes: Vec::new(),
            local_bytes_total: 0,
            local_errs: Vec::new(),
            shared: results,
            shared_tree: collected_tree,
            shared_bytes: collected_bytes,
            shared_errs: errors,
        };
        let mut searcher = SearcherBuilder::new()
            .binary_detection(BinaryDetection::quit(b'\x00'))
            .line_terminator(grep_matcher::LineTerminator::crlf())
            .line_number(true)
            .invert_match(invert_match)
            .before_context(before_ctx)
            .after_context(after_ctx)
            .max_matches(max_count)
            .build();

        Box::new(move |entry| {
            if quiet && found_any.load(Ordering::Relaxed) {
                return WalkState::Quit;
            }
            let entry = match entry {
                Ok(e) => e,
                Err(err) => {
                    flush.local_errs.push(format!("{cmd_name}: {err}\n"));
                    return WalkState::Continue;
                }
            };
            let path = entry.path();
            let ft = entry.file_type();
            let is_f = ft.map(|t| t.is_file()).unwrap_or(false);
            let is_d = ft.map(|t| t.is_dir()).unwrap_or(false);
            let is_l = ft.map(|t| t.is_symlink()).unwrap_or(false);
            if record_tree && (is_f || (is_d && entry.depth() > 0)) {
                flush.local_tree.push(CachedFileEntry {
                    abs_path: path.to_path_buf(),
                    rel_path: format_path_display(&base_root, path),
                    file_name: path.file_name().and_then(|n| n.to_str()).unwrap_or("").to_string(),
                    ext_lower: if is_f {
                        path.extension()
                            .and_then(|e| e.to_str())
                            .map(|e| e.to_ascii_lowercase())
                            .unwrap_or_default()
                    } else {
                        String::new()
                    },
                    is_dir: is_d,
                    is_file: is_f,
                    is_symlink: is_l,
                });
            }
            if !is_f {
                return WalkState::Continue;
            }

            let display = format_path_display(&cwd_owned, path);
            if !matches_type_and_glob(path, &display, &types, &globs) {
                return WalkState::Continue;
            }

            let mut file_out = String::new();
            let prefix_opt = if show_prefix { Some(display.as_str()) } else { None };
            let mut sink = SearchSink {
                matcher: &matcher,
                prefix_name: prefix_opt,
                invert_match,
                only_matching,
                quiet,
                count_only,
                files_with_matches,
                line_nums,
                out: &mut file_out,
                count: 0,
                found_any: Some(&found_any),
            };

            let small_meta = if record_tree && !quiet {
                fs::File::open(path)
                    .ok()
                    .and_then(|mut f| {
                        let m = f.metadata().ok()?;
                        let (sz, mt) = workspace_cache::metadata_sig(&m);
                        if sz <= workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES as u64 {
                            let mut bytes = Vec::with_capacity(sz as usize);
                            f.read_to_end(&mut bytes).ok()?;
                            Some((sz, mt, Arc::new(bytes)))
                        } else {
                            None
                        }
                    })
            } else {
                None
            };

            let search_res = if let Some((sz, mt, arc_bytes)) = small_meta {
                let res = searcher.search_slice(&matcher, &arc_bytes, &mut sink);
                if flush.local_bytes_total < 8 * 1024 * 1024
                    && memchr::memchr(0, &arc_bytes[..arc_bytes.len().min(8192)]).is_none()
                {
                    flush.local_bytes_total += arc_bytes.len();
                    flush.local_bytes.push((path.to_path_buf(), sz, mt, arc_bytes));
                }
                res
            } else {
                searcher.search_path(&matcher, path, &mut sink)
            };
            let count = sink.count;

            if let Err(err) = search_res {
                flush.local_errs.push(format!("{cmd_name}: {display}: {err}\n"));
                return WalkState::Continue;
            }

            if count > 0 {
                if files_with_matches {
                    file_out = format!("{display}\n");
                } else if count_only {
                    file_out = if show_prefix {
                        format!("{display}:{count}\n")
                    } else {
                        format!("{count}\n")
                    };
                }
                if !file_out.is_empty() {
                    flush.local.push((display, file_out));
                }
            }

            if quiet && found_any.load(Ordering::Relaxed) {
                WalkState::Quit
            } else {
                WalkState::Continue
            }
        })
    });

    if let Some(ticket) = walk_ticket {
        let tree_vec = std::mem::take(&mut *collected_tree.lock().unwrap_or_else(|e| e.into_inner()));
        cache.put_tree(
            &roots[0],
            hidden,
            no_ignore,
            max_depth,
            tree_vec,
            0,
            Some(ticket),
        );
        let batch_bytes = std::mem::take(&mut *collected_bytes.lock().unwrap_or_else(|e| e.into_inner()));
        cache.put_file_bytes_batch(batch_bytes);
    }

    if quiet {
        return Ok((
            if found_any.load(Ordering::Relaxed) { 0 } else { 1 },
            String::new(),
            String::new(),
        ));
    }

    let mut collected = results.lock().map_err(|_| (2, "lock poisoned".to_string()))?;
    collected.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out = String::new();
    for (_, chunk) in collected.iter() {
        out.push_str(chunk);
    }

    let err_out = errors.lock().map(|g| g.join("")).unwrap_or_default();
    let code = if found_any.load(Ordering::Relaxed) { 0 } else { 1 };
    Ok((code, out, err_out))
}

fn build_walk(
    roots: &[PathBuf],
    standard_filters: bool,
    hidden: bool,
    no_ignore: bool,
    max_depth: Option<usize>,
    apply_default_noise: bool,
    threads: usize,
) -> WalkBuilder {
    let mut wb = WalkBuilder::new(&roots[0]);
    for r in roots.iter().skip(1) {
        wb.add(r);
    }
    wb.standard_filters(standard_filters)
        .require_git(false)
        .hidden(!hidden)
        .git_ignore(!no_ignore)
        .git_global(!no_ignore)
        .git_exclude(!no_ignore)
        .ignore(!no_ignore)
        .max_depth(max_depth)
        .threads(threads);
    if apply_default_noise {
        let root_set: Vec<PathBuf> = roots.to_vec();
        wb.filter_entry(move |e| {
            if e.depth() > 0 && e.file_type().map(|t| t.is_dir()).unwrap_or(false) {
                let name = e.file_name().to_string_lossy();
                if is_default_noise_dir(&name) && !root_set.iter().any(|r| r == e.path()) {
                    return false;
                }
            }
            true
        });
    }
    wb
}

#[allow(clippy::too_many_arguments)]
fn search_cached_tree(
    entries: &[CachedFileEntry],
    cwd: &Path,
    matcher: &grep_regex::RegexMatcher,
    types: &[String],
    globs: &[(bool, Pattern)],
    invert_match: bool,
    only_matching: bool,
    quiet: bool,
    count_only: bool,
    files_with_matches: bool,
    show_prefix: bool,
    line_nums: bool,
    before_ctx: usize,
    after_ctx: usize,
    max_count: Option<u64>,
) -> Result<(i32, String, String), (i32, String)> {
    let cache = workspace_cache::global();
    if entries.is_empty() {
        return Ok((1, String::new(), String::new()));
    }
    let _permit = WalkPermit::acquire();
    let workers = _permit.threads().min(entries.len()).max(1);
    let chunk_sz = entries.len().div_ceil(workers);
    let found_any = AtomicBool::new(false);
    let shard_results = std::sync::Mutex::new(Vec::<(String, String)>::new());

    std::thread::scope(|s| {
        for chunk in entries.chunks(chunk_sz) {
            let found_any_ref = &found_any;
            let shard_results_ref = &shard_results;
            s.spawn(move || {
                let mut local = Vec::new();
                let mut searcher = SearcherBuilder::new()
                    .binary_detection(BinaryDetection::quit(b'\x00'))
                    .line_terminator(grep_matcher::LineTerminator::crlf())
                    .line_number(true)
                    .invert_match(invert_match)
                    .before_context(before_ctx)
                    .after_context(after_ctx)
                    .max_matches(max_count)
                    .build();
                for e in chunk {
                    if quiet && found_any_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    if !e.is_file {
                        continue;
                    }
                    let display = format_path_display(cwd, &e.abs_path);
                    if !matches_type_and_glob(&e.abs_path, &display, types, globs) {
                        continue;
                    }
                    let mut file_out = String::new();
                    let prefix_opt = if show_prefix { Some(display.as_str()) } else { None };
                    let count = if let Some(bytes) = cache.get_cached_bytes(&e.abs_path) {
                        let Ok((c, out)) = search_slice_matches(
                            matcher,
                            &bytes,
                            invert_match,
                            only_matching,
                            quiet,
                            count_only,
                            files_with_matches,
                            line_nums,
                            before_ctx,
                            after_ctx,
                            max_count,
                            prefix_opt,
                        ) else {
                            continue;
                        };
                        file_out = out;
                        c
                    } else if let Ok(meta) = fs::metadata(&e.abs_path) {
                        if meta.len() <= workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES as u64 {
                            let Ok(bytes) = cache.read_file_for_watched_walk(&e.abs_path) else {
                                continue;
                            };
                            let Ok((c, out)) = search_slice_matches(
                                matcher,
                                &bytes,
                                invert_match,
                                only_matching,
                                quiet,
                                count_only,
                                files_with_matches,
                                line_nums,
                                before_ctx,
                                after_ctx,
                                max_count,
                                prefix_opt,
                            ) else {
                                continue;
                            };
                            file_out = out;
                            c
                        } else {
                            let mut sink = SearchSink {
                                matcher,
                                prefix_name: prefix_opt,
                                invert_match,
                                only_matching,
                                quiet,
                                count_only,
                                files_with_matches,
                                line_nums,
                                out: &mut file_out,
                                count: 0,
                                found_any: Some(found_any_ref),
                            };
                            if searcher.search_path(matcher, &e.abs_path, &mut sink).is_err() {
                                continue;
                            }
                            sink.count
                        }
                    } else {
                        continue;
                    };

                    if count > 0 {
                        found_any_ref.store(true, Ordering::Relaxed);
                        if quiet {
                            break;
                        }
                        if files_with_matches {
                            file_out = format!("{display}\n");
                        } else if count_only {
                            file_out = if show_prefix {
                                format!("{display}:{count}\n")
                            } else {
                                format!("{count}\n")
                            };
                        }
                        if !file_out.is_empty() {
                            local.push((display, file_out));
                        }
                    }
                }
                if !local.is_empty() {
                    if let Ok(mut g) = shard_results_ref.lock() {
                        g.extend(local);
                    }
                }
            });
        }
    });

    if quiet {
        return Ok((
            if found_any.load(Ordering::Relaxed) { 0 } else { 1 },
            String::new(),
            String::new(),
        ));
    }
    let mut matched_pairs = shard_results.into_inner().unwrap_or_default();
    matched_pairs.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out = String::new();
    for (_, chunk) in matched_pairs {
        out.push_str(&chunk);
    }
    Ok((if found_any.load(Ordering::Relaxed) { 0 } else { 1 }, out, String::new()))
}

#[allow(clippy::too_many_arguments)]
fn run_rg_counts(
    roots: &[PathBuf],
    patterns: &[String],
    fixed_strings: bool,
    ignore_case: bool,
    smart_case: bool,
    word_regexp: bool,
    hidden: bool,
    no_ignore: bool,
    max_depth: Option<usize>,
    globs: &[(bool, Pattern)],
    types: &[String],
    has_stdin: bool,
    stdin: &mut ShellPipeReader,
) -> Result<(i32, String, String), (i32, String)> {
    let mut counts = vec![0usize; patterns.len()];
    let all_lower = !patterns.iter().any(|p| p.chars().any(|c| c.is_uppercase()));
    let all_has_upper = patterns.iter().all(|p| p.chars().any(|c| c.is_uppercase()));
    let ac_ci = if ignore_case {
        Some(true)
    } else if smart_case {
        if all_lower {
            Some(true)
        } else if all_has_upper {
            Some(false)
        } else {
            None
        }
    } else {
        Some(false)
    };
    let use_ac = fixed_strings && !word_regexp && ac_ci.is_some();
    let ac = if use_ac {
        let ci = ac_ci.unwrap();
        let norm_pats: Vec<String> = if ci {
            patterns.iter().map(|p| p.to_ascii_lowercase()).collect()
        } else {
            patterns.to_vec()
        };
        Some((AhoCorasick::new(&norm_pats).map_err(|e| (2, format!("rg: {e}")))?, ci))
    } else {
        None
    };
    let matchers: Vec<grep_regex::RegexMatcher> = if ac.is_none() {
        patterns
            .iter()
            .map(|p| {
                let mut b = RegexMatcherBuilder::new();
                b.fixed_strings(fixed_strings);
                if ignore_case {
                    b.case_insensitive(true);
                } else if smart_case {
                    b.case_smart(true);
                }
                if word_regexp {
                    b.word(true);
                }
                b.build(p).map_err(|e| (2, format!("rg: invalid pattern '{p}': {e}")))
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        Vec::new()
    };

    let count_line = |raw_line: &[u8], acc: &mut [usize], seen: &mut [bool]| {
        let line = trim_crlf_bytes(raw_line);
        if let Some((ref automaton, ci)) = ac {
            seen.fill(false);
            let hay_cow;
            let hay: &[u8] = if ci {
                hay_cow = line.to_ascii_lowercase();
                &hay_cow
            } else {
                line
            };
            for m in automaton.find_overlapping_iter(hay) {
                let pid = m.pattern().as_usize();
                if !seen[pid] {
                    seen[pid] = true;
                    acc[pid] += 1;
                }
            }
        } else {
            for (idx, rm) in matchers.iter().enumerate() {
                if rm.is_match(line).unwrap_or(false) {
                    acc[idx] += 1;
                }
            }
        }
    };

    if roots.is_empty() && has_stdin {
        let mut buf = Vec::new();
        stdin.clone().pipe_to(&mut buf).map_err(|e| (2, format!("rg: {e}")))?;
        let mut seen = vec![false; patterns.len()];
        for line in buf.split(|&b| b == b'\n') {
            if !line.is_empty() {
                count_line(line, &mut counts, &mut seen);
            }
        }
    } else if roots.len() == 1
        && roots[0].is_dir()
        && workspace_cache::global()
            .get_tree(&roots[0], hidden, no_ignore, max_depth)
            .is_some()
    {
        let cache = workspace_cache::global();
        let tree = cache.get_tree(&roots[0], hidden, no_ignore, max_depth).unwrap();
        let entries = &tree.entries;
        if !entries.is_empty() {
            let permit = WalkPermit::acquire();
            let workers = permit.threads().min(entries.len()).max(1);
            let chunk_sz = entries.len().div_ceil(workers);
            let total_acc = Mutex::new(vec![0usize; patterns.len()]);
            let n_pats = patterns.len();
            std::thread::scope(|s| {
                for chunk in entries.chunks(chunk_sz) {
                    let count_line_ref = &count_line;
                    let total_acc_ref = &total_acc;
                    s.spawn(move || {
                        let mut local = vec![0usize; n_pats];
                        let mut seen = vec![false; n_pats];
                        for e in chunk {
                            if !e.is_file || !matches_type_and_glob(&e.abs_path, &e.rel_path, types, globs) {
                                continue;
                            }
                            if let Some(bytes) = cache.get_cached_bytes(&e.abs_path) {
                                if memchr::memchr(0, &bytes[..bytes.len().min(8192)]).is_some() {
                                    continue;
                                }
                                for line in bytes.split(|&b| b == b'\n') {
                                    if !line.is_empty() {
                                        count_line_ref(line, &mut local, &mut seen);
                                    }
                                }
                            } else if let Ok(meta) = fs::metadata(&e.abs_path) {
                                if meta.len() <= workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES as u64 {
                                    let Ok(bytes) = cache.read_file_for_watched_walk(&e.abs_path) else {
                                        continue;
                                    };
                                    if memchr::memchr(0, &bytes[..bytes.len().min(8192)]).is_some() {
                                        continue;
                                    }
                                    for line in bytes.split(|&b| b == b'\n') {
                                        if !line.is_empty() {
                                            count_line_ref(line, &mut local, &mut seen);
                                        }
                                    }
                                } else if let Ok(f) = File::open(&e.abs_path) {
                                    let mut rdr = BufReader::with_capacity(64 * 1024, f);
                                    let mut line_buf = Vec::new();
                                    let mut checked_bin = false;
                                    while rdr.read_until(b'\n', &mut line_buf).unwrap_or(0) > 0 {
                                        if !checked_bin {
                                            checked_bin = true;
                                            if memchr::memchr(0, &line_buf[..line_buf.len().min(8192)]).is_some() {
                                                break;
                                            }
                                        }
                                        if !line_buf.is_empty() {
                                            count_line_ref(&line_buf, &mut local, &mut seen);
                                        }
                                        line_buf.clear();
                                    }
                                }
                            }
                        }
                        if let Ok(mut g) = total_acc_ref.lock() {
                            for (d, src) in g.iter_mut().zip(local.iter()) {
                                *d += *src;
                            }
                        }
                    });
                }
            });
            counts = total_acc.into_inner().unwrap_or(counts);
        }
    } else if !roots.is_empty() {
        let permit = WalkPermit::acquire();
        let cache = workspace_cache::global();
        let walk_ticket = if roots.len() == 1 && roots[0].is_dir() && cache.is_enabled() {
            cache.begin_watched_walk(&roots[0])
        } else {
            None
        };
        let record_tree = walk_ticket.is_some();
        let wb = build_walk(roots, true, hidden, no_ignore, max_depth, !no_ignore && !root_has_gitignore(roots), permit.threads());
        let counts_shared = Arc::new(Mutex::new(vec![0usize; patterns.len()]));
        let tree_entries = Arc::new(Mutex::new(Vec::<CachedFileEntry>::new()));
        let bytes_shared = Arc::new(Mutex::new(Vec::<(PathBuf, u64, u128, Arc<Vec<u8>>)>::new()));
        let types = Arc::new(types.to_vec());
        let globs = Arc::new(globs.to_vec());
        let ac = Arc::new(ac);
        let matchers = Arc::new(matchers);
        let base_root = roots[0].clone();

        struct FlushCounts {
            local: Vec<usize>,
            local_tree: Vec<CachedFileEntry>,
            local_bytes: Vec<CachedByteRecord>,
            local_bytes_total: usize,
            shared: Arc<Mutex<Vec<usize>>>,
            shared_tree: Arc<Mutex<Vec<CachedFileEntry>>>,
            shared_bytes: SharedCachedByteRecords,
        }
        impl Drop for FlushCounts {
            fn drop(&mut self) {
                if let Ok(mut g) = self.shared.lock() {
                    for (dst, src) in g.iter_mut().zip(self.local.iter()) {
                        *dst += *src;
                    }
                }
                if !self.local_tree.is_empty() {
                    if let Ok(mut g) = self.shared_tree.lock() {
                        g.append(&mut self.local_tree);
                    }
                }
                if !self.local_bytes.is_empty() {
                    if let Ok(mut g) = self.shared_bytes.lock() {
                        g.append(&mut self.local_bytes);
                    }
                }
            }
        }

        let n_pats = patterns.len();
        wb.build_parallel().run(|| {
            let counts_shared = counts_shared.clone();
            let tree_entries = tree_entries.clone();
            let bytes_shared = bytes_shared.clone();
            let types = types.clone();
            let globs = globs.clone();
            let ac = ac.clone();
            let matchers = matchers.clone();
            let base_root = base_root.clone();
            let mut flush = FlushCounts {
                local: vec![0usize; n_pats],
                local_tree: Vec::new(),
                local_bytes: Vec::new(),
                local_bytes_total: 0,
                shared: counts_shared,
                shared_tree: tree_entries,
                shared_bytes: bytes_shared,
            };
            let mut seen = vec![false; n_pats];
            Box::new(move |entry| {
                let Ok(e) = entry else { return WalkState::Continue };
                let ft = e.file_type();
                let is_f = ft.map(|t| t.is_file()).unwrap_or(false);
                let is_d = ft.map(|t| t.is_dir()).unwrap_or(false);
                let is_l = ft.map(|t| t.is_symlink()).unwrap_or(false);
                let p = e.path();
                let rel = format_path_display(&base_root, p);
                if record_tree && (is_f || (is_d && e.depth() > 0)) {
                    flush.local_tree.push(CachedFileEntry {
                        abs_path: p.to_path_buf(),
                        rel_path: rel.clone(),
                        file_name: e.file_name().to_string_lossy().into_owned(),
                        ext_lower: if is_f {
                            p.extension().and_then(|x| x.to_str()).map(|x| x.to_ascii_lowercase()).unwrap_or_default()
                        } else {
                            String::new()
                        },
                        is_dir: is_d,
                        is_file: is_f,
                        is_symlink: is_l,
                    });
                }
                if !is_f || !matches_type_and_glob(p, &rel, &types, &globs) {
                    return WalkState::Continue;
                }
                let Ok(mut f) = File::open(p) else { return WalkState::Continue };
                let Ok(meta) = f.metadata() else { return WalkState::Continue };
                let (sz, mt) = workspace_cache::metadata_sig(&meta);
                let count_slice_fn = |line_raw: &[u8], acc: &mut [usize], seen_buf: &mut [bool]| {
                    let line = trim_crlf_bytes(line_raw);
                    if line.is_empty() {
                        return;
                    }
                    if let Some((ref automaton, ci)) = *ac {
                        seen_buf.fill(false);
                        let hay_cow;
                        let hay: &[u8] = if ci {
                            hay_cow = line.to_ascii_lowercase();
                            &hay_cow
                        } else {
                            line
                        };
                        for m in automaton.find_overlapping_iter(hay) {
                            let pid = m.pattern().as_usize();
                            if !seen_buf[pid] {
                                seen_buf[pid] = true;
                                acc[pid] += 1;
                            }
                        }
                    } else {
                        for (idx, rm) in matchers.iter().enumerate() {
                            if rm.is_match(line).unwrap_or(false) {
                                acc[idx] += 1;
                            }
                        }
                    }
                };
                if sz <= workspace_cache::MAX_SINGLE_CACHED_FILE_BYTES as u64 {
                    let mut bytes = Vec::with_capacity(sz as usize);
                    if f.read_to_end(&mut bytes).is_err() {
                        return WalkState::Continue;
                    }
                    if memchr::memchr(0, &bytes[..bytes.len().min(8192)]).is_some() {
                        return WalkState::Continue;
                    }
                    for line in bytes.split(|&b| b == b'\n') {
                        count_slice_fn(line, &mut flush.local, &mut seen);
                    }
                    if record_tree && flush.local_bytes_total < 8 * 1024 * 1024 {
                        flush.local_bytes_total += bytes.len();
                        flush.local_bytes.push((p.to_path_buf(), sz, mt, Arc::new(bytes)));
                    }
                } else {
                    let mut rdr = BufReader::with_capacity(64 * 1024, f);
                    let mut line_buf = Vec::new();
                    let mut checked_bin = false;
                    while rdr.read_until(b'\n', &mut line_buf).unwrap_or(0) > 0 {
                        if !checked_bin {
                            checked_bin = true;
                            if memchr::memchr(0, &line_buf[..line_buf.len().min(8192)]).is_some() {
                                break;
                            }
                        }
                        count_slice_fn(&line_buf, &mut flush.local, &mut seen);
                        line_buf.clear();
                    }
                }
                WalkState::Continue
            })
        });

        if let Some(ticket) = walk_ticket {
            let t = std::mem::take(&mut *tree_entries.lock().unwrap_or_else(|e| e.into_inner()));
            cache.put_tree(&roots[0], hidden, no_ignore, max_depth, t, 0, Some(ticket));
            let b = std::mem::take(&mut *bytes_shared.lock().unwrap_or_else(|e| e.into_inner()));
            cache.put_file_bytes_batch(b);
        }
        counts = std::mem::take(&mut *counts_shared.lock().unwrap_or_else(|e| e.into_inner()));
    }

    let mut out = String::new();
    let any = counts.iter().any(|&c| c > 0);
    for (pat, c) in patterns.iter().zip(counts.iter()) {
        out.push_str(&format!("{pat}\t{c}\n"));
    }
    Ok((if any { 0 } else { 1 }, out, String::new()))
}

#[allow(clippy::too_many_arguments)]
fn run_rg_files(
    roots: &[PathBuf],
    cwd: &Path,
    hidden: bool,
    no_ignore: bool,
    max_depth: Option<usize>,
    globs: &[(bool, Pattern)],
    types: &[String],
    stats: &ExecStats,
) -> Result<(i32, String, String), (i32, String)> {
    if roots.len() == 1 && roots[0].is_dir() {
        if let Some(tree) = workspace_cache::global().get_tree(&roots[0], hidden, no_ignore, max_depth) {
            let mut list: Vec<String> = tree
                .entries
                .iter()
                .filter(|e| e.is_file && matches_type_and_glob(&e.abs_path, &format_path_display(cwd, &e.abs_path), types, globs))
                .map(|e| format_path_display(cwd, &e.abs_path))
                .collect();
            list.sort();
            emit_skipped_hint(stats, tree.skipped_ignored, "--hidden --no-ignore");
            let code = if list.is_empty() { 1 } else { 0 };
            let mut out = list.join("\n");
            if !out.is_empty() {
                out.push('\n');
            }
            return Ok((code, out, String::new()));
        }
    }

    let permit = WalkPermit::acquire();
    let cache = workspace_cache::global();
    let walk_ticket = if roots.len() == 1 && roots[0].is_dir() && cache.is_enabled() {
        cache.begin_watched_walk(&roots[0])
    } else {
        None
    };
    let record_tree = walk_ticket.is_some();
    let wb = build_walk(
        roots,
        true,
        hidden,
        no_ignore,
        max_depth,
        !no_ignore && !root_has_gitignore(roots),
        permit.threads(),
    );

    let files = Arc::new(Mutex::new(Vec::<String>::new()));
    let tree_entries = Arc::new(Mutex::new(Vec::<CachedFileEntry>::new()));
    let globs = Arc::new(globs.to_vec());
    let types = Arc::new(types.to_vec());
    let cwd_owned = cwd.to_path_buf();
    let base_root = roots[0].clone();

    struct FlushFiles {
        local: Vec<String>,
        local_tree: Vec<CachedFileEntry>,
        shared: Arc<Mutex<Vec<String>>>,
        shared_tree: Arc<Mutex<Vec<CachedFileEntry>>>,
    }
    impl Drop for FlushFiles {
        fn drop(&mut self) {
            if !self.local.is_empty() {
                if let Ok(mut g) = self.shared.lock() {
                    g.append(&mut self.local);
                }
            }
            if !self.local_tree.is_empty() {
                if let Ok(mut g) = self.shared_tree.lock() {
                    g.append(&mut self.local_tree);
                }
            }
        }
    }

    wb.build_parallel().run(|| {
        let files = files.clone();
        let tree_entries = tree_entries.clone();
        let globs = globs.clone();
        let types = types.clone();
        let cwd_owned = cwd_owned.clone();
        let base_root = base_root.clone();
        let mut flush = FlushFiles {
            local: Vec::new(),
            local_tree: Vec::new(),
            shared: files,
            shared_tree: tree_entries,
        };
        Box::new(move |entry| {
            if let Ok(e) = entry {
                let ft = e.file_type();
                let is_f = ft.map(|t| t.is_file()).unwrap_or(false);
                let is_d = ft.map(|t| t.is_dir()).unwrap_or(false);
                let is_l = ft.map(|t| t.is_symlink()).unwrap_or(false);
                if record_tree && (is_f || (is_d && e.depth() > 0)) {
                    flush.local_tree.push(CachedFileEntry {
                        abs_path: e.path().to_path_buf(),
                        rel_path: format_path_display(&base_root, e.path()),
                        file_name: e.file_name().to_string_lossy().into_owned(),
                        ext_lower: if is_f {
                            e.path().extension().and_then(|x| x.to_str()).map(|x| x.to_ascii_lowercase()).unwrap_or_default()
                        } else {
                            String::new()
                        },
                        is_dir: is_d,
                        is_file: is_f,
                        is_symlink: is_l,
                    });
                }
                if is_f {
                    let display = format_path_display(&cwd_owned, e.path());
                    if matches_type_and_glob(e.path(), &display, &types, &globs) {
                        flush.local.push(display);
                    }
                }
            }
            WalkState::Continue
        })
    });

    if let Some(ticket) = walk_ticket {
        let t = std::mem::take(&mut *tree_entries.lock().unwrap_or_else(|e| e.into_inner()));
        cache.put_tree(&roots[0], hidden, no_ignore, max_depth, t, 0, Some(ticket));
    }

    let mut list = files.lock().map_err(|_| (2, "lock poisoned".to_string()))?;
    list.sort();
    let code = if list.is_empty() { 1 } else { 0 };
    let mut out = list.join("\n");
    if !out.is_empty() {
        out.push('\n');
    }
    Ok((code, out, String::new()))
}

fn push_glob(globs: &mut Vec<(bool, Pattern)>, raw: &str) -> Result<(), (i32, String)> {
    let (exclude, pat_str) = if let Some(stripped) = raw.strip_prefix('!') {
        (true, stripped)
    } else {
        (false, raw)
    };
    let pat = Pattern::new(pat_str).map_err(|e| (2, format!("invalid glob '{raw}': {e}")))?;
    globs.push((exclude, pat));
    Ok(())
}

fn matches_type_and_glob(path: &Path, display: &str, types: &[String], globs: &[(bool, Pattern)]) -> bool {
    if !types.is_empty() {
        let ext = path
            .extension()
            .and_then(|e| e.to_str())
            .map(|e| e.to_ascii_lowercase())
            .unwrap_or_default();
        let matched_type = types.iter().any(|t| {
            let exts = type_extensions(t);
            if exts.is_empty() {
                ext == *t
            } else {
                exts.contains(&ext.as_str())
            }
        });
        if !matched_type {
            return false;
        }
    }

    if globs.is_empty() {
        return true;
    }

    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or(display);

    let has_include = globs.iter().any(|(exc, _)| !*exc);
    let mut included = !has_include;
    for (exc, pat) in globs {
        let hit = pat.matches(display) || pat.matches(file_name);
        if *exc {
            if hit {
                return false;
            }
        } else if hit {
            included = true;
        }
    }
    included
}

fn take_short_val(
    chars: &[char],
    j: usize,
    args: &[String],
    i: &mut usize,
    cmd_name: &str,
    flag: &str,
) -> Result<String, (i32, String)> {
    if j + 1 < chars.len() {
        Ok(chars[j + 1..].iter().collect())
    } else {
        *i += 1;
        args.get(*i)
            .cloned()
            .ok_or_else(|| (2, format!("{cmd_name}: {flag} requires a value")))
    }
}

// ============================================================================
// Built-in: `fd` and `find`
// ============================================================================

struct FdCommand {
    ctx: ExecCtx,
}

impl ShellCommand for FdCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                match run_fd_sync(&args, &cwd, &ctx) {
                    Ok((code, out)) => {
                        if !out.is_empty() {
                            let _ = stdout.write_all(out.as_bytes());
                        }
                        code
                    }
                    Err(e) => {
                        let _ = stderr.write_line(&format!("fd: {e}"));
                        if e.starts_with("[blocked by --root") { 1 } else { 2 }
                    }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn run_fd_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> Result<(i32, String), String> {
    let stats = &ctx.stats;
    let mut hidden = false;
    let mut no_ignore = false;
    let mut ignore_case = false;
    let mut case_sensitive = false;
    let mut fixed_strings = false;
    let mut glob_mode = false;
    let mut full_path = false;
    let mut absolute_path = false;
    let mut null_sep = false;
    let mut max_depth: Option<usize> = None;
    let mut exts: Vec<String> = Vec::new();
    let mut types: Vec<char> = Vec::new();
    let mut excludes: Vec<Pattern> = Vec::new();
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    let mut after_dashdash = false;
    while i < args.len() {
        let arg = &args[i];
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            i += 1;
            continue;
        }
        if !after_dashdash && arg.starts_with("--") {
            match arg.as_str() {
                "--hidden" => hidden = true,
                "--no-ignore" => no_ignore = true,
                "--ignore-case" => ignore_case = true,
                "--case-sensitive" => case_sensitive = true,
                "--fixed-strings" => fixed_strings = true,
                "--glob" => glob_mode = true,
                "--full-path" => full_path = true,
                "--absolute-path" => absolute_path = true,
                "--print0" => null_sep = true,
                "--color" => {}
                s if s.starts_with("--color=") => {}
                "--extension" => {
                    i += 1;
                    let v = args.get(i).ok_or("--extension requires a value")?;
                    exts.push(v.trim_start_matches('.').to_ascii_lowercase());
                }
                "--type" => {
                    i += 1;
                    let v = args.get(i).ok_or("--type requires a value")?;
                    let Some(c) = v.chars().next().filter(|c| matches!(c, 'f' | 'd' | 'l')) else {
                        return Err(format!("invalid --type '{v}' (expected f, d, or l)"));
                    };
                    if v.len() > 1 {
                        return Err(format!("invalid --type '{v}' (expected f, d, or l)"));
                    }
                    types.push(c);
                }
                "--max-depth" => {
                    i += 1;
                    let v = args.get(i).ok_or("--max-depth requires a value")?;
                    max_depth = Some(v.parse().map_err(|_| format!("invalid max-depth '{v}'"))?);
                }
                "--exclude" => {
                    i += 1;
                    let v = args.get(i).ok_or("--exclude requires a value")?;
                    excludes.push(Pattern::new(v).map_err(|e| format!("invalid exclude '{v}': {e}"))?);
                }
                _ => return Err(format!("unsupported flag '{arg}'")),
            }
            i += 1;
            continue;
        }
        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            let chars: Vec<char> = arg[1..].chars().collect();
            let mut j = 0;
            while j < chars.len() {
                match chars[j] {
                    'H' => hidden = true,
                    'I' => no_ignore = true,
                    'i' => ignore_case = true,
                    's' => case_sensitive = true,
                    'F' => fixed_strings = true,
                    'g' => glob_mode = true,
                    'p' => full_path = true,
                    'a' => absolute_path = true,
                    '0' => null_sep = true,
                    'e' => {
                        let v = take_short_val(&chars, j, args, &mut i, "fd", "-e").map_err(|(_, m)| m)?;
                        exts.push(v.trim_start_matches('.').to_ascii_lowercase());
                        break;
                    }
                    't' => {
                        let v = take_short_val(&chars, j, args, &mut i, "fd", "-t").map_err(|(_, m)| m)?;
                        let Some(c) = v.chars().next().filter(|c| matches!(c, 'f' | 'd' | 'l')) else {
                            return Err(format!("invalid -t '{v}' (expected f, d, or l)"));
                        };
                        if v.len() > 1 {
                            return Err(format!("invalid -t '{v}' (expected f, d, or l)"));
                        }
                        types.push(c);
                        break;
                    }
                    'd' => {
                        let v = take_short_val(&chars, j, args, &mut i, "fd", "-d").map_err(|(_, m)| m)?;
                        max_depth = Some(v.parse().map_err(|_| format!("invalid -d '{v}'"))?);
                        break;
                    }
                    'E' => {
                        let v = take_short_val(&chars, j, args, &mut i, "fd", "-E").map_err(|(_, m)| m)?;
                        excludes.push(Pattern::new(&v).map_err(|e| format!("invalid -E '{v}': {e}"))?);
                        break;
                    }
                    other => return Err(format!("unsupported flag '-{other}'")),
                }
                j += 1;
            }
            i += 1;
            continue;
        }
        positional.push(arg.clone());
        i += 1;
    }

    let (pattern_opt, roots): (Option<String>, Vec<PathBuf>) = if positional.is_empty() {
        (None, vec![ctx.resolve_path(cwd, ".", PathAccess::Read)?])
    } else {
        let mut iter = positional.into_iter();
        let pat = iter.next().unwrap();
        let rest: Vec<PathBuf> = iter
            .map(|p| ctx.resolve_path(cwd, &p, PathAccess::Read))
            .collect::<Result<Vec<_>, _>>()?;
        let roots = if rest.is_empty() {
            vec![ctx.resolve_path(cwd, ".", PathAccess::Read)?]
        } else {
            rest
        };
        (Some(pat), roots)
    };

    let glob_pat = if glob_mode {
        match &pattern_opt {
            Some(p) => Some(Pattern::new(p).map_err(|e| format!("invalid glob '{p}': {e}"))?),
            None => None,
        }
    } else {
        None
    };

    let regex_matcher = if !glob_mode {
        if let Some(p) = &pattern_opt {
            let mut b = RegexMatcherBuilder::new();
            b.fixed_strings(fixed_strings);
            if ignore_case {
                b.case_insensitive(true);
            } else if !case_sensitive {
                b.case_smart(true);
            }
            Some(b.build(p).map_err(|e| format!("invalid pattern '{p}': {e}"))?)
        } else {
            None
        }
    } else {
        None
    };

    let match_entry = |abs: &Path, rel: &str, file_name: &str, ext_lower: &str, is_file: bool, is_dir: bool, is_symlink: bool| -> Option<String> {
        if !types.is_empty() {
            let matches_t = types.iter().any(|t| match t {
                'f' => is_file,
                'd' => is_dir,
                'l' => is_symlink,
                _ => false,
            });
            if !matches_t {
                return None;
            }
        }
        if !exts.is_empty() && !exts.iter().any(|x| x == ext_lower) {
            return None;
        }
        if excludes.iter().any(|p| p.matches(rel) || p.matches(file_name)) {
            return None;
        }
        let target_str = if full_path { rel } else { file_name };
        if let Some(gp) = &glob_pat {
            if !gp.matches(target_str) {
                return None;
            }
        }
        if let Some(rm) = &regex_matcher {
            if !matches!(rm.is_match(target_str.as_bytes()), Ok(true)) {
                return None;
            }
        }
        Some(if absolute_path {
            abs.to_string_lossy().replace('\\', "/")
        } else {
            rel.to_string()
        })
    };

    // Hot cache fast path when scanning a single watched directory
    if roots.len() == 1 && roots[0].is_dir() {
        if let Some(tree) = workspace_cache::global().get_tree(&roots[0], hidden, no_ignore, max_depth) {
            let mut list: Vec<String> = tree
                .entries
                .iter()
                .filter_map(|e| {
                    let rel = format_path_display(cwd, &e.abs_path);
                    match_entry(&e.abs_path, &rel, &e.file_name, &e.ext_lower, e.is_file, e.is_dir, e.is_symlink)
                })
                .collect();
            list.sort();
            emit_skipped_hint(stats, tree.skipped_ignored, "-HI");
            let mut out = if null_sep { list.join("\0") } else { list.join("\n") };
            if !out.is_empty() {
                out.push(if null_sep { '\0' } else { '\n' });
            }
            return Ok((0, out));
        }
    }

    let permit = WalkPermit::acquire();
    let cache = workspace_cache::global();
    let walk_ticket = if roots.len() == 1 && roots[0].is_dir() && cache.is_enabled() {
        cache.begin_watched_walk(&roots[0])
    } else {
        None
    };
    let record_tree = walk_ticket.is_some();
    let apply_default_noise = !no_ignore && !root_has_gitignore(&roots);
    let wb = build_walk(&roots, true, hidden, no_ignore, max_depth, apply_default_noise, permit.threads());

    let out_paths = Arc::new(Mutex::new(Vec::<String>::new()));
    let tree_entries = Arc::new(Mutex::new(Vec::<CachedFileEntry>::new()));
    let exts = Arc::new(exts);
    let types = Arc::new(types);
    let excludes = Arc::new(excludes);
    let cwd_owned = cwd.to_path_buf();
    let base_root = roots[0].clone();

    struct FlushFd {
        local: Vec<String>,
        local_tree: Vec<CachedFileEntry>,
        shared: Arc<Mutex<Vec<String>>>,
        shared_tree: Arc<Mutex<Vec<CachedFileEntry>>>,
    }
    impl Drop for FlushFd {
        fn drop(&mut self) {
            if !self.local.is_empty() {
                if let Ok(mut g) = self.shared.lock() {
                    g.append(&mut self.local);
                }
            }
            if !self.local_tree.is_empty() {
                if let Ok(mut g) = self.shared_tree.lock() {
                    g.append(&mut self.local_tree);
                }
            }
        }
    }

    wb.build_parallel().run(|| {
        let out_paths = out_paths.clone();
        let tree_entries = tree_entries.clone();
        let exts = exts.clone();
        let types = types.clone();
        let excludes = excludes.clone();
        let cwd_owned = cwd_owned.clone();
        let base_root = base_root.clone();
        let glob_pat = glob_pat.clone();
        let regex_matcher = regex_matcher.clone();
        let mut flush = FlushFd {
            local: Vec::new(),
            local_tree: Vec::new(),
            shared: out_paths,
            shared_tree: tree_entries,
        };

        Box::new(move |entry| {
            let e = match entry {
                Ok(e) => e,
                Err(_) => return WalkState::Continue,
            };
            if e.depth() == 0 {
                return WalkState::Continue;
            }
            let path = e.path();
            let ft = e.file_type();
            let is_f = ft.map(|f| f.is_file()).unwrap_or(false);
            let is_d = ft.map(|f| f.is_dir()).unwrap_or(false);
            let is_l = ft.map(|f| f.is_symlink()).unwrap_or(false);
            let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let ext = path
                .extension()
                .and_then(|x| x.to_str())
                .map(|x| x.to_ascii_lowercase())
                .unwrap_or_default();

            if record_tree && (is_f || is_d) {
                flush.local_tree.push(CachedFileEntry {
                    abs_path: path.to_path_buf(),
                    rel_path: format_path_display(&base_root, path),
                    file_name: file_name.to_string(),
                    ext_lower: if is_f { ext.clone() } else { String::new() },
                    is_dir: is_d,
                    is_file: is_f,
                    is_symlink: is_l,
                });
            }

            if !types.is_empty() {
                let matches_t = types.iter().any(|t| match t {
                    'f' => is_f,
                    'd' => is_d,
                    'l' => is_l,
                    _ => false,
                });
                if !matches_t {
                    return WalkState::Continue;
                }
            }

            if !exts.is_empty() && !exts.contains(&ext) {
                return WalkState::Continue;
            }

            let rel = format_path_display(&cwd_owned, path);
            let fname_or_rel = if file_name.is_empty() { &rel } else { file_name };
            if excludes.iter().any(|p| p.matches(&rel) || p.matches(fname_or_rel)) {
                return WalkState::Continue;
            }

            let target_str = if full_path { rel.as_str() } else { fname_or_rel };
            if let Some(gp) = &glob_pat {
                if !gp.matches(target_str) {
                    return WalkState::Continue;
                }
            }
            if let Some(rm) = &regex_matcher {
                match rm.is_match(target_str.as_bytes()) {
                    Ok(true) => {}
                    _ => return WalkState::Continue,
                }
            }

            let final_str = if absolute_path {
                path.to_string_lossy().replace('\\', "/")
            } else {
                rel
            };
            flush.local.push(final_str);
            WalkState::Continue
        })
    });

    // Quick root check for skipped hidden/ignored notice when !hidden && !no_ignore
    let skipped_note = if !hidden && !no_ignore && roots.len() == 1 && roots[0].is_dir() {
        let mut hidden_root_count = 0usize;
        if let Ok(rd) = fs::read_dir(&roots[0]) {
            for ent in rd.flatten() {
                let n = ent.file_name().to_string_lossy().into_owned();
                if n.starts_with('.') || (apply_default_noise && is_default_noise_dir(&n)) {
                    hidden_root_count += 1;
                }
            }
        }
        hidden_root_count
    } else {
        0
    };

    if let Some(ticket) = walk_ticket {
        let t = std::mem::take(&mut *tree_entries.lock().unwrap_or_else(|e| e.into_inner()));
        cache.put_tree(&roots[0], hidden, no_ignore, max_depth, t, skipped_note, Some(ticket));
    }
    emit_skipped_hint(stats, skipped_note, "-HI");

    let mut list = out_paths.lock().map_err(|_| "lock poisoned".to_string())?;
    list.sort();
    let mut out = if null_sep {
        list.join("\0")
    } else {
        list.join("\n")
    };
    if !out.is_empty() {
        out.push(if null_sep { '\0' } else { '\n' });
    }
    Ok((0, out))
}

struct FindCommand {
    ctx: ExecCtx,
}

impl ShellCommand for FindCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let env = context.state.env_vars().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                match run_find_sync(&args, &cwd, &env, &ctx) {
                    Ok((code, out, err)) => {
                        if !out.is_empty() {
                            let _ = stdout.write_all(out.as_bytes());
                        }
                        if !err.is_empty() {
                            let _ = stderr.write_all(err.as_bytes());
                        }
                        code
                    }
                    Err(e) => {
                        let _ = stderr.write_line(&format!("find: {e}"));
                        if e.starts_with("[blocked by --root") { 1 } else { 2 }
                    }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn run_find_sync(
    args: &[String],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    ctx: &ExecCtx,
) -> Result<(i32, String, String), String> {
    let stats = &ctx.stats;
    let mut roots = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a.starts_with('-') || a == "!" {
            break;
        }
        roots.push(ctx.resolve_path(cwd, a, PathAccess::Read)?);
        i += 1;
    }
    if roots.is_empty() {
        roots.push(ctx.resolve_path(cwd, ".", PathAccess::Read)?);
    }

    let mut max_depth: Option<usize> = None;
    let mut min_depth: usize = 0;
    let mut type_filter: Option<(bool, char)> = None;
    let mut name_filters: Vec<(bool, bool, Pattern)> = Vec::new();
    let mut path_filters: Vec<(bool, Pattern)> = Vec::new();
    let mut exec_cmd: Option<(String, Vec<String>, bool)> = None; // (cmd, template_args, batch_plus)

    let mut next_negated = false;
    while i < args.len() {
        let a = &args[i];
        match a.as_str() {
            "!" | "-not" => {
                next_negated = !next_negated;
                i += 1;
            }
            "-maxdepth" => {
                i += 1;
                let v = args.get(i).ok_or("-maxdepth requires a value")?;
                max_depth = Some(v.parse().map_err(|_| format!("invalid -maxdepth '{v}'"))?);
                next_negated = false;
                i += 1;
            }
            "-mindepth" => {
                i += 1;
                let v = args.get(i).ok_or("-mindepth requires a value")?;
                min_depth = v.parse().map_err(|_| format!("invalid -mindepth '{v}'"))?;
                next_negated = false;
                i += 1;
            }
            "-type" => {
                i += 1;
                let v = args.get(i).ok_or("-type requires a value")?;
                let c = v.chars().next().ok_or("empty -type")?;
                type_filter = Some((next_negated, c));
                next_negated = false;
                i += 1;
            }
            "-name" => {
                i += 1;
                let v = args.get(i).ok_or("-name requires a pattern")?;
                let pat = Pattern::new(v).map_err(|e| format!("invalid -name '{v}': {e}"))?;
                name_filters.push((next_negated, false, pat));
                next_negated = false;
                i += 1;
            }
            "-iname" => {
                i += 1;
                let v = args.get(i).ok_or("-iname requires a pattern")?;
                let pat = Pattern::new(&v.to_ascii_lowercase()).map_err(|e| format!("invalid -iname '{v}': {e}"))?;
                name_filters.push((next_negated, true, pat));
                next_negated = false;
                i += 1;
            }
            "-path" => {
                i += 1;
                let v = args.get(i).ok_or("-path requires a pattern")?;
                let pat = Pattern::new(v).map_err(|e| format!("invalid -path '{v}': {e}"))?;
                path_filters.push((next_negated, pat));
                next_negated = false;
                i += 1;
            }
            "-exec" => {
                i += 1;
                let mut cmd_parts = Vec::new();
                let mut batch_plus = false;
                while i < args.len() {
                    if args[i] == ";" {
                        break;
                    }
                    if args[i] == "+" {
                        batch_plus = true;
                        break;
                    }
                    cmd_parts.push(args[i].clone());
                    i += 1;
                }
                if i >= args.len() {
                    return Err("-exec missing ';' or '+' terminator".to_string());
                }
                if cmd_parts.is_empty() {
                    return Err("-exec missing command".to_string());
                }
                let prog = cmd_parts.remove(0);
                exec_cmd = Some((prog, cmd_parts, batch_plus));
                next_negated = false;
                i += 1;
            }
            "-print" | "-a" | "-and" => {
                next_negated = false;
                i += 1;
            }
            other => return Err(format!("unsupported expression '{other}'")),
        }
    }

    let permit = WalkPermit::acquire();
    let mut wb = WalkBuilder::new(&roots[0]);
    for r in roots.iter().skip(1) {
        wb.add(r);
    }
    wb.standard_filters(false)
        .max_depth(max_depth)
        .threads(permit.threads());

    let out_paths = Arc::new(Mutex::new(Vec::<String>::new()));
    let type_filter = Arc::new(type_filter);
    let name_filters = Arc::new(name_filters);
    let path_filters = Arc::new(path_filters);
    let cwd_owned = cwd.to_path_buf();

    struct FlushFind {
        local: Vec<String>,
        shared: Arc<Mutex<Vec<String>>>,
    }
    impl Drop for FlushFind {
        fn drop(&mut self) {
            if !self.local.is_empty() {
                if let Ok(mut g) = self.shared.lock() {
                    g.append(&mut self.local);
                }
            }
        }
    }

    wb.build_parallel().run(|| {
        let out_paths = out_paths.clone();
        let type_filter = type_filter.clone();
        let name_filters = name_filters.clone();
        let path_filters = path_filters.clone();
        let cwd_owned = cwd_owned.clone();
        let mut flush = FlushFind {
            local: Vec::new(),
            shared: out_paths,
        };

        Box::new(move |entry| {
            let e = match entry {
                Ok(e) => e,
                Err(_) => return WalkState::Continue,
            };
            if e.depth() < min_depth {
                return WalkState::Continue;
            }
            let path = e.path();
            let ft = e.file_type();

            if let Some((neg, tc)) = *type_filter {
                let m = match tc {
                    'f' => ft.map(|f| f.is_file()).unwrap_or(false),
                    'd' => ft.map(|f| f.is_dir()).unwrap_or(false),
                    'l' => ft.map(|f| f.is_symlink()).unwrap_or(false),
                    _ => false,
                };
                if m == neg {
                    return WalkState::Continue;
                }
            }

            let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            let file_name_lower = file_name.to_ascii_lowercase();
            for (neg, ci, pat) in name_filters.iter() {
                let m = if *ci {
                    pat.matches(&file_name_lower)
                } else {
                    pat.matches(file_name)
                };
                if m == *neg {
                    return WalkState::Continue;
                }
            }

            let rel = format_path_display(&cwd_owned, path);
            for (neg, pat) in path_filters.iter() {
                if pat.matches(&rel) == *neg {
                    return WalkState::Continue;
                }
            }

            flush.local.push(rel);
            WalkState::Continue
        })
    });

    let mut list = out_paths.lock().map_err(|_| "lock poisoned".to_string())?;
    list.sort();

    if let Some((prog, tpl, batch_plus)) = exec_cmd {
        if list.is_empty() {
            return Ok((0, String::new(), String::new()));
        }
        let mut overall_code = 0;
        let mut all_out = String::new();
        let mut all_err = String::new();
        if batch_plus {
            let mut full_args = Vec::new();
            let mut substituted = false;
            for t in &tpl {
                if t == "{}" {
                    full_args.extend(list.iter().cloned());
                    substituted = true;
                } else {
                    full_args.push(t.clone());
                }
            }
            if !substituted {
                full_args.extend(list.iter().cloned());
            }
            let (code, o, e, used_ext) =
                dispatch_subcommand(&prog, &full_args, cwd, env, ctx);
            if used_ext {
                stats.used_external.store(true, Ordering::Relaxed);
            }
            overall_code = code;
            all_out.push_str(&o);
            all_err.push_str(&e);
        } else {
            for item in list.iter() {
                let full_args: Vec<String> = tpl.iter().map(|t| t.replace("{}", item)).collect();
                let (code, o, e, used_ext) =
                    dispatch_subcommand(&prog, &full_args, cwd, env, ctx);
                if used_ext {
                    stats.used_external.store(true, Ordering::Relaxed);
                }
                if code != 0 {
                    overall_code = code;
                }
                all_out.push_str(&o);
                all_err.push_str(&e);
            }
        }
        return Ok((overall_code, all_out, all_err));
    }

    let mut out = list.join("\n");
    if !out.is_empty() {
        out.push('\n');
    }
    Ok((0, out, String::new()))
}

// ============================================================================
// Built-in: `ls`
// ============================================================================

struct LsCommand {
    ctx: ExecCtx,
}

impl ShellCommand for LsCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;

            let code = tokio::task::spawn_blocking(move || match run_ls_sync(&args, &cwd, &ctx) {
                Ok((code, out, err)) => {
                    if !out.is_empty() {
                        let _ = stdout.write_all(out.as_bytes());
                    }
                    if !err.is_empty() {
                        let _ = stderr.write_all(err.as_bytes());
                    }
                    code
                }
                Err(e) => {
                    let _ = stderr.write_line(&format!("ls: {e}"));
                    if e.starts_with("[blocked by --root") { 1 } else { 2 }
                }
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

#[derive(Default, Clone, Copy)]
struct LsOpts {
    all: bool,
    almost_all: bool,
    long: bool,
    human: bool,
    recursive: bool,
    reverse: bool,
    sort_size: bool,
    sort_time: bool,
    dir_only: bool,
}

fn run_ls_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> Result<(i32, String, String), String> {
    let mut opts = LsOpts::default();
    let mut targets = Vec::new();
    let mut after_dashdash = false;

    for arg in args {
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            for ch in arg[1..].chars() {
                match ch {
                    'a' => opts.all = true,
                    'A' => opts.almost_all = true,
                    'l' => opts.long = true,
                    '1' => {}
                    'h' => opts.human = true,
                    'R' => opts.recursive = true,
                    'r' => opts.reverse = true,
                    'S' => opts.sort_size = true,
                    't' => opts.sort_time = true,
                    'd' => opts.dir_only = true,
                    'F' => {}
                    other => return Err(format!("unsupported flag '-{other}'")),
                }
            }
            continue;
        }
        targets.push(arg.clone());
    }

    if targets.is_empty() {
        targets.push(".".to_string());
    }

    let mut out = String::new();
    let mut err = String::new();
    let mut exit_code = 0;

    let mut files = Vec::new();
    let mut dirs = Vec::new();

    for t in &targets {
        let resolved = match ctx.resolve_path(cwd, t, PathAccess::Read) {
            Ok(p) => p,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                exit_code = 1;
                continue;
            }
        };
        match fs::metadata(&resolved) {
            Ok(meta) => {
                if opts.dir_only || !meta.is_dir() {
                    files.push((t.clone(), resolved, meta));
                } else {
                    dirs.push((t.clone(), resolved));
                }
            }
            Err(e) => {
                err.push_str(&format!("ls: cannot access '{t}': {e}\n"));
                exit_code = 1;
            }
        }
    }

    if !files.is_empty() {
        sort_ls_entries(&mut files, opts);
        for (name, _, meta) in &files {
            format_ls_entry(&mut out, name, meta, opts);
        }
    }

    let show_headers = targets.len() > 1 || opts.recursive;
    let mut visited: HashSet<PathBuf> = HashSet::new();
    for (idx, (display, dir_path)) in dirs.iter().enumerate() {
        if !files.is_empty() || idx > 0 {
            out.push('\n');
        }
        list_dir_recursive(&mut out, &mut err, &mut exit_code, display, dir_path, opts, show_headers, &mut visited);
    }

    Ok((exit_code, out, err))
}

#[allow(clippy::too_many_arguments)]
fn list_dir_recursive(
    out: &mut String,
    err: &mut String,
    exit_code: &mut i32,
    display: &str,
    dir_path: &Path,
    opts: LsOpts,
    show_header: bool,
    visited: &mut HashSet<PathBuf>,
) {
    if opts.recursive {
        if let Ok(canon) = canonicalize_clean(dir_path) {
            let ci = PathBuf::from(canon.to_string_lossy().to_ascii_lowercase());
            if !visited.insert(ci) {
                return;
            }
        }
    }
    if show_header {
        out.push_str(&format!("{display}:\n"));
    }
    let read_dir = match fs::read_dir(dir_path) {
        Ok(rd) => rd,
        Err(e) => {
            err.push_str(&format!("ls: cannot open '{display}': {e}\n"));
            *exit_code = 1;
            return;
        }
    };

    let mut entries = Vec::new();
    if opts.all && !opts.almost_all {
        if let Ok(m) = fs::metadata(dir_path) {
            entries.push((".".to_string(), dir_path.to_path_buf(), m));
        }
        if let Some(parent) = dir_path.parent() {
            if let Ok(m) = fs::metadata(parent) {
                entries.push(("..".to_string(), parent.to_path_buf(), m));
            }
        }
    }

    for entry in read_dir.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if !opts.all && !opts.almost_all && name.starts_with('.') {
            continue;
        }
        if let Ok(meta) = entry.metadata() {
            entries.push((name, entry.path(), meta));
        }
    }

    sort_ls_entries(&mut entries, opts);
    let mut subdirs = Vec::new();
    for (name, path, meta) in &entries {
        format_ls_entry(out, name, meta, opts);
        if opts.recursive && meta.is_dir() && name != "." && name != ".." {
            let sub_disp = if display == "." {
                name.clone()
            } else {
                format!("{}/{}", display.trim_end_matches('/'), name)
            };
            subdirs.push((sub_disp, path.clone()));
        }
    }

    for (sub_disp, sub_path) in subdirs {
        out.push('\n');
        list_dir_recursive(out, err, exit_code, &sub_disp, &sub_path, opts, true, visited);
    }
}

fn sort_ls_entries(entries: &mut [(String, PathBuf, fs::Metadata)], opts: LsOpts) {
    entries.sort_by(|a, b| {
        let ord = if opts.sort_size {
            b.2.len().cmp(&a.2.len()).then_with(|| a.0.cmp(&b.0))
        } else if opts.sort_time {
            let ta = a.2.modified().unwrap_or(UNIX_EPOCH);
            let tb = b.2.modified().unwrap_or(UNIX_EPOCH);
            tb.cmp(&ta).then_with(|| a.0.cmp(&b.0))
        } else {
            a.0.to_ascii_lowercase().cmp(&b.0.to_ascii_lowercase())
        };
        if opts.reverse { ord.reverse() } else { ord }
    });
}

fn format_ls_entry(out: &mut String, name: &str, meta: &fs::Metadata, opts: LsOpts) {
    if !opts.long {
        if meta.is_dir() {
            out.push_str(&format!("{name}/\n"));
        } else {
            out.push_str(&format!("{name}\n"));
        }
        return;
    }

    let kind = if meta.is_dir() { 'd' } else if meta.is_symlink() { 'l' } else { '-' };
    let ro = if meta.permissions().readonly() { "r-x" } else { "rwx" };
    let size_str = if opts.human {
        format_human_size(meta.len())
    } else {
        meta.len().to_string()
    };
    let mtime = meta.modified().ok().map(format_system_time).unwrap_or_else(|| "---- -- -- --:--".to_string());
    let suffix = if meta.is_dir() { "/" } else { "" };
    out.push_str(&format!("{kind}{ro}{ro}{ro} {size_str:>8} {mtime} {name}{suffix}\n"));
}

fn format_human_size(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "K", "M", "G", "T"];
    let mut size = bytes as f64;
    let mut unit = 0;
    while size >= 1024.0 && unit < UNITS.len() - 1 {
        size /= 1024.0;
        unit += 1;
    }
    if unit == 0 {
        format!("{bytes}B")
    } else {
        format!("{size:.1}{}", UNITS[unit])
    }
}

fn format_system_time(st: SystemTime) -> String {
    let secs = st.duration_since(UNIX_EPOCH).unwrap_or_default().as_secs() as i64;
    // Civil date from unix timestamp (Howard Hinnant's algorithm)
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let hour = rem / 3600;
    let min = (rem % 3600) / 60;

    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = mp + if mp < 10 { 3 } else { -9 };
    let y = y + if m <= 2 { 1 } else { 0 };
    format!("{y:04}-{m:02}-{d:02} {hour:02}:{min:02}")
}

// ============================================================================
// Built-in: `cat`
// ============================================================================

struct CatCommand {
    ctx: ExecCtx,
}

impl ShellCommand for CatCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_cat_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn run_cat_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let mut number_all = false;
    let mut number_nonblank = false;
    let mut squeeze_blank = false;
    let mut files = Vec::new();
    let mut after_dashdash = false;

    for arg in args {
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            for ch in arg[1..].chars() {
                match ch {
                    'n' => number_all = true,
                    'b' => number_nonblank = true,
                    's' => squeeze_blank = true,
                    other => {
                        let _ = stderr.write_line(&format!("cat: unsupported flag '-{other}'"));
                        return 1;
                    }
                }
            }
            continue;
        }
        files.push(arg.clone());
    }

    if files.is_empty() {
        files.push("-".to_string());
    }

    let mut exit_code = 0;
    let mut line_num = 1usize;
    let mut prev_blank = false;

    for path_str in files {
        if !number_all && !number_nonblank && !squeeze_blank {
            if path_str == "-" {
                if let Err(e) = stdin.clone().pipe_to_sender(stdout.clone()) {
                    let _ = stderr.write_line(&format!("cat: {e}"));
                    exit_code = 1;
                }
            } else {
                let full = match ctx.resolve_path(cwd, &path_str, PathAccess::Read) {
                    Ok(p) => p,
                    Err(msg) => {
                        let _ = stderr.write_line(&msg);
                        exit_code = 1;
                        continue;
                    }
                };
                match File::open(&full) {
                    Ok(mut f) => {
                        let mut buf = vec![0u8; 64 * 1024];
                        loop {
                            match f.read(&mut buf) {
                                Ok(0) => break,
                                Ok(n) => {
                                    if stdout.write_all(&buf[..n]).is_err() {
                                        break;
                                    }
                                }
                                Err(e) => {
                                    let _ = stderr.write_line(&format!("cat: {path_str}: {e}"));
                                    exit_code = 1;
                                    break;
                                }
                            }
                        }
                    }
                    Err(e) => {
                        let _ = stderr.write_line(&format!("cat: {path_str}: {e}"));
                        exit_code = 1;
                    }
                }
            }
            continue;
        }

        let reader: Box<dyn BufRead> = if path_str == "-" {
            Box::new(BufReader::with_capacity(64 * 1024, PipeReadAdapter(stdin.clone())))
        } else {
            let full = match ctx.resolve_path(cwd, &path_str, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    exit_code = 1;
                    continue;
                }
            };
            match File::open(&full) {
                Ok(f) => Box::new(BufReader::with_capacity(64 * 1024, f)),
                Err(e) => {
                    let _ = stderr.write_line(&format!("cat: {path_str}: {e}"));
                    exit_code = 1;
                    continue;
                }
            }
        };

        let mut reader = reader;
        let mut line = String::new();
        loop {
            line.clear();
            match reader.read_line(&mut line) {
                Ok(0) => break,
                Ok(_) => {
                    let is_blank = line == "\n" || line == "\r\n";
                    if squeeze_blank && is_blank && prev_blank {
                        continue;
                    }
                    prev_blank = is_blank;
                    if number_nonblank {
                        if is_blank {
                            let _ = stdout.write_all(line.as_bytes());
                        } else {
                            let _ = stdout.write_all(format!("{line_num:6}\t{line}").as_bytes());
                            line_num += 1;
                        }
                    } else if number_all {
                        let _ = stdout.write_all(format!("{line_num:6}\t{line}").as_bytes());
                        line_num += 1;
                    } else {
                        let _ = stdout.write_all(line.as_bytes());
                    }
                }
                Err(e) => {
                    let _ = stderr.write_line(&format!("cat: {path_str}: {e}"));
                    exit_code = 1;
                    break;
                }
            }
        }
    }

    exit_code
}

// ============================================================================
// Built-in: `head` & `tail`
// ============================================================================

struct HeadCommand {
    ctx: ExecCtx,
}

impl ShellCommand for HeadCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        execute_head_or_tail(context, self.ctx.clone(), true)
    }
}

struct TailCommand {
    ctx: ExecCtx,
}

impl ShellCommand for TailCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        execute_head_or_tail(context, self.ctx.clone(), false)
    }
}

enum SliceCount {
    Lines(usize),
    FromLine(usize),
    Bytes(usize),
}

fn parse_slice_line_count(is_head: bool, v: &str) -> Result<SliceCount, String> {
    if !is_head {
        if let Some(plus) = v.strip_prefix('+') {
            return plus
                .parse::<usize>()
                .map(|n| SliceCount::FromLine(n.max(1)))
                .map_err(|_| format!("invalid line count '{v}'"));
        }
    }
    v.parse::<usize>()
        .map(SliceCount::Lines)
        .map_err(|_| format!("invalid line count '{v}'"))
}

fn execute_head_or_tail(
    context: ShellCommandContext,
    ctx: ExecCtx,
    is_head: bool,
) -> LocalBoxFuture<'static, ExecuteResult> {
    async move {
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let stdin = context.stdin;
        let mut stdout = context.stdout;
        let mut stderr = context.stderr;
        let code = tokio::task::spawn_blocking(move || {
            run_head_or_tail_sync(is_head, &args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
        })
        .await
        .unwrap_or(1);
        ExecuteResult::from_exit_code(code)
    }
    .boxed_local()
}

fn run_head_or_tail_sync(
    is_head: bool,
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let cmd_name = if is_head { "head" } else { "tail" };
    let mut count = SliceCount::Lines(10);
    let mut quiet = false;
    let mut verbose = false;
    let mut files = Vec::new();
    let mut i = 0;

    while i < args.len() {
        let arg = &args[i];
        match arg.as_str() {
            "-q" | "--quiet" | "--silent" => quiet = true,
            "-v" | "--verbose" => verbose = true,
            "-n" | "--lines" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    let _ = stderr.write_line(&format!("{cmd_name}: -n requires a value"));
                    return 1;
                };
                match parse_slice_line_count(is_head, v) {
                    Ok(c) => count = c,
                    Err(msg) => {
                        let _ = stderr.write_line(&format!("{cmd_name}: {msg}"));
                        return 1;
                    }
                }
            }
            "-c" | "--bytes" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    let _ = stderr.write_line(&format!("{cmd_name}: -c requires a value"));
                    return 1;
                };
                match v.parse::<usize>() {
                    Ok(n) => count = SliceCount::Bytes(n),
                    Err(_) => {
                        let _ = stderr.write_line(&format!("{cmd_name}: invalid byte count '{v}'"));
                        return 1;
                    }
                }
            }
            s if s.starts_with("-n") && s.len() > 2 => {
                match parse_slice_line_count(is_head, &s[2..]) {
                    Ok(c) => count = c,
                    Err(msg) => {
                        let _ = stderr.write_line(&format!("{cmd_name}: {msg}"));
                        return 1;
                    }
                }
            }
            s if s.starts_with('-') && s.len() > 1 && s[1..].chars().all(|c| c.is_ascii_digit()) => {
                match s[1..].parse::<usize>() {
                    Ok(n) => count = SliceCount::Lines(n),
                    Err(_) => {
                        let _ = stderr.write_line(&format!("{cmd_name}: invalid count '{s}'"));
                        return 1;
                    }
                }
            }
            _ => files.push(arg.clone()),
        }
        i += 1;
    }

    if files.is_empty() {
        files.push("-".to_string());
    }

    let show_headers = verbose || (!quiet && files.len() > 1);
    let mut exit_code = 0;

    for (idx, path_str) in files.iter().enumerate() {
        let mut reader: Box<dyn BufRead> = if path_str == "-" {
            Box::new(BufReader::with_capacity(64 * 1024, PipeReadAdapter(stdin.clone())))
        } else {
            let full = match ctx.resolve_path(cwd, path_str, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    exit_code = 1;
                    continue;
                }
            };
            match File::open(&full) {
                Ok(f) => Box::new(BufReader::with_capacity(64 * 1024, f)),
                Err(e) => {
                    let _ = stderr.write_line(&format!("{cmd_name}: {path_str}: {e}"));
                    exit_code = 1;
                    continue;
                }
            }
        };

        if show_headers {
            if idx > 0 {
                let _ = stdout.write_all(b"\n");
            }
            let title = if path_str == "-" { "standard input" } else { path_str.as_str() };
            let _ = stdout.write_line(&format!("==> {title} <=="));
        }

        match (&count, is_head) {
            (SliceCount::Lines(n), true) => {
                let mut line = Vec::new();
                for _ in 0..*n {
                    line.clear();
                    match reader.read_until(b'\n', &mut line) {
                        Ok(0) => break,
                        Ok(_) => {
                            let _ = stdout.write_all(&line);
                        }
                        Err(e) => {
                            let _ = stderr.write_line(&format!("{cmd_name}: {e}"));
                            exit_code = 1;
                            break;
                        }
                    }
                }
            }
            (SliceCount::Bytes(n), true) => {
                let mut remaining = *n;
                let mut buf = [0u8; 8192];
                while remaining > 0 {
                    let to_read = remaining.min(buf.len());
                    match reader.read(&mut buf[..to_read]) {
                        Ok(0) => break,
                        Ok(got) => {
                            let _ = stdout.write_all(&buf[..got]);
                            remaining -= got;
                        }
                        Err(e) => {
                            let _ = stderr.write_line(&format!("{cmd_name}: {e}"));
                            exit_code = 1;
                            break;
                        }
                    }
                }
            }
            (SliceCount::Lines(n), false) => {
                if *n == 0 {
                    continue;
                }
                let mut ring: VecDeque<Vec<u8>> = VecDeque::with_capacity((*n).min(1024));
                let mut line = Vec::new();
                loop {
                    line.clear();
                    match reader.read_until(b'\n', &mut line) {
                        Ok(0) => break,
                        Ok(_) => {
                            if ring.len() == *n {
                                ring.pop_front();
                            }
                            ring.push_back(line.clone());
                        }
                        Err(e) => {
                            let _ = stderr.write_line(&format!("{cmd_name}: {e}"));
                            exit_code = 1;
                            break;
                        }
                    }
                }
                for l in ring {
                    let _ = stdout.write_all(&l);
                }
            }
            (SliceCount::FromLine(start_line), false) => {
                let mut cur = 1usize;
                let mut line = Vec::new();
                loop {
                    line.clear();
                    match reader.read_until(b'\n', &mut line) {
                        Ok(0) => break,
                        Ok(_) => {
                            if cur >= *start_line {
                                let _ = stdout.write_all(&line);
                            }
                            cur += 1;
                        }
                        Err(e) => {
                            let _ = stderr.write_line(&format!("{cmd_name}: {e}"));
                            exit_code = 1;
                            break;
                        }
                    }
                }
            }
            (SliceCount::Bytes(n), false) => {
                if *n == 0 {
                    continue;
                }
                let mut ring: VecDeque<u8> = VecDeque::with_capacity((*n).min(65536));
                let mut buf = [0u8; 8192];
                loop {
                    match reader.read(&mut buf) {
                        Ok(0) => break,
                        Ok(got) => {
                            for &b in &buf[..got] {
                                if ring.len() == *n {
                                    ring.pop_front();
                                }
                                ring.push_back(b);
                            }
                        }
                        Err(e) => {
                            let _ = stderr.write_line(&format!("{cmd_name}: {e}"));
                            exit_code = 1;
                            break;
                        }
                    }
                }
                let (s1, s2) = ring.as_slices();
                let _ = stdout.write_all(s1);
                let _ = stdout.write_all(s2);
            }
            (SliceCount::FromLine(_), true) => {}
        }
    }

    exit_code
}

// ============================================================================
// Built-in: `wc`
// ============================================================================

struct WcCommand {
    ctx: ExecCtx,
}

#[derive(Default, Clone, Copy)]
struct WcCounts {
    lines: usize,
    words: usize,
    bytes: usize,
    chars: usize,
    max_line: usize,
}

impl ShellCommand for WcCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_wc_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(1);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn run_wc_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let mut show_l = false;
    let mut show_w = false;
    let mut show_c = false;
    let mut show_m = false;
    let mut show_max = false;
    let mut files = Vec::new();
    let mut after_dashdash = false;

    for arg in args {
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            for ch in arg[1..].chars() {
                match ch {
                    'l' => show_l = true,
                    'w' => show_w = true,
                    'c' => show_c = true,
                    'm' => show_m = true,
                    'L' => show_max = true,
                    other => {
                        let _ = stderr.write_line(&format!("wc: unsupported flag '-{other}'"));
                        return 1;
                    }
                }
            }
        } else {
            files.push(arg.clone());
        }
    }

    if !show_l && !show_w && !show_c && !show_m && !show_max {
        show_l = true;
        show_w = true;
        show_c = true;
    }

    let is_stdin_only = files.is_empty();
    if is_stdin_only {
        files.push("-".to_string());
    }

    let mut total = WcCounts::default();
    let mut rows: Vec<(WcCounts, Option<String>)> = Vec::new();
    let mut exit_code = 0;

    for f in &files {
        let mut owned_buf = Vec::new();
        let data_slice: Arc<Vec<u8>> = if f == "-" {
            if let Err(e) = stdin.clone().pipe_to(&mut owned_buf) {
                let _ = stderr.write_line(&format!("wc: {f}: {e}"));
                exit_code = 1;
                continue;
            }
            Arc::new(owned_buf)
        } else {
            let full = match ctx.resolve_path(cwd, f, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    exit_code = 1;
                    continue;
                }
            };
            match workspace_cache::global().read_file_verified(&full) {
                Ok(b) => b,
                Err(e) => {
                    let _ = stderr.write_line(&format!("wc: {f}: {e}"));
                    exit_code = 1;
                    continue;
                }
            }
        };
        let counts = count_wc(&data_slice, show_w, show_m, show_max);
        total.lines += counts.lines;
        total.words += counts.words;
        total.bytes += counts.bytes;
        total.chars += counts.chars;
        total.max_line = total.max_line.max(counts.max_line);
        rows.push((counts, if is_stdin_only { None } else { Some(f.clone()) }));
    }

    let multi = rows.len() > 1;
    let only_one_metric = [show_l, show_w, show_c, show_m, show_max]
        .iter()
        .filter(|&&b| b)
        .count()
        == 1;

    for (counts, name) in &rows {
        let line = format_wc_row(
            *counts,
            name.as_deref(),
            show_l,
            show_w,
            show_c,
            show_m,
            show_max,
            only_one_metric && name.is_none(),
        );
        let _ = stdout.write_line(&line);
    }
    if multi {
        let line = format_wc_row(total, Some("total"), show_l, show_w, show_c, show_m, show_max, false);
        let _ = stdout.write_line(&line);
    }

    exit_code
}

fn count_wc(data: &[u8], need_words: bool, need_chars: bool, need_max: bool) -> WcCounts {
    let lines = memchr::memchr_iter(b'\n', data).count();
    let mut words = 0usize;
    let mut max_line = 0usize;

    if need_words || need_max {
        let mut in_word = false;
        let mut cur_line_len = 0usize;
        for &b in data {
            if need_max {
                if b == b'\n' {
                    max_line = max_line.max(cur_line_len);
                    cur_line_len = 0;
                } else if b != b'\r' {
                    cur_line_len += 1;
                }
            }
            if need_words {
                if b.is_ascii_whitespace() {
                    in_word = false;
                } else if !in_word {
                    in_word = true;
                    words += 1;
                }
            }
        }
        if need_max {
            max_line = max_line.max(cur_line_len);
        }
    }

    let chars = if need_chars {
        String::from_utf8_lossy(data).chars().count()
    } else {
        0
    };
    WcCounts {
        lines,
        words,
        bytes: data.len(),
        chars,
        max_line,
    }
}

#[allow(clippy::too_many_arguments)]
fn format_wc_row(
    c: WcCounts,
    name: Option<&str>,
    show_l: bool,
    show_w: bool,
    show_c: bool,
    show_m: bool,
    show_max: bool,
    compact_single: bool,
) -> String {
    let mut vals = Vec::new();
    if show_l {
        vals.push(c.lines);
    }
    if show_w {
        vals.push(c.words);
    }
    if show_m {
        vals.push(c.chars);
    }
    if show_c {
        vals.push(c.bytes);
    }
    if show_max {
        vals.push(c.max_line);
    }
    if compact_single && vals.len() == 1 {
        return vals[0].to_string();
    }
    let mut out = vals
        .iter()
        .map(|v| format!("{v:>7}"))
        .collect::<Vec<_>>()
        .join(" ");
    if let Some(n) = name {
        out.push(' ');
        out.push_str(n);
    }
    out
}

// ============================================================================
// `--root` Guarded Mutating Built-ins (`cd`, `mkdir`, `rm`, `cp`, `mv`)
// ============================================================================

struct GuardedCdCommand {
    stats: Arc<ExecStats>,
    root: PathBuf,
}

impl ShellCommand for GuardedCdCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let target = if args.is_empty() {
            self.root.clone()
        } else if args[0] == "-" {
            context
                .state
                .get_var(OsStr::new("OLDPWD"))
                .map(PathBuf::from)
                .unwrap_or_else(|| self.root.clone())
        } else {
            resolve_arg_path(&cwd, &args[0])
        };

        match check_path_within_root(&self.root, &target) {
            Ok(clean) => {
                if !clean.is_dir() {
                    let _ = context
                        .stderr
                        .write_line(&format!("cd: {}: Not a directory", target.display()));
                    return Box::pin(futures::future::ready(ExecuteResult::from_exit_code(1)));
                }
                Box::pin(futures::future::ready(ExecuteResult::Continue(
                    0,
                    vec![EnvChange::Cd(clean)],
                    Vec::new(),
                )))
            }
            Err(msg) => {
                let _ = context.stderr.write_line(&msg);
                Box::pin(futures::future::ready(ExecuteResult::from_exit_code(1)))
            }
        }
    }
}

struct GuardedMkdirCommand {
    ctx: ExecCtx,
}

fn run_mkdir_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let mut parents = false;
    let mut paths = Vec::new();
    let mut after_dashdash = false;
    for a in args {
        if !after_dashdash && a == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && (a == "-p" || a == "--parents") {
            parents = true;
        } else if !after_dashdash && a.starts_with('-') {
            return (1, String::new(), format!("mkdir: unsupported flag '{a}'\n"));
        } else {
            paths.push(a.clone());
        }
    }
    if paths.is_empty() {
        return (1, String::new(), "mkdir: missing operand\n".to_string());
    }
    let mut code = 0;
    let mut err = String::new();
    for raw in paths {
        match ctx.resolve_path(cwd, &raw, PathAccess::Write) {
            Ok(clean) => {
                let res = if parents {
                    fs::create_dir_all(&clean)
                } else {
                    fs::create_dir(&clean)
                };
                if let Err(e) = res {
                    err.push_str(&format!("mkdir: {raw}: {e}\n"));
                    code = 1;
                } else {
                    workspace_cache::global().invalidate_file_mutation(&clean, true);
                }
            }
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
            }
        }
    }
    (code, String::new(), err)
}

impl ShellCommand for GuardedMkdirCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let (code, _, err) = run_mkdir_sync(&args, &cwd, &self.ctx);
        if !err.is_empty() {
            let _ = context.stderr.write_all(err.as_bytes());
        }
        Box::pin(futures::future::ready(ExecuteResult::from_exit_code(code)))
    }
}

struct GuardedRmCommand {
    ctx: ExecCtx,
}

fn run_rm_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let mut recursive = false;
    let mut force = false;
    let mut remove_empty_dirs = false;
    let mut paths = Vec::new();
    let mut after_dashdash = false;
    for a in args {
        if !after_dashdash && a == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && a.starts_with('-') && a.len() > 1 {
            for c in a[1..].chars() {
                match c {
                    'r' | 'R' => recursive = true,
                    'f' => force = true,
                    'd' => remove_empty_dirs = true,
                    other => {
                        return (1, String::new(), format!("rm: unsupported flag '-{other}'\n"));
                    }
                }
            }
        } else {
            paths.push(a.clone());
        }
    }
    if paths.is_empty() && !force {
        return (1, String::new(), "rm: missing operand\n".to_string());
    }
    let mut code = 0;
    let mut err = String::new();
    for raw in paths {
        let clean = match ctx.resolve_path(cwd, &raw, PathAccess::Unlink) {
            Ok(c) => c,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
                continue;
            }
        };
        if let Some(ref root_dir) = ctx.root {
            if path_starts_with_ci(root_dir, &clean) && path_starts_with_ci(&clean, root_dir) {
                err.push_str("[blocked by --root: cannot delete root directory]\n");
                code = 1;
                continue;
            }
        }
        let meta = match fs::symlink_metadata(&clean) {
            Ok(m) => m,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if !force {
                    err.push_str(&format!("rm: {raw}: No such file or directory\n"));
                    code = 1;
                }
                continue;
            }
            Err(e) => {
                err.push_str(&format!("rm: {raw}: {e}\n"));
                code = 1;
                continue;
            }
        };
        let res = if meta.file_type().is_symlink() {
            // Never recurse through a symlink/junction target; remove only the link itself.
            fs::remove_file(&clean).or_else(|_| fs::remove_dir(&clean))
        } else if meta.is_dir() {
            if recursive {
                fs::remove_dir_all(&clean)
            } else if remove_empty_dirs {
                fs::remove_dir(&clean)
            } else {
                err.push_str(&format!("rm: {raw}: is a directory\n"));
                code = 1;
                continue;
            }
        } else {
            fs::remove_file(&clean)
        };
        if let Err(e) = res {
            err.push_str(&format!("rm: {raw}: {e}\n"));
            code = 1;
        } else {
            workspace_cache::global().invalidate_file_mutation(&clean, true);
        }
    }
    (code, String::new(), err)
}

impl ShellCommand for GuardedRmCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let (code, _, err) = run_rm_sync(&args, &cwd, &self.ctx);
        if !err.is_empty() {
            let _ = context.stderr.write_all(err.as_bytes());
        }
        Box::pin(futures::future::ready(ExecuteResult::from_exit_code(code)))
    }
}

struct GuardedCpCommand {
    ctx: ExecCtx,
}

fn run_cp_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let mut recursive = false;
    let mut paths = Vec::new();
    let mut after_dashdash = false;
    for a in args {
        if !after_dashdash && a == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && a.starts_with('-') && a.len() > 1 {
            for c in a[1..].chars() {
                match c {
                    'r' | 'R' => recursive = true,
                    'f' | 'p' => {}
                    other => {
                        return (1, String::new(), format!("cp: unsupported flag '-{other}'\n"));
                    }
                }
            }
        } else {
            paths.push(a.clone());
        }
    }
    if paths.len() < 2 {
        return (1, String::new(), "cp: missing file operand\n".to_string());
    }
    let dst_raw = paths.pop().unwrap();
    let dst = match ctx.resolve_path(cwd, &dst_raw, PathAccess::Write) {
        Ok(p) => p,
        Err(msg) => return (1, String::new(), format!("{msg}\n")),
    };
    if paths.len() > 1 && !dst.is_dir() {
        return (1, String::new(), format!("cp: target '{dst_raw}' is not a directory\n"));
    }
    let mut code = 0;
    let mut err = String::new();
    for src_raw in &paths {
        let src = match ctx.resolve_path(cwd, src_raw, PathAccess::Read) {
            Ok(p) => p,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
                continue;
            }
        };
        let target_cand = if dst.is_dir() {
            match src.file_name() {
                Some(n) => dst.join(n),
                None => dst.clone(),
            }
        } else {
            dst.clone()
        };
        let target = match ctx.root {
            Some(ref r) => match check_path_within_root_access(r, &target_cand, PathAccess::Write) {
                Ok(p) => p,
                Err(msg) => {
                    err.push_str(&format!("{msg}\n"));
                    code = 1;
                    continue;
                }
            },
            None => target_cand,
        };
        if let (Ok(sc), Ok(tc)) = (canonicalize_clean(&src), canonicalize_clean(&target)) {
            if path_starts_with_ci(&sc, &tc) && path_starts_with_ci(&tc, &sc) {
                err.push_str(&format!("cp: '{src_raw}' and '{}' are the same file\n", target.display()));
                code = 1;
                continue;
            }
        }
        if src.is_dir() {
            if let Ok(sc) = canonicalize_clean(&src) {
                let tn = canonicalize_clean(&target).unwrap_or_else(|_| normalize_lexical_components(&target));
                if path_starts_with_ci(&tn, &sc) {
                    err.push_str(&format!("cp: cannot copy directory '{src_raw}' into itself\n"));
                    code = 1;
                    continue;
                }
            }
        }
        let res = if src.is_dir() {
            if recursive {
                copy_dir_recursive(&src, &target)
            } else {
                Err(io::Error::new(io::ErrorKind::InvalidInput, "omitting directory (pass -r)"))
            }
        } else {
            fs::copy(&src, &target).map(|_| ())
        };
        if let Err(e) = res {
            err.push_str(&format!("cp: {src_raw}: {e}\n"));
            code = 1;
        } else {
            workspace_cache::global().invalidate_file_mutation(&target, true);
        }
    }
    (code, String::new(), err)
}

impl ShellCommand for GuardedCpCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let (code, _, err) = run_cp_sync(&args, &cwd, &self.ctx);
        if !err.is_empty() {
            let _ = context.stderr.write_all(err.as_bytes());
        }
        Box::pin(futures::future::ready(ExecuteResult::from_exit_code(code)))
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        if ty.is_symlink() {
            continue;
        }
        let out_path = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &out_path)?;
        } else {
            fs::copy(entry.path(), &out_path)?;
        }
    }
    Ok(())
}

struct GuardedMvCommand {
    ctx: ExecCtx,
}

fn run_mv_sync(args: &[String], cwd: &Path, ctx: &ExecCtx) -> (i32, String, String) {
    let mut paths = Vec::new();
    let mut after_dashdash = false;
    for a in args {
        if !after_dashdash && a == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && a.starts_with('-') && a.len() > 1 {
            if a != "-f" {
                return (1, String::new(), format!("mv: unsupported flag '{a}'\n"));
            }
        } else {
            paths.push(a.clone());
        }
    }
    if paths.len() < 2 {
        return (1, String::new(), "mv: missing file operand\n".to_string());
    }
    let dst_raw = paths.pop().unwrap();
    let dst = match ctx.resolve_path(cwd, &dst_raw, PathAccess::Write) {
        Ok(p) => p,
        Err(msg) => return (1, String::new(), format!("{msg}\n")),
    };
    if paths.len() > 1 && !dst.is_dir() {
        return (1, String::new(), format!("mv: target '{dst_raw}' is not a directory\n"));
    }
    let mut code = 0;
    let mut err = String::new();
    for src_raw in &paths {
        let src = match ctx.resolve_path(cwd, src_raw, PathAccess::Unlink) {
            Ok(p) => p,
            Err(msg) => {
                err.push_str(&format!("{msg}\n"));
                code = 1;
                continue;
            }
        };
        let target_cand = if dst.is_dir() {
            match src.file_name() {
                Some(n) => dst.join(n),
                None => dst.clone(),
            }
        } else {
            dst.clone()
        };
        let target = match ctx.root {
            Some(ref r) => match check_path_within_root_access(r, &target_cand, PathAccess::Write) {
                Ok(p) => p,
                Err(msg) => {
                    err.push_str(&format!("{msg}\n"));
                    code = 1;
                    continue;
                }
            },
            None => target_cand,
        };
        if src.is_dir() {
            if let Ok(sc) = canonicalize_clean(&src) {
                let tn = canonicalize_clean(&target).unwrap_or_else(|_| normalize_lexical_components(&target));
                if path_starts_with_ci(&tn, &sc) {
                    err.push_str(&format!("mv: cannot move '{src_raw}' into a subdirectory of itself\n"));
                    code = 1;
                    continue;
                }
            }
        }
        if let Err(e) = fs::rename(&src, &target) {
            err.push_str(&format!("mv: {src_raw}: {e}\n"));
            code = 1;
        } else {
            workspace_cache::global().invalidate_file_mutation(&src, true);
            workspace_cache::global().invalidate_file_mutation(&target, true);
        }
    }
    (code, String::new(), err)
}

impl ShellCommand for GuardedMvCommand {
    fn execute(&self, mut context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let args = arg_strings(&context.args);
        let cwd = context.state.cwd().clone();
        let (code, _, err) = run_mv_sync(&args, &cwd, &self.ctx);
        if !err.is_empty() {
            let _ = context.stderr.write_all(err.as_bytes());
        }
        Box::pin(futures::future::ready(ExecuteResult::from_exit_code(code)))
    }
}

// ============================================================================
// Built-in: `sort`
// ============================================================================

struct SortCommand {
    ctx: ExecCtx,
}

impl ShellCommand for SortCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_sort_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

pub(crate) fn read_text_inputs(
    files: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: &ShellPipeReader,
    cmd_name: &str,
    stderr: &mut ShellPipeWriter,
) -> Result<Vec<String>, i32> {
    let targets = if files.is_empty() {
        vec!["-".to_string()]
    } else {
        files.to_vec()
    };
    let mut lines = Vec::new();
    for f in targets {
        let data: Arc<Vec<u8>> = if f == "-" {
            let mut buf = Vec::new();
            if let Err(e) = stdin.clone().pipe_to(&mut buf) {
                let _ = stderr.write_line(&format!("{cmd_name}: {f}: {e}"));
                return Err(2);
            }
            Arc::new(buf)
        } else {
            let full = match ctx.resolve_path(cwd, &f, PathAccess::Read) {
                Ok(p) => p,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    return Err(1);
                }
            };
            match workspace_cache::global().read_file_verified(&full) {
                Ok(b) => b,
                Err(e) => {
                    let _ = stderr.write_line(&format!("{cmd_name}: {f}: {e}"));
                    return Err(2);
                }
            }
        };
        let s = String::from_utf8_lossy(&data);
        for line in s.lines() {
            lines.push(line.to_string());
        }
    }
    Ok(lines)
}

fn leading_numeric_prefix(s: &str) -> f64 {
    let trimmed = s.trim_start();
    let mut end = 0;
    let mut seen_digit = false;
    let mut seen_dot = false;
    for (idx, ch) in trimmed.char_indices() {
        if idx == 0 && (ch == '-' || ch == '+') {
            end = idx + ch.len_utf8();
        } else if ch.is_ascii_digit() {
            seen_digit = true;
            end = idx + 1;
        } else if ch == '.' && !seen_dot {
            seen_dot = true;
            end = idx + 1;
        } else {
            break;
        }
    }
    if !seen_digit {
        return 0.0;
    }
    trimmed[..end].parse::<f64>().unwrap_or(0.0)
}

fn parse_human_sort_num(s: &str) -> f64 {
    let trimmed = s.trim_start();
    let mut end = 0;
    for (idx, ch) in trimmed.char_indices() {
        if (idx == 0 && (ch == '-' || ch == '+')) || ch.is_ascii_digit() || ch == '.' {
            end = idx + ch.len_utf8();
        } else {
            break;
        }
    }
    if end == 0 {
        return 0.0;
    }
    let base = trimmed[..end].parse::<f64>().unwrap_or(0.0);
    let mul = match trimmed[end..].chars().next().map(|c| c.to_ascii_uppercase()) {
        Some('K') => 1024.0,
        Some('M') => 1024.0 * 1024.0,
        Some('G') => 1024.0 * 1024.0 * 1024.0,
        Some('T') => 1024.0 * 1024.0 * 1024.0 * 1024.0,
        _ => 1.0,
    };
    base * mul
}

fn sort_key_slice(line: &str, key_col: Option<usize>, field_sep: Option<char>) -> &str {
    let Some(k) = key_col else {
        return line;
    };
    let idx = k.saturating_sub(1);
    match field_sep {
        Some(sep) => line.split(sep).nth(idx).unwrap_or(""),
        None => line.split_whitespace().nth(idx).unwrap_or(""),
    }
}

fn parse_sort_key_spec(
    spec: &str,
    key_col: &mut Option<usize>,
    numeric: &mut bool,
    reverse: &mut bool,
    human: &mut bool,
    ignore_case: &mut bool,
) -> Result<(), String> {
    let mut parts = spec.split(',');
    let start = parts.next().unwrap_or("");
    let digits_end = start
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(start.len());
    let col = start[..digits_end]
        .parse::<usize>()
        .ok()
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("sort: invalid key specification '{spec}'"))?;
    *key_col = Some(col);
    for part in std::iter::once(&start[digits_end..]).chain(parts) {
        for ch in part.chars() {
            match ch {
                '0'..='9' | '.' | 'b' => {}
                'n' => *numeric = true,
                'r' => *reverse = true,
                'h' => *human = true,
                'f' => *ignore_case = true,
                other => {
                    return Err(format!("sort: unsupported key modifier '-{other}' in '{spec}'"));
                }
            }
        }
    }
    Ok(())
}

fn run_sort_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let mut reverse = false;
    let mut numeric = false;
    let mut human = false;
    let mut unique = false;
    let mut ignore_case = false;
    let mut key_col: Option<usize> = None;
    let mut field_sep: Option<char> = None;
    let mut files = Vec::new();
    let mut after_dashdash = false;
    let mut i = 0;

    while i < args.len() {
        let arg = &args[i];
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            i += 1;
            continue;
        }
        if !after_dashdash && arg == "-k" {
            i += 1;
            let Some(v) = args.get(i) else {
                let _ = stderr.write_line("sort: option '-k' requires an argument");
                return 2;
            };
            if let Err(msg) = parse_sort_key_spec(
                v,
                &mut key_col,
                &mut numeric,
                &mut reverse,
                &mut human,
                &mut ignore_case,
            ) {
                let _ = stderr.write_line(&msg);
                return 2;
            }
            i += 1;
            continue;
        }
        if !after_dashdash && arg == "-t" {
            i += 1;
            if let Some(v) = args.get(i) {
                field_sep = v.chars().next();
            }
            i += 1;
            continue;
        }
        if !after_dashdash && arg.starts_with("-k") && arg.len() > 2 {
            if let Err(msg) = parse_sort_key_spec(
                &arg[2..],
                &mut key_col,
                &mut numeric,
                &mut reverse,
                &mut human,
                &mut ignore_case,
            ) {
                let _ = stderr.write_line(&msg);
                return 2;
            }
            i += 1;
            continue;
        }
        if !after_dashdash && arg.starts_with("-t") && arg.len() > 2 {
            field_sep = arg[2..].chars().next();
            i += 1;
            continue;
        }
        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            for ch in arg[1..].chars() {
                match ch {
                    'r' => reverse = true,
                    'n' => numeric = true,
                    'h' => human = true,
                    'u' => unique = true,
                    'f' => ignore_case = true,
                    other => {
                        let _ = stderr.write_line(&format!("sort: unsupported flag '-{other}'"));
                        return 2;
                    }
                }
            }
        } else {
            files.push(arg.clone());
        }
        i += 1;
    }

    let mut lines = match read_text_inputs(&files, cwd, ctx, &stdin, "sort", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    lines.sort_by(|a, b| {
        let ka = sort_key_slice(a, key_col, field_sep);
        let kb = sort_key_slice(b, key_col, field_sep);
        let ord = if human {
            parse_human_sort_num(ka).total_cmp(&parse_human_sort_num(kb)).then_with(|| a.cmp(b))
        } else if numeric {
            let na = leading_numeric_prefix(ka);
            let nb = leading_numeric_prefix(kb);
            na.total_cmp(&nb).then_with(|| {
                if ignore_case {
                    ka.to_ascii_lowercase().cmp(&kb.to_ascii_lowercase())
                } else {
                    ka.cmp(kb)
                }
            })
        } else if ignore_case {
            ka.to_ascii_lowercase().cmp(&kb.to_ascii_lowercase())
        } else {
            ka.cmp(kb)
        };
        if reverse { ord.reverse() } else { ord }
    });

    if unique {
        lines.dedup_by(|a, b| {
            let ka = sort_key_slice(a, key_col, field_sep);
            let kb = sort_key_slice(b, key_col, field_sep);
            if human {
                parse_human_sort_num(ka) == parse_human_sort_num(kb)
            } else if numeric {
                leading_numeric_prefix(ka) == leading_numeric_prefix(kb)
            } else if ignore_case {
                ka.eq_ignore_ascii_case(kb)
            } else {
                ka == kb
            }
        });
    }

    if !lines.is_empty() {
        let mut out = lines.join("\n");
        out.push('\n');
        let _ = stdout.write_all(out.as_bytes());
    }
    0
}

// ============================================================================
// Built-in: `uniq`
// ============================================================================

struct UniqCommand {
    ctx: ExecCtx,
}

impl ShellCommand for UniqCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_uniq_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn run_uniq_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let mut show_count = false;
    let mut only_dups = false;
    let mut only_unique = false;
    let mut ignore_case = false;
    let mut files = Vec::new();
    let mut after_dashdash = false;

    for arg in args {
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            continue;
        }
        if !after_dashdash && arg.starts_with('-') && arg.len() > 1 {
            for ch in arg[1..].chars() {
                match ch {
                    'c' => show_count = true,
                    'd' => only_dups = true,
                    'u' => only_unique = true,
                    'i' => ignore_case = true,
                    other => {
                        let _ = stderr.write_line(&format!("uniq: unsupported flag '-{other}'"));
                        return 2;
                    }
                }
            }
        } else {
            files.push(arg.clone());
        }
    }

    let input_files: Vec<String> = files.into_iter().take(1).collect();
    let lines = match read_text_inputs(&input_files, cwd, ctx, &stdin, "uniq", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let mut groups: Vec<(String, usize)> = Vec::new();
    for line in lines {
        let same = groups.last().is_some_and(|(prev, _)| {
            if ignore_case {
                prev.eq_ignore_ascii_case(&line)
            } else {
                prev == &line
            }
        });
        if same {
            if let Some(last) = groups.last_mut() {
                last.1 += 1;
            }
        } else {
            groups.push((line, 1));
        }
    }

    let mut out = String::new();
    for (line, count) in groups {
        if only_dups && count < 2 {
            continue;
        }
        if only_unique && count > 1 {
            continue;
        }
        if show_count {
            out.push_str(&format!("{count:>7} {line}\n"));
        } else {
            out.push_str(&format!("{line}\n"));
        }
    }
    if !out.is_empty() {
        let _ = stdout.write_all(out.as_bytes());
    }
    0
}

// ============================================================================
// Built-in: `sed` (line/range print, deletion, regex s/// substitution)
// ============================================================================

struct SedCommand {
    ctx: ExecCtx,
}

impl ShellCommand for SedCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let stdin = context.stdin;
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_sed_sync(&args, &cwd, &ctx, stdin, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

#[derive(Clone)]
enum SedAddr {
    All,
    Line(usize),
    Last,
    Range(usize, Option<usize>), // None end = $
    Regex(grep_regex::RegexMatcher),
}

impl SedAddr {
    fn matches(&self, lnum: usize, total_lines: usize, line: &str) -> bool {
        use grep_matcher::Matcher;
        match self {
            Self::All => true,
            Self::Line(n) => lnum == *n,
            Self::Last => lnum == total_lines,
            Self::Range(start, end) => lnum >= *start && end.map(|e| lnum <= e).unwrap_or(true),
            Self::Regex(m) => m.is_match(line.as_bytes()).unwrap_or(false),
        }
    }
}

enum SedAction {
    Print,
    Delete,
    Sub {
        matcher: grep_regex::RegexMatcher,
        repl: String,
        global: bool,
        print_on_match: bool,
    },
}

struct SedRule {
    addr: SedAddr,
    action: SedAction,
}

fn parse_sed_addr_prefix(s: &str) -> Result<(SedAddr, &str), String> {
    let trimmed = s.trim_start();
    if trimmed.is_empty() {
        return Err("empty sed command".to_string());
    }
    if let Some(rest_after_slash) = trimmed.strip_prefix('/') {
        let mut pat = String::new();
        let mut chars = rest_after_slash.char_indices();
        let mut end_idx = None;
        while let Some((idx, ch)) = chars.next() {
            if ch == '\\' {
                if let Some((_, next_ch)) = chars.next() {
                    if next_ch != '/' {
                        pat.push('\\');
                    }
                    pat.push(next_ch);
                }
            } else if ch == '/' {
                end_idx = Some(idx + 1);
                break;
            } else {
                pat.push(ch);
            }
        }
        let end = end_idx.ok_or("sed: unterminated regex address")?;
        let matcher = RegexMatcherBuilder::new()
            .build(&pat)
            .map_err(|e| format!("sed: invalid address regex '{pat}': {e}"))?;
        return Ok((SedAddr::Regex(matcher), rest_after_slash[end..].trim_start()));
    }

    if let Some(rest) = trimmed.strip_prefix('$') {
        return Ok((SedAddr::Last, rest.trim_start()));
    }

    let num_end = trimmed
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(trimmed.len());
    if num_end == 0 {
        return Ok((SedAddr::All, trimmed));
    }
    let start_n: usize = trimmed[..num_end]
        .parse()
        .map_err(|_| "sed: invalid line number".to_string())?;
    let rest = trimmed[num_end..].trim_start();
    if let Some(after_comma) = rest.strip_prefix(',') {
        let after_comma = after_comma.trim_start();
        if let Some(rem) = after_comma.strip_prefix('$') {
            return Ok((SedAddr::Range(start_n, None), rem.trim_start()));
        }
        let end_digits = after_comma
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(after_comma.len());
        if end_digits == 0 {
            return Err("sed: invalid range end".to_string());
        }
        let end_n: usize = after_comma[..end_digits]
            .parse()
            .map_err(|_| "sed: invalid range end".to_string())?;
        return Ok((
            SedAddr::Range(start_n, Some(end_n)),
            after_comma[end_digits..].trim_start(),
        ));
    }
    Ok((SedAddr::Line(start_n), rest))
}

fn parse_delimited_part(s: &str, delim: char) -> Result<(String, &str), String> {
    let mut out = String::new();
    let mut chars = s.char_indices();
    while let Some((idx, ch)) = chars.next() {
        if ch == '\\' {
            if let Some((_, next_ch)) = chars.next() {
                if next_ch == delim {
                    out.push(delim);
                } else {
                    out.push('\\');
                    out.push(next_ch);
                }
            } else {
                out.push('\\');
            }
        } else if ch == delim {
            return Ok((out, &s[idx + ch.len_utf8()..]));
        } else {
            out.push(ch);
        }
    }
    Err(format!("sed: unterminated '{delim}' delimiter"))
}

fn bre_to_ere_parens(pat: &str) -> String {
    let mut out = String::with_capacity(pat.len());
    let mut chars = pat.chars().peekable();
    let mut in_class = false;
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some(esc @ ('(' | ')' | '{' | '}' | '+' | '?' | '|')) if !in_class => out.push(esc),
                Some(next) => {
                    out.push('\\');
                    out.push(next);
                }
                None => out.push('\\'),
            }
        } else if ch == '[' && !in_class {
            in_class = true;
            out.push(ch);
        } else if ch == ']' && in_class {
            in_class = false;
            out.push(ch);
        } else if matches!(ch, '(' | ')' | '{' | '}' | '+' | '?' | '|') && !in_class {
            out.push('\\');
            out.push(ch);
        } else {
            out.push(ch);
        }
    }
    out
}

fn parse_sed_script(script: &str, extended: bool) -> Result<Vec<SedRule>, String> {
    let mut rules = Vec::new();
    // Split on ';' only outside s/// expressions? Simple approach: iterate char-by-char
    // or parse commands sequentially, consuming optional ';' separators between rules.
    let mut rem = script.trim();
    while !rem.is_empty() {
        rem = rem.trim_start_matches([';', ' ', '\t', '\r', '\n']);
        if rem.is_empty() {
            break;
        }
        let (addr, cmd_rest) = parse_sed_addr_prefix(rem)?;
        let Some(first) = cmd_rest.chars().next() else {
            return Err("sed: missing command after address".to_string());
        };
        match first {
            'p' => {
                rules.push(SedRule {
                    addr,
                    action: SedAction::Print,
                });
                rem = &cmd_rest[1..];
            }
            'd' => {
                rules.push(SedRule {
                    addr,
                    action: SedAction::Delete,
                });
                rem = &cmd_rest[1..];
            }
            's' => {
                let after_s = &cmd_rest[1..];
                let delim = after_s
                    .chars()
                    .next()
                    .ok_or("sed: missing delimiter after 's'")?;
                let after_d1 = &after_s[delim.len_utf8()..];
                let (pat, after_pat) = parse_delimited_part(after_d1, delim)?;
                let (repl, after_repl) = parse_delimited_part(after_pat, delim)?;
                let flag_end = after_repl
                    .find(|c: char| !c.is_ascii_alphabetic())
                    .unwrap_or(after_repl.len());
                let flags = &after_repl[..flag_end];
                let mut global = false;
                let mut case_insensitive = false;
                let mut print_on_match = false;
                for f in flags.chars() {
                    match f {
                        'g' => global = true,
                        'i' | 'I' => case_insensitive = true,
                        'p' => print_on_match = true,
                        other => return Err(format!("sed: unsupported s-flag '{other}'")),
                    }
                }
                let regex_pat = if extended {
                    pat.clone()
                } else {
                    bre_to_ere_parens(&pat)
                };
                let matcher = RegexMatcherBuilder::new()
                    .case_insensitive(case_insensitive)
                    .build(&regex_pat)
                    .map_err(|e| format!("sed: invalid pattern '{pat}': {e}"))?;
                rules.push(SedRule {
                    addr,
                    action: SedAction::Sub {
                        matcher,
                        repl,
                        global,
                        print_on_match,
                    },
                });
                rem = &after_repl[flag_end..];
            }
            other => return Err(format!("sed: unsupported command '{other}'")),
        }
    }
    Ok(rules)
}

fn expand_sed_replacement(repl: &str, bytes: &[u8], caps: &impl Captures) -> String {
    let mut out = String::with_capacity(repl.len());
    let mut chars = repl.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '&' {
            if let Some(m) = caps.get(0) {
                out.push_str(&String::from_utf8_lossy(&bytes[m.start()..m.end()]));
            }
        } else if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('&') => out.push('&'),
                Some('\\') => out.push('\\'),
                Some(d) if d.is_ascii_digit() => {
                    let idx = (d as u8 - b'0') as usize;
                    if let Some(m) = caps.get(idx) {
                        out.push_str(&String::from_utf8_lossy(&bytes[m.start()..m.end()]));
                    }
                }
                Some(other) => out.push(other),
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn apply_sed_sub(
    line: &str,
    matcher: &grep_regex::RegexMatcher,
    repl: &str,
    global: bool,
) -> (String, bool) {
    let Ok(mut caps) = matcher.new_captures() else {
        return (line.to_string(), false);
    };
    let mut out = Vec::with_capacity(line.len());
    let mut last_end = 0usize;
    let mut matched = false;
    let bytes = line.as_bytes();

    let _ = matcher.captures_iter(bytes, &mut caps, |c| {
        let Some(full) = c.get(0) else {
            return false;
        };
        if full.start() < last_end || full.end() > bytes.len() {
            return false;
        }
        matched = true;
        out.extend_from_slice(&bytes[last_end..full.start()]);
        out.extend_from_slice(expand_sed_replacement(repl, bytes, c).as_bytes());
        last_end = full.end();
        global
    });

    if !matched {
        return (line.to_string(), false);
    }
    out.extend_from_slice(&bytes[last_end..]);
    (String::from_utf8_lossy(&out).into_owned(), true)
}

fn run_sed_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdin: ShellPipeReader,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let mut suppress_default = false;
    let mut extended = false;
    let mut in_place: Option<String> = None;
    let mut scripts = Vec::new();
    let mut files = Vec::new();
    let mut after_dashdash = false;
    let mut i = 0;

    while i < args.len() {
        let arg = &args[i];
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            i += 1;
            continue;
        }
        if !after_dashdash {
            match arg.as_str() {
                "-n" | "--quiet" | "--silent" => suppress_default = true,
                "-E" | "-r" => extended = true,
                "-i" | "--in-place" => in_place = Some(String::new()),
                s if s.starts_with("--in-place=") => in_place = Some(s[11..].to_string()),
                s if s.starts_with("-i") && s.len() > 2 => in_place = Some(s[2..].to_string()),
                "-e" => {
                    i += 1;
                    let Some(s) = args.get(i) else {
                        let _ = stderr.write_line("sed: -e requires an expression");
                        return 2;
                    };
                    scripts.push(s.clone());
                }
                s if s.starts_with('-') && s.len() > 1 => {
                    let _ = stderr.write_line(&format!("sed: unsupported flag '{s}'"));
                    return 2;
                }
                _ => {
                    if scripts.is_empty() {
                        scripts.push(arg.clone());
                    } else {
                        files.push(arg.clone());
                    }
                }
            }
        } else if scripts.is_empty() {
            scripts.push(arg.clone());
        } else {
            files.push(arg.clone());
        }
        i += 1;
    }

    if scripts.is_empty() {
        let _ = stderr.write_line("sed: missing script");
        return 2;
    }

    let mut rules = Vec::new();
    for sc in &scripts {
        match parse_sed_script(sc, extended) {
            Ok(mut r) => rules.append(&mut r),
            Err(e) => {
                let _ = stderr.write_line(&e);
                return 2;
            }
        }
    }

    let apply_lines = |lines: Vec<String>| -> String {
        let total = lines.len();
        let mut out = String::new();
        for (idx, raw_line) in lines.into_iter().enumerate() {
            let lnum = idx + 1;
            let mut line = raw_line;
            let mut deleted = false;
            for rule in &rules {
                if !rule.addr.matches(lnum, total, &line) {
                    continue;
                }
                match &rule.action {
                    SedAction::Print => {
                        out.push_str(&line);
                        out.push('\n');
                    }
                    SedAction::Delete => {
                        deleted = true;
                        break;
                    }
                    SedAction::Sub { matcher, repl, global, print_on_match } => {
                        let (new_line, changed) = apply_sed_sub(&line, matcher, repl, *global);
                        line = new_line;
                        if changed && *print_on_match {
                            out.push_str(&line);
                            out.push('\n');
                        }
                    }
                }
            }
            if !deleted && !suppress_default {
                out.push_str(&line);
                out.push('\n');
            }
        }
        out
    };

    if let Some(backup_ext) = in_place {
        if files.is_empty() {
            let _ = stderr.write_line("sed: -i requires at least one file");
            return 2;
        }
        let mut code = 0;
        for f in &files {
            let clean = match ctx.resolve_path(cwd, f, PathAccess::Write) {
                Ok(c) => c,
                Err(msg) => {
                    let _ = stderr.write_line(&msg);
                    code = 1;
                    continue;
                }
            };
            match fs::read_to_string(&clean) {
                Ok(raw) => {
                    if !backup_ext.is_empty() {
                        let mut bak_os = clean.as_os_str().to_os_string();
                        bak_os.push(&backup_ext);
                        let bak_cand = PathBuf::from(bak_os);
                        let bak_path = match ctx.root {
                            Some(ref r) => match check_path_within_root_access(r, &bak_cand, PathAccess::Write) {
                                Ok(b) => b,
                                Err(msg) => {
                                    let _ = stderr.write_line(&msg);
                                    code = 1;
                                    continue;
                                }
                            },
                            None => bak_cand,
                        };
                        if let Err(e) = fs::write(&bak_path, raw.as_bytes()) {
                            let _ = stderr.write_line(&format!("sed: {f}{backup_ext}: {e}"));
                            code = 2;
                            continue;
                        }
                        workspace_cache::global().invalidate_file_mutation(&bak_path, true);
                    }
                    let lines: Vec<String> = raw.lines().map(|l| l.to_string()).collect();
                    let updated = apply_lines(lines);
                    if let Err(e) = fs::write(&clean, updated.as_bytes()) {
                        let _ = stderr.write_line(&format!("sed: {f}: {e}"));
                        code = 2;
                    } else {
                        workspace_cache::global().invalidate_file_mutation(&clean, false);
                    }
                }
                Err(e) => {
                    let _ = stderr.write_line(&format!("sed: {f}: {e}"));
                    code = 2;
                }
            }
        }
        return code;
    }

    let lines = match read_text_inputs(&files, cwd, ctx, &stdin, "sed", stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let out = apply_lines(lines);
    if !out.is_empty() {
        let _ = stdout.write_all(out.as_bytes());
    }
    0
}

// ============================================================================
// Built-in: `diff` (Myers linear-space unified diff)
// ============================================================================

struct DiffCommand {
    ctx: ExecCtx,
}

impl ShellCommand for DiffCommand {
    fn execute(&self, context: ShellCommandContext) -> LocalBoxFuture<'static, ExecuteResult> {
        self.ctx.stats.used_builtin.store(true, Ordering::Relaxed);
        let ctx = self.ctx.clone();
        async move {
            let args = arg_strings(&context.args);
            let cwd = context.state.cwd().clone();
            let mut stdout = context.stdout;
            let mut stderr = context.stderr;
            let code = tokio::task::spawn_blocking(move || {
                run_diff_sync(&args, &cwd, &ctx, &mut stdout, &mut stderr)
            })
            .await
            .unwrap_or(2);
            ExecuteResult::from_exit_code(code)
        }
        .boxed_local()
    }
}

fn format_unified_hunks(a: &[String], b: &[String], ops: &[DiffOp], ctx: usize) -> String {
    let ctx = ctx.min(100_000);
    let change_indices: Vec<usize> = ops
        .iter()
        .enumerate()
        .filter_map(|(idx, op)| (!matches!(op, DiffOp::Equal(_, _))).then_some(idx))
        .collect();
    if change_indices.is_empty() {
        return String::new();
    }

    let mut groups: Vec<(usize, usize)> = Vec::new();
    for idx in change_indices {
        let start = idx.saturating_sub(ctx);
        let end = idx.saturating_add(ctx).saturating_add(1).min(ops.len());
        if let Some(last) = groups.last_mut() {
            if start <= last.1 {
                last.1 = end;
                continue;
            }
        }
        groups.push((start, end));
    }

    let mut out = String::new();
    for (g_start, g_end) in groups {
        let mut a_before = 0usize;
        let mut b_before = 0usize;
        for op in &ops[..g_start] {
            match *op {
                DiffOp::Equal(_, _) => {
                    a_before += 1;
                    b_before += 1;
                }
                DiffOp::Delete(_) => a_before += 1,
                DiffOp::Insert(_) => b_before += 1,
            }
        }

        let slice = &ops[g_start..g_end];
        let mut a_start = None;
        let mut b_start = None;
        let mut a_count = 0usize;
        let mut b_count = 0usize;
        for op in slice {
            match *op {
                DiffOp::Equal(ai, bi) => {
                    if a_start.is_none() {
                        a_start = Some(ai + 1);
                    }
                    if b_start.is_none() {
                        b_start = Some(bi + 1);
                    }
                    a_count += 1;
                    b_count += 1;
                }
                DiffOp::Delete(ai) => {
                    if a_start.is_none() {
                        a_start = Some(ai + 1);
                    }
                    a_count += 1;
                }
                DiffOp::Insert(bi) => {
                    if b_start.is_none() {
                        b_start = Some(bi + 1);
                    }
                    b_count += 1;
                }
            }
        }
        let sa = if a_count == 0 {
            a_before
        } else {
            a_start.unwrap_or(a_before + 1)
        };
        let sb = if b_count == 0 {
            b_before
        } else {
            b_start.unwrap_or(b_before + 1)
        };
        out.push_str(&format!("@@ -{sa},{a_count} +{sb},{b_count} @@\n"));
        for op in slice {
            match *op {
                DiffOp::Equal(ai, _) => out.push_str(&format!(" {}\n", a[ai])),
                DiffOp::Delete(ai) => out.push_str(&format!("-{}\n", a[ai])),
                DiffOp::Insert(bi) => out.push_str(&format!("+{}\n", b[bi])),
            }
        }
    }
    out
}

fn run_diff_sync(
    args: &[String],
    cwd: &Path,
    ctx: &ExecCtx,
    stdout: &mut ShellPipeWriter,
    stderr: &mut ShellPipeWriter,
) -> i32 {
    let mut context_lines = 3usize;
    let mut brief = false;
    let mut ignore_case = false;
    let mut ignore_ws = false;
    let mut files = Vec::new();
    let mut after_dashdash = false;
    let mut i = 0;

    while i < args.len() {
        let arg = &args[i];
        if !after_dashdash && arg == "--" {
            after_dashdash = true;
            i += 1;
            continue;
        }
        if !after_dashdash {
            match arg.as_str() {
                "-u" | "--unified" | "-N" => {}
                "-q" | "--brief" => brief = true,
                "-i" => ignore_case = true,
                "-b" | "-w" => ignore_ws = true,
                "-U" => {
                    i += 1;
                    let Some(v) = args.get(i) else {
                        let _ = stderr.write_line("diff: -U requires a number");
                        return 2;
                    };
                    match v.parse::<usize>() {
                        Ok(n) => context_lines = n,
                        Err(_) => {
                            let _ = stderr.write_line(&format!("diff: invalid context '{v}'"));
                            return 2;
                        }
                    }
                }
                s if s.starts_with("-U") && s.len() > 2 => match s[2..].parse::<usize>() {
                    Ok(n) => context_lines = n,
                    Err(_) => {
                        let _ = stderr.write_line(&format!("diff: invalid context '{s}'"));
                        return 2;
                    }
                },
                s if s.starts_with('-') && s.len() > 1 => {
                    let _ = stderr.write_line(&format!("diff: unsupported flag '{s}'"));
                    return 2;
                }
                _ => files.push(arg.clone()),
            }
        } else {
            files.push(arg.clone());
        }
        i += 1;
    }

    if files.len() != 2 {
        let _ = stderr.write_line("diff: expected 2 file arguments (usage: diff [-u] <file1> <file2>)");
        return 2;
    }

    let read_lines = |p: &str, stderr: &mut ShellPipeWriter| -> Result<Vec<String>, i32> {
        let full = match ctx.resolve_path(cwd, p, PathAccess::Read) {
            Ok(resolved) => resolved,
            Err(msg) => {
                let _ = stderr.write_line(&msg);
                return Err(1);
            }
        };
        match workspace_cache::global().read_file_verified(&full) {
            Ok(b) => Ok(String::from_utf8_lossy(&b).lines().map(|l| l.to_string()).collect()),
            Err(e) => {
                let _ = stderr.write_line(&format!("diff: {p}: {e}"));
                Err(2)
            }
        }
    };

    let a_lines = match read_lines(&files[0], stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };
    let b_lines = match read_lines(&files[1], stderr) {
        Ok(l) => l,
        Err(c) => return c,
    };

    let ops = diff::compute_diff_ops(&a_lines, &b_lines, ignore_case, ignore_ws);
    let differs = ops.iter().any(|op| !matches!(op, DiffOp::Equal(_, _)));
    if !differs {
        return 0;
    }

    if brief {
        let _ = stdout.write_line(&format!("Files {} and {} differ", files[0], files[1]));
        return 1;
    }

    let mut out = format!("--- {}\n+++ {}\n", files[0], files[1]);
    out.push_str(&format_unified_hunks(&a_lines, &b_lines, &ops, context_lines));
    let _ = stdout.write_all(out.as_bytes());
    1
}

fn run_with_captured_pipes<F>(f: F) -> (i32, String, String)
where
    F: FnOnce(ShellPipeReader, &mut ShellPipeWriter, &mut ShellPipeWriter) -> i32,
{
    let stdin = match File::open("NUL") {
        Ok(f) => ShellPipeReader::from_std(f),
        Err(_) => {
            let (r, w) = pipe();
            drop(w);
            r
        }
    };
    let (out_r, mut out_w) = pipe();
    let (err_r, mut err_w) = pipe();

    std::thread::scope(|s| {
        let t_out = s.spawn(move || {
            let mut v = Vec::new();
            let _ = out_r.pipe_to(&mut v);
            v
        });
        let t_err = s.spawn(move || {
            let mut v = Vec::new();
            let _ = err_r.pipe_to(&mut v);
            v
        });
        let code = f(stdin, &mut out_w, &mut err_w);
        drop(out_w);
        drop(err_w);
        let out_bytes = t_out.join().unwrap_or_default();
        let err_bytes = t_err.join().unwrap_or_default();
        (
            code,
            runner_win::decode_win_bytes(&out_bytes),
            runner_win::decode_win_bytes(&err_bytes),
        )
    })
}

/// Shared subcommand dispatcher for `xargs`, `env`, and `find -exec` (direct zero-injection fast path).
pub(crate) fn dispatch_subcommand(
    cmd_name: &str,
    args: &[String],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    ctx: &ExecCtx,
) -> (i32, String, String, bool) {
    let lower = cmd_name.to_ascii_lowercase();
    match lower.as_str() {
        "echo" => {
            let mut s = args.join(" ");
            s.push('\n');
            return (0, s, String::new(), false);
        }
        "true" | ":" => return (0, String::new(), String::new(), false),
        "false" => return (1, String::new(), String::new(), false),
        "pwd" => {
            return (0, format!("{}\n", cwd.display()), String::new(), false);
        }
        "wc" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                run_wc_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "rg" | "grep" => {
            let is_rg = lower == "rg";
            let (c, o, e) = run_with_captured_pipes(|mut stdin, _stdout, _stderr| {
                match run_search_sync(is_rg, args, cwd, false, &mut stdin, ctx) {
                    Ok((code, out, err)) => {
                        if !out.is_empty() {
                            let _ = _stdout.write_all(out.as_bytes());
                        }
                        if !err.is_empty() {
                            let _ = _stderr.write_all(err.as_bytes());
                        }
                        code
                    }
                    Err((code, err)) => {
                        let _ = _stderr.write_line(&err);
                        code
                    }
                }
            });
            return (c, o, e, false);
        }
        "fd" => {
            return match run_fd_sync(args, cwd, ctx) {
                Ok((code, out)) => (code, out, String::new(), false),
                Err(e) => (
                    if e.starts_with("[blocked by --root") { 1 } else { 2 },
                    String::new(),
                    format!("fd: {e}\n"),
                    false,
                ),
            };
        }
        "ls" => {
            return match run_ls_sync(args, cwd, ctx) {
                Ok((code, out, err)) => (code, out, err, false),
                Err(e) => (
                    if e.starts_with("[blocked by --root") { 1 } else { 2 },
                    String::new(),
                    format!("ls: {e}\n"),
                    false,
                ),
            };
        }
        "cat" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                run_cat_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "head" | "tail" => {
            let is_head = lower == "head";
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                run_head_or_tail_sync(is_head, args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "sort" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                run_sort_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "uniq" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                run_uniq_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "sed" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                run_sed_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "diff" => {
            let (c, o, e) = run_with_captured_pipes(|_stdin, stdout, stderr| {
                run_diff_sync(args, cwd, ctx, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "mkdir" => {
            let (c, o, e) = run_mkdir_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "rm" => {
            let (c, o, e) = run_rm_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "cp" => {
            let (c, o, e) = run_cp_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "mv" => {
            let (c, o, e) = run_mv_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "outline" => {
            let (c, o, e) = crate::builtins_code::run_outline_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "slice" => {
            let (c, o, e) = crate::builtins_code::run_slice_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "jq" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_code::run_jq_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "cut" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_cut_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "tr" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_tr_sync(args, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "tee" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_tee_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "nl" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_nl_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "stat" => {
            let (c, o, e) = crate::builtins_text::run_stat_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "du" => {
            let (c, o, e) = crate::builtins_text::run_du_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "basename" => {
            let (c, o, e) = crate::builtins_text::run_path_util_sync(PathUtilKind::Basename, args, cwd, ctx);
            return (c, o, e, false);
        }
        "dirname" => {
            let (c, o, e) = crate::builtins_text::run_path_util_sync(PathUtilKind::Dirname, args, cwd, ctx);
            return (c, o, e, false);
        }
        "realpath" => {
            let (c, o, e) = crate::builtins_text::run_path_util_sync(PathUtilKind::Realpath, args, cwd, ctx);
            return (c, o, e, false);
        }
        "touch" => {
            let (c, o, e) = crate::builtins_text::run_touch_sync(args, cwd, ctx);
            return (c, o, e, false);
        }
        "printf" => {
            let (c, o, e) = crate::builtins_text::run_printf_sync(args);
            return (c, o, e, false);
        }
        "which" => {
            let (c, o, e) = crate::builtins_text::run_which_sync(args, cwd, env);
            return (c, o, e, false);
        }
        "fold" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_fold_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "compact" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_compact_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "awk" => {
            let (c, o, e) = run_with_captured_pipes(|stdin, stdout, stderr| {
                crate::builtins_text::run_awk_sync(args, cwd, ctx, stdin, stdout, stderr)
            });
            return (c, o, e, false);
        }
        "env" => {
            let (c, o, e) = run_with_captured_pipes(|_stdin, stdout, stderr| {
                crate::builtins_text::run_env_sync(args, cwd, env, ctx, stdout, stderr)
            });
            return (c, o, e, false);
        }
        _ => {}
    }

    let exe = match runner_win::resolve_executable(OsStr::new(cmd_name), cwd, env) {
        Ok(p) => p,
        Err(msg) => {
            return (
                if msg.contains("command not found") { 127 } else { 1 },
                String::new(),
                format!("{msg}\n"),
                true,
            )
        }
    };
    let os_args: Vec<OsString> = args.iter().map(OsString::from).collect();
    match runner_win::run_external::<std::io::Empty>(
        &exe,
        &os_args,
        cwd,
        env,
        None,
        None,
        &ctx.stats.abort_flag,
        ctx.abort_event.as_deref(),
    ) {
        Ok(ext) => (
            ext.exit_code,
            runner_win::decode_win_bytes(&ext.stdout),
            runner_win::decode_win_bytes(&ext.stderr),
            true,
        ),
        Err(msg) => (1, String::new(), format!("{msg}\n"), true),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preprocess_double_quoted_spaces_and_special_dirs() {
        assert_eq!(
            preprocess_command(r#"ls "C:\Profiles\Jane Doe\.cargo\bin\fastsh.exe""#),
            r#"ls "C:/Profiles/Jane Doe/.cargo/bin/fastsh.exe""#
        );
        assert_eq!(
            preprocess_command(r#"cat "C:\Program Files (x86)\Foo\$bar\baz.txt""#),
            r#"cat "C:/Program Files (x86)/Foo/$bar/baz.txt""#
        );
    }

    #[test]
    fn preprocess_preserves_flags_and_quotes() {
        assert_eq!(preprocess_command("cmd /c echo ok"), "cmd /c echo ok");
        assert_eq!(
            preprocess_command("/f/work/repos/fastsh"),
            "F:/work/repos/fastsh"
        );
        assert_eq!(
            preprocess_command(r#"echo "it's F:\a\b""#),
            r#"echo "it's F:/a/b""#
        );
        assert_eq!(
            preprocess_command(r#"echo 'C:\keep\single\quotes'"#),
            r#"echo 'C:\keep\single\quotes'"#
        );
    }

    #[test]
    fn root_fence_allows_inside_and_blocks_escapes() {
        let base = std::env::temp_dir().join(format!("fastsh_root_unit_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let root = base.join("repo");
        let sibling = base.join("repo2");
        fs::create_dir_all(root.join("sub")).unwrap();
        fs::create_dir_all(&sibling).unwrap();

        let clean_root = canonicalize_clean(&root).unwrap();
        assert!(check_path_within_root(&clean_root, &clean_root.join("sub\\new.txt")).is_ok());
        assert!(check_path_within_root(&clean_root, &clean_root.join("sub\\..\\ok.txt")).is_ok());
        assert!(check_path_within_root(&clean_root, &clean_root.join("..\\repo2\\secret.txt")).is_err());
        assert!(check_path_within_root(&clean_root, &sibling).is_err());

        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn root_fence_blocks_mutating_builtins_and_cwd_escape() {
        let base = std::env::temp_dir().join(format!("fastsh_root_async_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let root = base.join("sandbox");
        let outside = base.join("outside");
        fs::create_dir_all(&root).unwrap();
        fs::create_dir_all(&outside).unwrap();

        let out_cwd = run_command_with_root("pwd", Some(&outside.to_string_lossy()), None, Some(&root))
            .await
            .unwrap();
        assert_eq!(out_cwd.exit_code, 1);
        assert!(out_cwd.stderr.contains("blocked by --root"));

        let out_mkdir = run_command_with_root("mkdir ../escape_dir", None, None, Some(&root))
            .await
            .unwrap();
        assert_eq!(out_mkdir.exit_code, 1);
        assert!(out_mkdir.stderr.contains("blocked by --root"));
        assert!(!base.join("escape_dir").exists());

        let out_cd = run_command_with_root("cd .. && pwd", None, None, Some(&root))
            .await
            .unwrap();
        assert_eq!(out_cd.exit_code, 1);
        assert!(out_cd.stderr.contains("blocked by --root"));

        let out_fetch = run_command_with_root(
            "fetch https://example.com -o ../escaped.bin",
            None,
            None,
            Some(&root),
        )
        .await
        .unwrap();
        assert_eq!(out_fetch.exit_code, 1);
        assert!(out_fetch.stderr.contains("blocked by --root"));

        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn glue_builtins_sort_uniq_sed_diff_work() {
        let base = std::env::temp_dir().join(format!("fastsh_glue_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        fs::write(base.join("nums.txt"), "10\n2\n1\n2\n").unwrap();
        let res_sort = run_command(
            "cat nums.txt | sort -rn -u",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res_sort.exit_code, 0);
        assert_eq!(res_sort.stdout.lines().collect::<Vec<_>>(), vec!["10", "2", "1"]);

        fs::write(base.join("dups.txt"), "a\na\nb\nc\nc\n").unwrap();
        let res_uniq = run_command(
            "cat dups.txt | uniq -d",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res_uniq.stdout.trim(), "a\nc");

        fs::write(base.join("lines.txt"), "one\ntwo\nthree\nfour\n").unwrap();
        let res_sed1 = run_command(
            "cat lines.txt | sed -n '2,3p'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res_sed1.stdout.trim(), "two\nthree");

        fs::write(base.join("foo.txt"), "foo 123\nfoo 456\n").unwrap();
        let res_sed2 = run_command(
            "cat foo.txt | sed 's|foo \\([0-9]*\\)|bar:\\1|g'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res_sed2.stdout.trim(), "bar:123\nbar:456");

        let res_sed2_ext = run_command(
            "cat foo.txt | sed -E 's|foo ([0-9]*)|baz:\\1|g'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res_sed2_ext.stdout.trim(), "baz:123\nbaz:456");

        fs::write(base.join("del.txt"), "keep\ndrop\nkeep2\n").unwrap();
        let res_sed3 = run_command(
            "cat del.txt | sed '2d'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res_sed3.stdout.trim(), "keep\nkeep2");

        fs::write(base.join("a.txt"), "alpha\nbeta\ngamma\n").unwrap();
        fs::write(base.join("b.txt"), "alpha\nBETA2\ngamma\n").unwrap();
        let res_diff_same = run_command("diff -u a.txt a.txt", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(res_diff_same.exit_code, 0);
        assert!(res_diff_same.stdout.is_empty());

        let res_diff_chg = run_command("diff -u a.txt b.txt", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(res_diff_chg.exit_code, 1);
        assert!(res_diff_chg.stdout.contains("-beta"));
        assert!(res_diff_chg.stdout.contains("+BETA2"));

        let res_diff_miss = run_command("diff a.txt missing.txt", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(res_diff_miss.exit_code, 2);

        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn piped_rg_counts_gitignore_without_git_and_devnull_work() {
        let base = std::env::temp_dir().join(format!("fastsh_v2_rg_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("src")).unwrap();
        fs::create_dir_all(base.join("ignored_dir")).unwrap();
        fs::write(base.join(".gitignore"), "ignored_dir/\n").unwrap();
        fs::write(base.join("src/a.rs"), "pub fn alpha() {}\nfn beta() {}\n").unwrap();
        fs::write(base.join("ignored_dir/b.rs"), "pub fn alpha() {}\n").unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        // Piped rg without -n previously returned empty exit 1 due to line_number(false) panic guard
        let piped = run_command("cat src/a.rs | rg alpha", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(piped.exit_code, 0);
        assert_eq!(piped.stdout.trim(), "pub fn alpha() {}");

        // rg -N in files works too
        let no_lnum = run_command("rg -N beta src/a.rs", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(no_lnum.exit_code, 0);
        assert_eq!(no_lnum.stdout.trim(), "fn beta() {}");

        // rg -o returns only matching text
        let only = run_command("rg -o \"fn [a-z]+\" src/a.rs", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(only.exit_code, 0);
        assert!(only.stdout.contains("fn alpha"));
        assert!(!only.stdout.contains("()"));

        // rg --counts scans once for multiple patterns and honors .gitignore without .git
        let counts = run_command("rg --counts -F -e \"fn alpha\" -e \"fn beta\" .", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(counts.exit_code, 0);
        assert!(counts.stdout.contains("fn alpha\t1"));
        assert!(counts.stdout.contains("fn beta\t1"));

        // fd honors .gitignore even without .git
        let fd_res = run_command("fd -t f .", Some(&cwd_str), None)
            .await
            .unwrap();
        assert!(fd_res.stdout.contains("src/a.rs"));
        assert!(!fd_res.stdout.contains("ignored_dir/b.rs"));

        // /dev/null normalization
        let null_res = run_command("echo secret > /dev/null && echo ok", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(null_res.exit_code, 0);
        assert_eq!(null_res.stdout.trim(), "ok");

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn new_builtins_cut_tr_xargs_awk_jq_outline_slice_sed_sort_work() {
        let base = std::env::temp_dir().join(format!("fastsh_v2_bi_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        fs::write(
            base.join("app.log"),
            "ip=1.1.1.1 status=500 path=/a\nip=2.2.2.2 status=200 path=/b\nip=1.1.1.1 status=500 path=/a\n",
        )
        .unwrap();
        fs::write(
            base.join("data.json"),
            r#"[{"name":"a","n":10},{"name":"b","n":50}]"#,
        )
        .unwrap();
        fs::write(
            base.join("code.rs"),
            "pub struct Foo {\n    x: i32,\n}\npub fn run_it() -> i32 {\n    42\n}\n",
        )
        .unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        let cut_tr = run_command("echo a:B:c | cut -d: -f2 | tr A-Z a-z", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(cut_tr.stdout.trim(), "b");

        let xargs_res = run_command("fd -e rs . | xargs wc -l", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(xargs_res.exit_code, 0);
        assert!(xargs_res.stdout.contains("code.rs"));

        let awk_res = run_command(
            "awk '/status=500/ { c[$1]++ } END { for (k in c) print k, c[k] }' app.log",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_res.exit_code, 0);
        assert!(awk_res.stdout.contains("ip=1.1.1.1 2"));

        let jq_res = run_command("jq -r '.[] | select(.n > 20) | .name' data.json", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(jq_res.stdout.trim(), "b");

        let out_res = run_command("outline code.rs", Some(&cwd_str), None).await.unwrap();
        assert!(out_res.stdout.contains("code.rs:1: pub struct Foo"));
        assert!(out_res.stdout.contains("code.rs:4: pub fn run_it() -> i32"));

        let slice_res = run_command("slice code.rs:4-6", Some(&cwd_str), None).await.unwrap();
        assert!(slice_res.stdout.contains("4: pub fn run_it() -> i32"));
        assert!(slice_res.stdout.contains("5:     42"));

        let sed_i = run_command("sed -i 's/42/99/' code.rs && cat code.rs", Some(&cwd_str), None)
            .await
            .unwrap();
        assert!(sed_i.stdout.contains("99"));

        let sort_k = run_command("printf 'b 2\\na 10\\n' | sort -k 2 -n", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(sort_k.stdout.lines().collect::<Vec<_>>(), vec!["b 2", "a 10"]);

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn batch_dag_after_and_fail_fast_work() {
        let jobs = vec![
            BatchJob {
                id: Some("step1".into()),
                cmd: "echo payload_42".into(),
                cwd: None,
                timeout_ms: None,
                after: vec![],
                after_any: vec![],
            },
            BatchJob {
                id: Some("step2".into()),
                cmd: "echo got_$OUT_step1".into(),
                cwd: None,
                timeout_ms: None,
                after: vec!["step1".into()],
                after_any: vec![],
            },
            BatchJob {
                id: Some("failer".into()),
                cmd: "false".into(),
                cwd: None,
                timeout_ms: None,
                after: vec![],
                after_any: vec![],
            },
            BatchJob {
                id: Some("skipped_dep".into()),
                cmd: "echo should_not_run".into(),
                cwd: None,
                timeout_ms: None,
                after: vec!["failer".into()],
                after_any: vec![],
            },
        ];
        let out = run_batch_with_opts(jobs, Some(4), None, false).await;
        assert_eq!(out.results[1].as_ref().unwrap().stdout.trim(), "got_payload_42");
        assert!(out.results[3].as_ref().unwrap_err().contains("skipped: dependency 'failer' failed"));
    }

    #[tokio::test]
    async fn awk_supports_c_style_for_and_nested_if_aggregation() {
        let base = std::env::temp_dir().join(format!("fastsh_v2_awk_for_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        fs::write(
            base.join("req.log"),
            "ts=1 status=500 ip=10.0.0.2 path=/checkout\n\
             ts=2 status=200 ip=10.0.0.1 path=/health\n\
             ts=3 ip=10.0.0.1 status=500 path=/orders\n\
             ts=4 path=/checkout status=500 ip=10.0.0.2\n",
        )
        .unwrap();
        let cwd_str = base.to_string_lossy().into_owned();
        let res = run_command(
            "awk '/status=500/ { t++; for (i=1; i<=NF; i++) { if ($i ~ /^ip=/) ips[substr($i,4)]++; else if ($i ~ /^path=/) paths[substr($i,6)]++ } } END { print \"total:\", t; for (k in ips) print \"ip\", k, ips[k]; for (k in paths) print \"path\", k, paths[k] }' req.log",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
        let lines: Vec<&str> = res.stdout.lines().collect();
        assert_eq!(
            lines,
            vec![
                "total: 3",
                "ip 10.0.0.1 1",
                "ip 10.0.0.2 2",
                "path /checkout 2",
                "path /orders 1",
            ]
        );

        let while_res = run_command(
            "awk 'BEGIN { i=0; while (i<5) { i++; if (i==2) continue; if (i==4) break; s+=i } print s }'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(while_res.exit_code, 0);
        assert_eq!(while_res.stdout.trim(), "4");

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn rg_supports_dash_big_i_no_filename() {
        let base = std::env::temp_dir().join(format!("fastsh_v2_rgi_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        fs::write(base.join("a.log"), "status=500 ip=1.1.1.1\nstatus=200 ok\n").unwrap();
        fs::write(base.join("b.log"), "status=500 ip=2.2.2.2\n").unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        let res = run_command("rg -I -N 'status=500' a.log b.log", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
        let lines: Vec<&str> = res.stdout.lines().collect();
        assert_eq!(lines, vec!["status=500 ip=1.1.1.1", "status=500 ip=2.2.2.2"]);

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn root_fence_blocks_reads_redirects_pwd_uppercase_and_symlinks() {
        let base = std::env::temp_dir().join(format!("fastsh_root_hardening_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let inside = base.join("inside");
        let outside = base.join("outside");
        fs::create_dir_all(inside.join("sub")).unwrap();
        fs::create_dir_all(&outside).unwrap();

        let secret = outside.join("secret.txt");
        fs::write(&secret, "top_secret_token\n{\"k\":1}\n").unwrap();
        fs::write(inside.join("local.txt"), "hello\n").unwrap();
        let cwd_str = inside.to_string_lossy().into_owned();

        // Read escapes across built-ins must fail
        for cmd in [
            "cat ../outside/secret.txt",
            "head ../outside/secret.txt",
            "rg top_secret ../outside",
            "jq . ../outside/secret.txt",
            "awk '{print}' ../outside/secret.txt",
            "outline ../outside",
            "slice ../outside/secret.txt:1-2",
            "stat ../outside/secret.txt",
            "du ../outside",
            "realpath ../outside/secret.txt",
        ] {
            let r = run_command_with_root(cmd, Some(&cwd_str), None, Some(&inside))
                .await
                .unwrap();
            assert_ne!(r.exit_code, 0, "expected blocked read for `{cmd}`");
            assert!(
                r.stderr.contains("[blocked by --root"),
                "expected --root msg for `{cmd}`, got: {}",
                r.stderr
            );
        }

        // Redirects, simulated cd+redirect, PWD=, and uppercase built-ins must be blocked
        for cmd in [
            "echo pwn > ../outside/pwn.txt",
            "cd .. && echo pwn > outside/pwn.txt",
            "cat < ../outside/secret.txt",
            "PWD=/c/Windows echo pwn",
            "export PWD=/c/Windows && echo pwn",
            "CAT ../outside/secret.txt",
            "RM ../outside/secret.txt",
        ] {
            let r = run_command_with_root(cmd, Some(&cwd_str), None, Some(&inside))
                .await
                .unwrap();
            assert_ne!(r.exit_code, 0, "expected blocked cmd `{cmd}`");
            assert!(
                r.stderr.contains("[blocked by --root"),
                "expected --root msg for `{cmd}`, got: {} (out: {})",
                r.stderr,
                r.stdout
            );
        }
        assert!(secret.is_file());
        assert!(!outside.join("pwn.txt").exists());

        // Symlink test (best-effort if Windows user has symlink privilege)
        #[cfg(windows)]
        {
            let link_path = inside.join("escape_link.txt");
            if std::os::windows::fs::symlink_file(&secret, &link_path).is_ok() {
                let r_read = run_command_with_root("cat escape_link.txt", Some(&cwd_str), None, Some(&inside))
                    .await
                    .unwrap();
                assert_ne!(r_read.exit_code, 0);
                assert!(r_read.stderr.contains("[blocked by --root"));

                let r_tail = run_command_with_root(
                    "cat nonexistent/../escape_link.txt",
                    Some(&cwd_str),
                    None,
                    Some(&inside),
                )
                .await
                .unwrap();
                assert_ne!(r_tail.exit_code, 0);
                assert!(r_tail.stderr.contains("[blocked by --root"));

                // rm unlinks symlink inside root without deleting outside target
                let r_rm = run_command_with_root("rm escape_link.txt", Some(&cwd_str), None, Some(&inside))
                    .await
                    .unwrap();
                assert_eq!(r_rm.exit_code, 0, "stderr: {}", r_rm.stderr);
                assert!(!link_path.exists());
                assert!(secret.is_file());
            }
        }

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn comprehensive_builtin_and_dag_regressions() {
        let base = std::env::temp_dir().join(format!("fastsh_v2_remed_reg_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("sub")).unwrap();
        let cwd_str = base.to_string_lossy().into_owned();

        // 1. rg -C 1, rg -o UTF-8, fd -0, diff 0-count hunks, sed -i.bak
        fs::write(base.join("ctx.txt"), "before\nhit_αβ\nafter\n").unwrap();
        let rg_c = run_command("rg -C 1 hit_ ctx.txt", Some(&cwd_str), None).await.unwrap();
        assert_eq!(rg_c.exit_code, 0);
        assert!(rg_c.stdout.contains("1-before"));
        assert!(rg_c.stdout.contains("2:hit_αβ"));
        assert!(rg_c.stdout.contains("3-after"));

        let rg_o = run_command("rg -o 'αβ' ctx.txt", Some(&cwd_str), None).await.unwrap();
        assert_eq!(rg_o.exit_code, 0);
        assert_eq!(rg_o.stdout.trim(), "2:αβ");

        let fd_0 = run_command("fd -t f -0 .", Some(&cwd_str), None).await.unwrap();
        assert_eq!(fd_0.exit_code, 0);
        assert!(fd_0.stdout.ends_with('\0'));

        fs::write(base.join("d1.txt"), "same\n").unwrap();
        fs::write(base.join("d2.txt"), "same\nextra\n").unwrap();
        let diff_res = run_command("diff -u d1.txt d2.txt", Some(&cwd_str), None).await.unwrap();
        assert_eq!(diff_res.exit_code, 1);
        assert!(diff_res.stdout.contains("+extra"));

        fs::write(base.join("utf.txt"), "héllo world\n").unwrap();
        let sed_i = run_command("sed -i.bak 's/héllo/hi/' utf.txt && cat utf.txt && cat utf.txt.bak", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(sed_i.exit_code, 0);
        assert!(sed_i.stdout.contains("hi world"));
        assert!(sed_i.stdout.contains("héllo world"));

        // 2. DAG validation + after_any under fail_fast=true
        let bad_dag = vec![BatchJob {
            id: Some("bad-id".into()),
            cmd: "echo hi".into(),
            cwd: None,
            timeout_ms: None,
            after: vec![],
            after_any: vec![],
        }];
        let bad_out = run_batch_with_opts(bad_dag, None, None, false).await;
        assert!(bad_out.results[0].is_err());

        let dup_dag = vec![
            BatchJob { id: Some("Foo".into()), cmd: "echo 1".into(), cwd: None, timeout_ms: None, after: vec![], after_any: vec![] },
            BatchJob { id: Some("foo".into()), cmd: "echo 2".into(), cwd: None, timeout_ms: None, after: vec![], after_any: vec![] },
        ];
        let dup_out = run_batch_with_opts(dup_dag, None, None, false).await;
        assert!(dup_out.results[0].is_err());

        let fail_fast_dag = vec![
            BatchJob { id: Some("bad".into()), cmd: "false".into(), cwd: None, timeout_ms: None, after: vec![], after_any: vec![] },
            BatchJob { id: Some("cleanup".into()), cmd: "echo cleaned_up".into(), cwd: None, timeout_ms: None, after: vec![], after_any: vec!["bad".into()] },
        ];
        let ff_out = run_batch_with_opts(fail_fast_dag, Some(2), None, true).await;
        assert_eq!(ff_out.results[1].as_ref().unwrap().stdout.trim(), "cleaned_up");

        // 3. awk multiline, END-only NR, exit runs END, $1=, gsub &, delete, printf %s literal
        let awk_multi = run_command(
            "printf 'a 1\nb 2\n' | awk '{\n  c[$1] += $2\n}\nEND {\n  delete c[\"a\"]\n  for (k in c) print k, c[k]\n}'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_multi.exit_code, 0, "stderr: {}", awk_multi.stderr);
        assert_eq!(awk_multi.stdout.trim(), "b 2");

        let awk_end = run_command("awk 'END { print NR }' d2.txt", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(awk_end.stdout.trim(), "2");

        let awk_exit = run_command(
            "awk 'BEGIN { exit 3 } END { print \"end_ran\" }'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_exit.exit_code, 3);
        assert_eq!(awk_exit.stdout.trim(), "end_ran");

        let awk_field_gsub = run_command(
            "printf 'foo bar\n' | awk '{ $1 = \"X\"; gsub(/bar/, \"[&]\"); printf \"%s:%s\\n\", $0, \"p\\\\nq\" }'",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(awk_field_gsub.exit_code, 0, "stderr: {}", awk_field_gsub.stderr);
        assert_eq!(awk_field_gsub.stdout.trim(), r"X [bar]:p\nq");

        // 4. POSIX fold vs compact
        let fold_res = run_command(
            "printf 'one two three\n' | fold -s -w 7",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(fold_res.stdout.lines().collect::<Vec<_>>(), vec!["one ", "two ", "three"]);

        let compact_res = run_command(
            "printf '   Compiling a v0.1.0\n   Compiling b v0.1.0\n   Compiling c v0.1.0\n   Compiling d v0.1.0\n   Compiling e v0.1.0\n' | compact",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert!(compact_res.stdout.contains("folded 5 build/compile"));

        // 5. xargs FIFO order, -r empty, -I{} line split
        let xargs_fifo = run_command(
            "printf '1 2 3 4\n' | xargs -P 2 -n 1 echo",
            Some(&cwd_str),
            None,
        )
        .await
        .unwrap();
        assert_eq!(xargs_fifo.stdout.lines().collect::<Vec<_>>(), vec!["1", "2", "3", "4"]);

        let xargs_r = run_command("printf '' | xargs -r echo nope", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(xargs_r.exit_code, 0);
        assert!(xargs_r.stdout.is_empty());

        let xargs_i = run_command("printf 'a b\nc d\n' | xargs -I{} echo [{}]", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(xargs_i.stdout.lines().collect::<Vec<_>>(), vec!["[a b]", "[c d]"]);

        // 6. du single file + -d 1, touch preserves content & rejects missing parent, env -u/VAR=VAL
        let du_file = run_command("du -d 1 d2.txt", Some(&cwd_str), None).await.unwrap();
        assert_eq!(du_file.exit_code, 0);
        assert!(du_file.stdout.contains("d2.txt"));

        let touch_res = run_command("touch d1.txt && cat d1.txt", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(touch_res.exit_code, 0);
        assert_eq!(touch_res.stdout.trim(), "same");

        let touch_missing_parent = run_command("touch missing_dir/file.txt", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_ne!(touch_missing_parent.exit_code, 0);

        let env_res = run_command("env DROPME=1 env -u DROPME KEEP=42 env", Some(&cwd_str), None)
            .await
            .unwrap();
        assert_eq!(env_res.exit_code, 0);
        assert!(!env_res.stdout.contains("DROPME="));
        assert!(env_res.stdout.contains("KEEP=42"));

        workspace_cache::global().unwatch_root(&base);
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn fetch_cli_flags_pipes_root_fence_and_sourceref_work() {
        use tokio::io::{AsyncReadExt, AsyncWriteExt};
        use tokio::net::TcpListener;

        let mut big_doc = String::from("# Loopback Paper\n\n## Intro\nLine 4 intro.\n\n");
        for i in 1..=260 {
            big_doc.push_str(&format!(
                "Line {i}: Detailed analysis of ReAdDirectoryChangesW and max_output_bytes in section {i} with padding text so doc clears 30KB easily.\n"
            ));
        }
        let body_arc = Arc::new(big_doc);
        assert!(body_arc.len() > 30_000);

        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let body_srv = body_arc.clone();
        let srv = tokio::spawn(async move {
            for _ in 0..8 {
                let Ok((mut sock, _)) = listener.accept().await else { break };
                let body = body_srv.clone();
                tokio::spawn(async move {
                    let mut buf = [0u8; 2048];
                    let _ = sock.read(&mut buf).await;
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: text/markdown; charset=utf-8\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        body.len(),
                        body
                    );
                    let _ = sock.write_all(resp.as_bytes()).await;
                });
            }
        });

        let root_dir = std::env::temp_dir().join(format!("fastsh-fetch-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root_dir);
        fs::create_dir_all(&root_dir).unwrap();
        let root_str = root_dir.to_string_lossy().to_string();
        let url = format!("http://127.0.0.1:{}/doc?test={}", addr.port(), std::process::id());

        // 1. Flag validation: -q must NOT alias --query; invalid --lines rejected
        let bad_q = run_command(&format!("fetch {url} -q foo"), Some(&root_str), None)
            .await
            .unwrap();
        assert_eq!(bad_q.exit_code, 2);
        assert!(bad_q.stderr.contains("unsupported flag '-q'"));

        let bad_lines = run_command(&format!("fetch {url} --lines 80-42"), Some(&root_str), None)
            .await
            .unwrap();
        assert_eq!(bad_lines.exit_code, 2);

        // 2. Standalone CLI fetch outputs FULL text (> 30KB, zero 24KB chop) AND attaches SourceRef
        let full = run_command_with_root(&format!("fetch {url} --fresh"), Some(&root_str), None, Some(&root_dir))
            .await
            .unwrap();
        assert_eq!(full.exit_code, 0, "stderr: {}", full.stderr);
        assert!(full.stdout.len() > 30_000, "unexpected chop: {}", full.stdout.len());
        assert!(full.stdout.contains("Line 260:"));
        let sr = full.source_ref.as_ref().expect("unpiped single fetch must attach SourceRef");
        let cache_txt = sr.cache_path.clone();

        // 3. Piped fetch sees ALL lines and does NOT attach SourceRef
        let piped = run_command_with_root(&format!("fetch {url} | wc -l"), Some(&root_str), None, Some(&root_dir))
            .await
            .unwrap();
        assert_eq!(piped.exit_code, 0, "stderr: {}", piped.stderr);
        assert!(piped.source_ref.is_none());
        let wc_lines: usize = piped.stdout.trim().parse().unwrap();
        assert!(wc_lines >= 260, "expected >= 260 lines, got {wc_lines}");

        // 4. Inside --root: --lines 42-80 and --query work while -o ../escape is blocked
        let sliced = run_command_with_root(
            &format!("fetch {url} --lines 42-80"),
            Some(&root_str),
            None,
            Some(&root_dir),
        )
        .await
        .unwrap();
        assert_eq!(sliced.exit_code, 0, "stderr: {}", sliced.stderr);
        assert!(sliced.stdout.contains("showing lines 42-80"));

        let queried = run_command_with_root(
            &format!("fetch {url} --query \"max_output_bytes section 10\""),
            Some(&root_str),
            None,
            Some(&root_dir),
        )
        .await
        .unwrap();
        assert_eq!(queried.exit_code, 0, "stderr: {}", queried.stderr);
        assert!(queried.stdout.contains("max_output_bytes"));

        let blocked = run_command_with_root(
            &format!("fetch {url} -o ../escaped.md"),
            Some(&root_str),
            None,
            Some(&root_dir),
        )
        .await
        .unwrap();
        assert_eq!(blocked.exit_code, 1);
        assert!(blocked.stderr.contains("[blocked by --root"));

        srv.abort();
        if let Some(p) = cache_txt {
            let _ = fs::remove_file(&p);
            if let Some(stem) = p.file_stem().and_then(|s| s.to_str()) {
                let _ = fs::remove_file(p.with_file_name(format!("{stem}.meta.json")));
            }
        }
        let _ = fs::remove_dir_all(&root_dir);
    }

    #[tokio::test]
    async fn rm_empty_dir_preprocess_sort_k_rg_smart_case_and_dag_file_under_root() {
        let base = std::env::temp_dir().join(format!("fastsh_issue6_suite_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("empty_d")).unwrap();
        fs::create_dir_all(base.join("keep_d")).unwrap();
        fs::write(base.join("data.txt"), "b 10\na 2\nc 20\n").unwrap();
        fs::write(base.join("src_text.txt"), "foo\nFoo\nBAR\n").unwrap();
        fs::write(base.join(".gitignore"), "ignored.log\n").unwrap();
        fs::write(base.join("ignored.log"), "secret\n").unwrap();
        let cwd = base.to_string_lossy().into_owned();

        // 1. rm rejects empty directory without -r/-d, succeeds with -d
        let rm_err = run_command("rm empty_d", Some(&cwd), None).await.unwrap();
        assert_ne!(rm_err.exit_code, 0);
        assert!(rm_err.stderr.to_ascii_lowercase().contains("is a directory"));
        assert!(base.join("empty_d").is_dir());

        let rm_d = run_command("rm -d keep_d", Some(&cwd), None).await.unwrap();
        assert_eq!(rm_d.exit_code, 0, "stderr: {}", rm_d.stderr);
        assert!(!base.join("keep_d").exists());

        // 2. preprocess_command preserves double-quoted regexes and trailing \\"
        assert_eq!(preprocess_command(r#"sed "/a/d" file.txt"#), r#"sed "/a/d" file.txt"#);
        assert_eq!(preprocess_command(r#"awk "/a/ {print}" file.txt"#), r#"awk "/a/ {print}" file.txt"#);
        assert_eq!(preprocess_command(r#"echo "foo\\" > /dev/null"#), r#"echo "foo\\" > NUL"#);
        assert_eq!(preprocess_command(r#"echo "foo\\"; ls /f/bar"#), r#"echo "foo\\"; ls F:/bar"#);
        let sed_out = run_command(r#"sed "/a/d" data.txt"#, Some(&cwd), None)
            .await
            .unwrap();
        assert_eq!(sed_out.exit_code, 0, "stderr: {}", sed_out.stderr);
        assert_eq!(sed_out.stdout.replace("\r\n", "\n"), "b 10\nc 20\n");

        // 3. sort -k 2n and -k 2,2nr
        let s_asc = run_command("sort -k 2n data.txt", Some(&cwd), None).await.unwrap();
        assert_eq!(s_asc.exit_code, 0);
        assert_eq!(s_asc.stdout.replace("\r\n", "\n"), "a 2\nb 10\nc 20\n");
        let s_desc = run_command("sort -k 2,2nr data.txt", Some(&cwd), None).await.unwrap();
        assert_eq!(s_desc.stdout.replace("\r\n", "\n"), "c 20\nb 10\na 2\n");

        // 4. rg --files hint & rg --counts -F -S smart-case
        let fd_res = run_command("fd", Some(&cwd), None).await.unwrap();
        assert!(
            fd_res.hint.as_deref().unwrap_or("").contains("-HI"),
            "fd hint: {:?}",
            fd_res.hint
        );
        let rg_files = run_command("rg --files", Some(&cwd), None).await.unwrap();
        assert!(
            rg_files.hint.as_deref().unwrap_or("").contains("--hidden --no-ignore"),
            "hint: {:?}",
            rg_files.hint
        );
        let rg_cnt_lc = run_command("rg --counts -F -S -e foo src_text.txt", Some(&cwd), None)
            .await
            .unwrap();
        assert!(rg_cnt_lc.stdout.contains("foo\t2"), "out: {}", rg_cnt_lc.stdout);
        let rg_cnt_mix = run_command("rg --counts -F -S -e foo -e BAR src_text.txt", Some(&cwd), None)
            .await
            .unwrap();
        assert!(rg_cnt_mix.stdout.contains("foo\t2"), "out: {}", rg_cnt_mix.stdout);
        assert!(rg_cnt_mix.stdout.contains("BAR\t1"), "out: {}", rg_cnt_mix.stdout);

        // 5. run_batch $FILE_<id> works for small (<=4KB) output under --root and cleans temp file afterwards
        let jobs = vec![
            BatchJob {
                id: Some("a".into()),
                cmd: "echo tiny_payload".into(),
                cwd: Some(cwd.clone()),
                timeout_ms: None,
                after: vec![],
                after_any: vec![],
            },
            BatchJob {
                id: Some("b".into()),
                cmd: r#"echo PATH="$FILE_a"; cat "$FILE_a""#.into(),
                cwd: Some(cwd.clone()),
                timeout_ms: None,
                after: vec!["a".into()],
                after_any: vec![],
            },
        ];
        let batch_res = run_batch_with_root(jobs, Some(2), Some(&base)).await;
        let b_out = batch_res.results[1].as_ref().unwrap();
        assert_eq!(b_out.exit_code, 0, "stderr: {}", b_out.stderr);
        assert!(b_out.stdout.contains("tiny_payload"), "stdout: {}", b_out.stdout);
        let file_line = b_out.stdout.lines().find(|l| l.starts_with("PATH=")).unwrap();
        let leaked_path = PathBuf::from(&file_line["PATH=".len()..]);
        assert!(
            !leaked_path.exists(),
            "batch temp file {} should have been cleaned up",
            leaked_path.display()
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn search_line_anchors_match_every_line_lf_and_crlf() {
        let base = std::env::temp_dir().join(format!("fastsh_anchor_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();
        fs::write(base.join("lf.txt"), "x total\nkeep\n").unwrap();
        fs::write(base.join("crlf.txt"), "x total\r\nkeep\r\n").unwrap();
        let cwd = base.to_string_lossy().into_owned();
        for file in ["lf.txt", "crlf.txt"] {
            for (cmd, want) in [
                ("grep 'total$'", "x total"),
                ("grep -v ' total$'", "keep"),
                ("grep '^keep'", "keep"),
                ("rg -N 'total$'", "x total"),
                ("cat FILE | grep -v ' total$'", "keep"),
            ] {
                let full_cmd = if cmd.contains("FILE") {
                    cmd.replace("FILE", file)
                } else {
                    format!("{cmd} {file}")
                };
                let out = run_command(&full_cmd, Some(&cwd), None).await.unwrap();
                assert_eq!(out.exit_code, 0, "{full_cmd}: {}", out.stderr);
                assert_eq!(out.stdout.trim_end(), want, "{full_cmd}: {}", out.stderr);
            }
        }
        let _ = fs::remove_dir_all(&base);
    }

    #[tokio::test]
    async fn lowercase_shell_vars_and_unset_work_on_windows() {
        for (cmd, want) in [
            ("d=build; echo rm -rf $d/x", "rm -rf build/x"),
            ("x=$(echo hi); echo $x", "hi"),
            ("a=1 && b=$a || b=2; echo $b", "1"),
            ("(n=sub; echo $n)", "sub"),
            ("v=1; unset v; echo [$v]", "[]"),
            ("v=1; unset -v v; echo [$v]", "[]"),
            ("k=v; v=1; unset $k; echo [$v]", "[]"),
            ("v=1; UNSET v; echo [$v]", "[]"),
            ("v=1; echo $(unset v; echo [$v])", "[]"),
        ] {
            let out = run_command(cmd, None, None).await.unwrap();
            assert_eq!(out.exit_code, 0, "{cmd}: {}", out.stderr);
            assert_eq!(out.stdout.trim_end(), want, "{cmd}: {}", out.stderr);
        }

        for cmd in ["path=src; echo $path", "pwd=C:/Windows; pwd"] {
            let out = run_command(cmd, None, None).await.unwrap();
            assert_eq!(out.exit_code, 1, "{cmd}: {}", out.stdout);
            assert!(out.stderr.contains("collides with"), "{cmd}: {}", out.stderr);
        }

        let sub = run_command("echo $(q=1; echo $q)", None, None).await.unwrap();
        assert_eq!(sub.exit_code, 1);
        assert!(sub.stderr.contains("inside $(...)"), "{}", sub.stderr);

        // Collision check also protects run_batch-injected $OUT_<id>
        let batch = run_batch(
            vec![
                BatchJob {
                    id: Some("a".into()),
                    cmd: "echo ok".into(),
                    cwd: None,
                    timeout_ms: None,
                    after: vec![],
                    after_any: vec![],
                },
                BatchJob {
                    id: Some("b".into()),
                    cmd: "out_a=bad; echo $out_a".into(),
                    cwd: None,
                    timeout_ms: None,
                    after: vec!["a".into()],
                    after_any: vec![],
                },
            ],
            Some(2),
        )
        .await;
        let b_res = batch.results[1].as_ref().unwrap();
        assert_eq!(b_res.exit_code, 1);
        assert!(b_res.stderr.contains("collides with"), "{}", b_res.stderr);
    }
}


