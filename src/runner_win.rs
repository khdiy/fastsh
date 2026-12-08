use std::borrow::Cow;
use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::ffi::{c_void, OsStr, OsString};
use std::hash::{Hash, Hasher};
use std::io::Read;
use std::os::windows::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use windows_sys::Win32::Foundation::{
    CloseHandle, GetLastError, SetHandleInformation, ERROR_MORE_DATA, HANDLE, HANDLE_FLAG_INHERIT,
    INVALID_HANDLE_VALUE, STILL_ACTIVE, WAIT_FAILED, WAIT_OBJECT_0,
};
use windows_sys::Win32::Security::SECURITY_ATTRIBUTES;
use windows_sys::Win32::Storage::FileSystem::{
    GetVolumeInformationW, GetVolumePathNameW, ReadFile, WriteFile,
};
use windows_sys::Win32::System::JobObjects::{
    AssignProcessToJobObject, CreateJobObjectW, JobObjectBasicProcessIdList,
    JobObjectExtendedLimitInformation, QueryInformationJobObject, SetInformationJobObject,
    TerminateJobObject, JOBOBJECT_BASIC_PROCESS_ID_LIST, JOBOBJECT_EXTENDED_LIMIT_INFORMATION,
    JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE,
};
use windows_sys::Win32::System::Pipes::CreatePipe;
use windows_sys::Win32::System::Threading::{
    CreateEventW, CreateProcessW, DeleteProcThreadAttributeList, GetExitCodeProcess,
    InitializeProcThreadAttributeList, OpenProcess, QueryFullProcessImageNameW, ResumeThread,
    SetEvent, TerminateProcess, UpdateProcThreadAttribute, WaitForMultipleObjects,
    WaitForSingleObject, CREATE_NO_WINDOW, CREATE_SUSPENDED, CREATE_UNICODE_ENVIRONMENT,
    EXTENDED_STARTUPINFO_PRESENT, INFINITE, LPPROC_THREAD_ATTRIBUTE_LIST, PROCESS_INFORMATION,
    PROCESS_QUERY_LIMITED_INFORMATION, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, STARTF_USESTDHANDLES,
    STARTUPINFOEXW, STARTUPINFOW,
};

const WAIT_TIMEOUT_WIN32: u32 = 0x0000_0102;

const ORPHAN_DRAIN_MS: u64 = 150;

/// Safe RAII wrapper around a Win32 `HANDLE`.
pub struct OwnedHandle(pub HANDLE);

unsafe impl Send for OwnedHandle {}
unsafe impl Sync for OwnedHandle {}

impl OwnedHandle {
    pub fn is_valid(&self) -> bool {
        !self.0.is_null() && self.0 != INVALID_HANDLE_VALUE
    }

    pub fn raw(&self) -> HANDLE {
        self.0
    }
}

impl Drop for OwnedHandle {
    fn drop(&mut self) {
        if self.is_valid() {
            unsafe {
                CloseHandle(self.0);
            }
            self.0 = null_mut();
        }
    }
}

/// Creates an unnamed manual-reset Win32 event object (initially nonsignaled).
pub fn create_manual_reset_event() -> Result<OwnedHandle, String> {
    let h = unsafe { CreateEventW(null(), 1, 0, null()) };
    if h.is_null() {
        return Err(format!("CreateEventW failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok(OwnedHandle(h))
}

/// Signals a Win32 event handle.
pub fn signal_event(handle: &OwnedHandle) {
    if handle.is_valid() {
        unsafe {
            SetEvent(handle.raw());
        }
    }
}

struct AttrListBuf {
    buf: Vec<usize>,
    _handles: Box<[HANDLE]>,
    initialized: bool,
}

impl AttrListBuf {
    fn new_with_handle_list(handles: &[HANDLE]) -> Result<Self, String> {
        let mut size: usize = 0;
        unsafe {
            InitializeProcThreadAttributeList(null_mut(), 1, 0, &mut size);
        }
        if size == 0 {
            return Err("InitializeProcThreadAttributeList returned size 0".to_string());
        }
        let words = size.div_ceil(std::mem::size_of::<usize>());
        let mut buf = vec![0usize; words];
        let ptr = buf.as_mut_ptr() as LPPROC_THREAD_ATTRIBUTE_LIST;
        let ok = unsafe { InitializeProcThreadAttributeList(ptr, 1, 0, &mut size) };
        if ok == 0 {
            return Err(format!(
                "InitializeProcThreadAttributeList failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }
        let owned_handles: Box<[HANDLE]> = handles.to_vec().into_boxed_slice();
        let handles_ptr = owned_handles.as_ptr() as *const c_void;
        let handles_bytes = std::mem::size_of_val(owned_handles.as_ref());
        let mut list = Self {
            buf,
            _handles: owned_handles,
            initialized: true,
        };
        let ok = unsafe {
            UpdateProcThreadAttribute(
                list.as_mut_ptr(),
                0,
                PROC_THREAD_ATTRIBUTE_HANDLE_LIST as usize,
                handles_ptr,
                handles_bytes,
                null_mut(),
                null(),
            )
        };
        if ok == 0 {
            return Err(format!(
                "UpdateProcThreadAttribute failed: OS error {}",
                unsafe { GetLastError() }
            ));
        }
        Ok(list)
    }

    fn as_mut_ptr(&mut self) -> LPPROC_THREAD_ATTRIBUTE_LIST {
        self.buf.as_mut_ptr() as LPPROC_THREAD_ATTRIBUTE_LIST
    }
}

impl Drop for AttrListBuf {
    fn drop(&mut self) {
        if self.initialized {
            unsafe {
                DeleteProcThreadAttributeList(self.as_mut_ptr());
            }
            self.initialized = false;
        }
    }
}

/// Live isolated process + Job Object + pipe handles.
pub struct SpawnedProcess {
    pub job: OwnedHandle,
    pub process: OwnedHandle,
    pub pid: u32,
    pub stdin_write: Option<OwnedHandle>,
    pub stdout_read: Option<OwnedHandle>,
    pub stderr_read: Option<OwnedHandle>,
}

/// Result from `run_external`.
pub struct ExternalResult {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit_code: i32,
    pub reaped_helpers: usize,
    pub timed_out: bool,
}

type PathCacheMap = HashMap<(u64, String, String), PathBuf>;

static PATH_CACHE: OnceLock<Mutex<PathCacheMap>> = OnceLock::new();
static ENV_CACHE: OnceLock<HashMap<OsString, OsString>> = OnceLock::new();

/// Returns a cached snapshot of the process environment to avoid scanning PEB on every job.
pub fn cached_process_env() -> HashMap<OsString, OsString> {
    ENV_CACHE
        .get_or_init(|| std::env::vars_os().collect())
        .clone()
}

fn hash_os_str(s: &OsStr) -> u64 {
    let mut h = DefaultHasher::new();
    s.hash(&mut h);
    h.finish()
}

fn pathext_candidates(env: &HashMap<OsString, OsString>) -> Vec<String> {
    let raw = env
        .iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATHEXT"))
        .map(|(_, v)| v.to_string_lossy().into_owned())
        .unwrap_or_else(|| ".COM;.EXE;.BAT;.CMD".to_string());
    let mut exts = Vec::new();
    for part in raw.split(';') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let dot = if trimmed.starts_with('.') {
            trimmed.to_ascii_lowercase()
        } else {
            format!(".{}", trimmed.to_ascii_lowercase())
        };
        if !exts.contains(&dot) {
            exts.push(dot);
        }
    }
    if exts.is_empty() {
        exts.extend([".com".into(), ".exe".into(), ".bat".into(), ".cmd".into()]);
    }
    exts
}

/// Resolves an external executable name (respecting `PATH`, `PATHEXT`, and `cwd`) with caching.
pub fn resolve_executable(
    cmd_name: &OsStr,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<PathBuf, String> {
    let raw = cmd_name.to_string_lossy();
    let has_sep = raw.contains('/') || raw.contains('\\') || raw.contains(':');
    let exts = pathext_candidates(env);
    if has_sep {
        let p = PathBuf::from(raw.replace('/', "\\"));
        let candidate = if p.is_absolute() { p } else { cwd.join(p) };
        if candidate.extension().is_none() {
            // Prefer runnable PATHEXT targets (e.g. node_modules/.bin/tsc.cmd) before extensionless shims.
            for ext in &exts {
                let with_ext = PathBuf::from(format!("{}{}", candidate.display(), ext));
                if with_ext.is_file() {
                    return Ok(with_ext);
                }
            }
            if candidate.is_file() {
                return Ok(candidate);
            }
        } else {
            if candidate.is_file() {
                return Ok(candidate);
            }
            for ext in &exts {
                let with_ext = PathBuf::from(format!("{}{}", candidate.display(), ext));
                if with_ext.is_file() {
                    return Ok(with_ext);
                }
            }
        }
        return Err(format!("{}: command not found", cmd_name.to_string_lossy()));
    }

    let path_var = env
        .iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATH"))
        .map(|(_, v)| v.as_os_str());
    let pathext_var = env
        .iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("PATHEXT"))
        .map(|(_, v)| v.as_os_str());
    let path_hash = path_var.map(hash_os_str).unwrap_or(0)
        ^ pathext_var.map(hash_os_str).unwrap_or(0).rotate_left(17);
    let path_has_relative = path_var
        .map(|pv| {
            std::env::split_paths(pv)
                .any(|seg| !seg.as_os_str().is_empty() && seg.is_relative())
        })
        .unwrap_or(false);
    let cwd_key = cwd.to_string_lossy().to_ascii_lowercase();
    let cmd_key = raw.to_ascii_lowercase();
    let cache = PATH_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        // Check cwd-specific hit BEFORE global entry so local tools shadow PATH.
        if let Some(hit) = guard.get(&(path_hash, cwd_key.clone(), cmd_key.clone())) {
            if hit.is_file() {
                return Ok(hit.clone());
            }
        }
        if !path_has_relative {
            if let Some(hit) = guard.get(&(path_hash, String::new(), cmd_key.clone())) {
                if hit.is_file() {
                    return Ok(hit.clone());
                }
            }
        }
    }

    let resolved = which::which_in(cmd_name, path_var, cwd)
        .map_err(|e| format!("{}: command not found ({})", cmd_name.to_string_lossy(), e))?;

    if let Ok(mut guard) = cache.lock() {
        if guard.len() >= 256 {
            guard.clear();
        }
        let store_cwd = if resolved.parent() == Some(cwd) || path_has_relative {
            cwd_key
        } else {
            String::new()
        };
        guard.insert((path_hash, store_cwd, cmd_key), resolved.clone());
    }
    Ok(resolved)
}

fn to_wide_null(s: &OsStr) -> Vec<u16> {
    s.encode_wide().chain(std::iter::once(0)).collect()
}

fn append_quoted_arg(out: &mut String, arg: &OsStr) {
    let s = arg.to_string_lossy();
    let needs_quotes = s.is_empty() || s.chars().any(|c| c == ' ' || c == '\t' || c == '"');
    if !needs_quotes {
        out.push_str(&s);
        return;
    }
    out.push('"');
    let mut backslashes = 0usize;
    for ch in s.chars() {
        if ch == '\\' {
            backslashes += 1;
        } else if ch == '"' {
            for _ in 0..(backslashes * 2 + 1) {
                out.push('\\');
            }
            out.push('"');
            backslashes = 0;
        } else {
            for _ in 0..backslashes {
                out.push('\\');
            }
            backslashes = 0;
            out.push(ch);
        }
    }
    for _ in 0..(backslashes * 2) {
        out.push('\\');
    }
    out.push('"');
}

fn build_command_line(program: &Path, args: &[OsString]) -> Vec<u16> {
    let mut cmdline = String::new();
    append_quoted_arg(&mut cmdline, program.as_os_str());
    for a in args {
        cmdline.push(' ');
        append_quoted_arg(&mut cmdline, a);
    }
    cmdline.encode_utf16().chain(std::iter::once(0)).collect()
}

fn append_cmd_batch_arg(out: &mut String, arg: &OsStr) -> Result<(), String> {
    let s = arg.to_string_lossy();
    if s.contains(['\r', '\n', '\0']) {
        return Err("batch script argument contains unsupported control newline/NUL".to_string());
    }
    let has_quote = s.contains('"');
    let has_cmd_meta = s
        .chars()
        .any(|c| matches!(c, '&' | '|' | '<' | '>' | '(' | ')' | '^' | '%' | '!'));
    if has_quote && has_cmd_meta {
        return Err(
            "batch script argument contains unsafe quote and shell metacharacter".to_string(),
        );
    }
    if has_quote {
        append_quoted_arg(out, arg);
        return Ok(());
    }
    let needs_quotes = s.is_empty()
        || has_cmd_meta
        || s.chars().any(|c| matches!(c, ' ' | '\t' | ';' | ',' | '='));
    if !needs_quotes {
        out.push_str(&s);
        return Ok(());
    }
    out.push('"');
    let mut backslashes = 0usize;
    for ch in s.chars() {
        if ch == '\\' {
            backslashes += 1;
        } else {
            for _ in 0..backslashes {
                out.push('\\');
            }
            backslashes = 0;
            out.push(ch);
        }
    }
    for _ in 0..(backslashes * 2) {
        out.push('\\');
    }
    out.push('"');
    Ok(())
}

fn build_cmd_batch_command_line(
    comspec: &Path,
    script: &Path,
    args: &[OsString],
) -> Result<Vec<u16>, String> {
    let script_s = script.as_os_str().to_string_lossy();
    if script_s.contains(['"', '\r', '\n', '\0']) {
        return Err("batch script path contains invalid characters".to_string());
    }
    let mut inner = String::new();
    inner.push('"');
    inner.push_str(&script_s);
    inner.push('"');
    for a in args {
        inner.push(' ');
        append_cmd_batch_arg(&mut inner, a)?;
    }

    let mut cmdline = String::new();
    append_quoted_arg(&mut cmdline, comspec.as_os_str());
    cmdline.push_str(" /d /s /c \"");
    cmdline.push_str(&inner);
    cmdline.push('"');
    Ok(cmdline.encode_utf16().chain(std::iter::once(0)).collect())
}

fn build_env_block(env: &HashMap<OsString, OsString>) -> Vec<u16> {
    let mut dedup: HashMap<String, (OsString, OsString)> = HashMap::with_capacity(env.len());
    for (k, v) in env {
        let ks = k.to_string_lossy();
        let vs = v.to_string_lossy();
        if ks.is_empty() || ks.contains('\0') || vs.contains('\0') {
            continue;
        }
        // Windows reserves leading '=' (e.g. `=C:`), reject '=' anywhere else in the key.
        if ks.bytes().skip(1).any(|b| b == b'=') {
            continue;
        }
        let upper = ks.to_ascii_uppercase();
        dedup.insert(upper, (k.clone(), v.clone()));
    }
    let mut pairs: Vec<(String, OsString, OsString)> = dedup
        .into_iter()
        .map(|(upper, (k, v))| (upper, k, v))
        .collect();
    pairs.sort_by(|a, b| a.0.cmp(&b.0));

    let mut block: Vec<u16> = Vec::with_capacity(4096);
    for (_, k, v) in pairs {
        block.extend(k.encode_wide());
        block.push(b'=' as u16);
        block.extend(v.encode_wide());
        block.push(0);
    }
    if block.is_empty() {
        block.push(0);
    }
    block.push(0);
    block
}

fn create_pipe_pair() -> Result<(OwnedHandle, OwnedHandle), String> {
    let sa = SECURITY_ATTRIBUTES {
        nLength: std::mem::size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: null_mut(),
        bInheritHandle: 0,
    };
    let mut read_h: HANDLE = null_mut();
    let mut write_h: HANDLE = null_mut();
    let ok = unsafe { CreatePipe(&mut read_h, &mut write_h, &sa, 64 * 1024) };
    if ok == 0 {
        return Err(format!("CreatePipe failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok((OwnedHandle(read_h), OwnedHandle(write_h)))
}

fn set_inheritable(handle: &OwnedHandle) -> Result<(), String> {
    let ok = unsafe { SetHandleInformation(handle.raw(), HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT) };
    if ok == 0 {
        return Err(format!("SetHandleInformation failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    Ok(())
}

fn resolve_comspec(env: &HashMap<OsString, OsString>) -> PathBuf {
    env.iter()
        .find(|(k, _)| k.to_string_lossy().eq_ignore_ascii_case("COMSPEC"))
        .map(|(_, v)| PathBuf::from(v))
        .unwrap_or_else(|| PathBuf::from(r"C:\Windows\System32\cmd.exe"))
}

/// Spawns an isolated Win32 process with `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`
/// and a dedicated `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` Job Object.
pub fn spawn_isolated(
    program: &Path,
    args: &[OsString],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SpawnedProcess, String> {
    let ext = program
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| e.to_ascii_lowercase())
        .unwrap_or_default();
    let (actual_prog, cmdline_w) = if ext == "cmd" || ext == "bat" {
        let comspec = resolve_comspec(env);
        let cmdline = build_cmd_batch_command_line(&comspec, program, args)?;
        (comspec, cmdline)
    } else {
        (program.to_path_buf(), build_command_line(program, args))
    };
    spawn_win32_process(&actual_prog, cmdline_w, cwd, env)
}

/// Spawns `cmd.exe /d /s /c "<raw_command>"` inside an isolated Job Object (for interactive sessions).
pub fn spawn_cmd_raw(
    command: &str,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SpawnedProcess, String> {
    if command.contains(['\0', '\r', '\n']) {
        return Err("raw cmd command contains unsupported control newline/NUL".to_string());
    }
    let comspec = resolve_comspec(env);
    let mut cmdline = String::new();
    append_quoted_arg(&mut cmdline, comspec.as_os_str());
    cmdline.push_str(" /d /s /c \"");
    cmdline.push_str(command);
    cmdline.push('"');
    let cmdline_w: Vec<u16> = cmdline.encode_utf16().chain(std::iter::once(0)).collect();
    spawn_win32_process(&comspec, cmdline_w, cwd, env)
}

fn spawn_win32_process(
    actual_prog: &Path,
    mut cmdline_w: Vec<u16>,
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
) -> Result<SpawnedProcess, String> {
    let (stdin_read, stdin_write) = create_pipe_pair()?;
    let (stdout_read, stdout_write) = create_pipe_pair()?;
    let (stderr_read, stderr_write) = create_pipe_pair()?;

    set_inheritable(&stdin_read)?;
    set_inheritable(&stdout_write)?;
    set_inheritable(&stderr_write)?;

    let inherit_list = [stdin_read.raw(), stdout_write.raw(), stderr_write.raw()];
    let mut attr_list = AttrListBuf::new_with_handle_list(&inherit_list)?;

    let job_raw = unsafe { CreateJobObjectW(null(), null()) };
    if job_raw.is_null() {
        return Err(format!("CreateJobObjectW failed: OS error {}", unsafe {
            GetLastError()
        }));
    }
    let job = OwnedHandle(job_raw);

    let mut limit_info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = unsafe { std::mem::zeroed() };
    limit_info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    let ok = unsafe {
        SetInformationJobObject(
            job.raw(),
            JobObjectExtendedLimitInformation,
            (&raw const limit_info) as *const c_void,
            std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
        )
    };
    if ok == 0 {
        return Err(format!("SetInformationJobObject failed: OS error {}", unsafe {
            GetLastError()
        }));
    }

    let is_python = actual_prog
        .file_stem()
        .and_then(|s| s.to_str())
        .map(|s| {
            let low = s.to_ascii_lowercase();
            low == "python" || low == "python3" || low == "pythonw" || low == "py"
        })
        .unwrap_or(false);
    let eff_env: Cow<'_, HashMap<OsString, OsString>> = if is_python {
        let has_utf8 = env
            .keys()
            .any(|k| k.to_string_lossy().eq_ignore_ascii_case("PYTHONUTF8"));
        let has_io = env
            .keys()
            .any(|k| k.to_string_lossy().eq_ignore_ascii_case("PYTHONIOENCODING"));
        if has_utf8 && has_io {
            Cow::Borrowed(env)
        } else {
            let mut cloned = env.clone();
            if !has_utf8 {
                cloned.insert(OsString::from("PYTHONUTF8"), OsString::from("1"));
            }
            if !has_io {
                cloned.insert(OsString::from("PYTHONIOENCODING"), OsString::from("utf-8"));
            }
            Cow::Owned(cloned)
        }
    } else {
        Cow::Borrowed(env)
    };

    let app_w = to_wide_null(actual_prog.as_os_str());
    let cwd_w = to_wide_null(cwd.as_os_str());
    let env_w = build_env_block(eff_env.as_ref());

    let mut si_ex: STARTUPINFOEXW = unsafe { std::mem::zeroed() };
    si_ex.StartupInfo.cb = std::mem::size_of::<STARTUPINFOEXW>() as u32;
    si_ex.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    si_ex.StartupInfo.hStdInput = stdin_read.raw();
    si_ex.StartupInfo.hStdOutput = stdout_write.raw();
    si_ex.StartupInfo.hStdError = stderr_write.raw();
    si_ex.lpAttributeList = attr_list.as_mut_ptr();

    let mut pi: PROCESS_INFORMATION = unsafe { std::mem::zeroed() };

    let ok = unsafe {
        CreateProcessW(
            app_w.as_ptr(),
            cmdline_w.as_mut_ptr(),
            null(),
            null(),
            1, // bInheritHandles = TRUE (restricted to inherit_list via PROC_THREAD_ATTRIBUTE_HANDLE_LIST)
            EXTENDED_STARTUPINFO_PRESENT
                | CREATE_SUSPENDED
                | CREATE_NO_WINDOW
                | CREATE_UNICODE_ENVIRONMENT,
            env_w.as_ptr() as *const c_void,
            cwd_w.as_ptr(),
            (&raw const si_ex) as *const STARTUPINFOW,
            &mut pi,
        )
    };
    let create_err = if ok == 0 {
        unsafe { GetLastError() }
    } else {
        0
    };

    // Immediately drop parent copies of child pipe ends regardless of CreateProcessW outcome.
    drop(stdin_read);
    drop(stdout_write);
    drop(stderr_write);

    if ok == 0 {
        return Err(format!(
            "CreateProcessW('{}') failed: OS error {create_err}",
            actual_prog.display(),
        ));
    }

    let process = OwnedHandle(pi.hProcess);
    let thread_h = OwnedHandle(pi.hThread);
    let pid = pi.dwProcessId;

    if unsafe { AssignProcessToJobObject(job.raw(), process.raw()) } == 0 {
        let err = unsafe { GetLastError() };
        unsafe {
            TerminateProcess(process.raw(), 1);
        }
        return Err(format!("AssignProcessToJobObject failed: OS error {err}"));
    }

    if unsafe { ResumeThread(thread_h.raw()) } == u32::MAX {
        let err = unsafe { GetLastError() };
        unsafe {
            TerminateProcess(process.raw(), 1);
        }
        return Err(format!("ResumeThread failed: OS error {err}"));
    }
    drop(thread_h);

    Ok(SpawnedProcess {
        job,
        process,
        pid,
        stdin_write: Some(stdin_write),
        stdout_read: Some(stdout_read),
        stderr_read: Some(stderr_read),
    })
}

/// Reads all bytes from a Win32 pipe handle until EOF or error.
pub fn read_pipe_to_end(handle: OwnedHandle) -> Vec<u8> {
    let mut out = Vec::new();
    let mut buf = [0u8; 16 * 1024];
    loop {
        let mut read_bytes: u32 = 0;
        let ok = unsafe {
            ReadFile(
                handle.raw(),
                buf.as_mut_ptr(),
                buf.len() as u32,
                &mut read_bytes,
                null_mut(),
            )
        };
        if ok == 0 || read_bytes == 0 {
            break;
        }
        out.extend_from_slice(&buf[..read_bytes as usize]);
    }
    out
}

/// Writes bytes to a Win32 pipe handle.
pub fn write_all_handle(handle: &OwnedHandle, mut data: &[u8]) -> Result<(), String> {
    while !data.is_empty() {
        let mut written: u32 = 0;
        let chunk = data.len().min(u32::MAX as usize) as u32;
        let ok = unsafe {
            WriteFile(
                handle.raw(),
                data.as_ptr(),
                chunk,
                &mut written,
                null_mut(),
            )
        };
        if ok == 0 {
            return Err(format!("WriteFile failed: OS error {}", unsafe {
                GetLastError()
            }));
        }
        if written == 0 {
            return Err("WriteFile wrote 0 bytes".to_string());
        }
        data = &data[written as usize..];
    }
    Ok(())
}

/// Counts surviving user helper processes inside the Job Object whose PID != `primary_pid`
/// (excluding processes that have already exited and Windows console hosts like `conhost.exe`).
fn count_surviving_helpers(job: &OwnedHandle, primary_pid: u32) -> usize {
    let mut cap = 64usize;
    let mut buf: Vec<usize>;
    loop {
        let buf_bytes = std::mem::size_of::<JOBOBJECT_BASIC_PROCESS_ID_LIST>()
            + cap * std::mem::size_of::<usize>();
        let words = buf_bytes.div_ceil(std::mem::size_of::<usize>());
        buf = vec![0usize; words];
        let mut returned: u32 = 0;
        let ok = unsafe {
            QueryInformationJobObject(
                job.raw(),
                JobObjectBasicProcessIdList,
                buf.as_mut_ptr() as *mut c_void,
                (words * std::mem::size_of::<usize>()) as u32,
                &mut returned,
            )
        };
        if ok != 0 {
            break;
        }
        let err = unsafe { GetLastError() };
        if err == ERROR_MORE_DATA && cap < 8192 {
            cap *= 2;
            continue;
        }
        return 0;
    }

    let total_bytes = buf.len() * std::mem::size_of::<usize>();
    if total_bytes < std::mem::size_of::<JOBOBJECT_BASIC_PROCESS_ID_LIST>() {
        return 0;
    }
    let header_ptr = buf.as_ptr() as *const JOBOBJECT_BASIC_PROCESS_ID_LIST;
    let count = unsafe { std::ptr::read_unaligned(std::ptr::addr_of!((*header_ptr).NumberOfProcessIdsInList)) } as usize;
    let list_base = unsafe { std::ptr::addr_of!((*header_ptr).ProcessIdList) as usize };
    let buf_end = (buf.as_ptr() as usize) + total_bytes;
    let max_entries = buf_end.saturating_sub(list_base) / std::mem::size_of::<usize>();
    let safe_count = count.min(max_entries);
    let pids_ptr = list_base as *const usize;
    let mut helpers = 0usize;
    for idx in 0..safe_count {
        let pid = unsafe { std::ptr::read_unaligned(pids_ptr.add(idx)) };
        if pid == 0 || pid == primary_pid as usize {
            continue;
        }
        let h_raw = unsafe { OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, 0, pid as u32) };
        if h_raw.is_null() {
            continue;
        }
        let proc_h = OwnedHandle(h_raw);
        let mut exit_code: u32 = 0;
        let got_code = unsafe { GetExitCodeProcess(proc_h.raw(), &mut exit_code) };
        if got_code == 0 || exit_code != STILL_ACTIVE as u32 {
            continue;
        }
        let mut img_buf = [0u16; 260];
        let mut img_len = img_buf.len() as u32;
        if unsafe { QueryFullProcessImageNameW(proc_h.raw(), 0, img_buf.as_mut_ptr(), &mut img_len) } != 0 {
            let full = OsString::from_wide(&img_buf[..img_len as usize]);
            let base = Path::new(&full)
                .file_name()
                .and_then(|n| n.to_str())
                .map(|n| n.to_ascii_lowercase())
                .unwrap_or_default();
            if base == "conhost.exe" || base == "openconsole.exe" {
                continue;
            }
        }
        helpers += 1;
    }
    helpers
}

/// Runs an external Windows executable with strict pipe isolation, a Job Object,
/// and the 150ms anti-hang orphan-pipe watchdog.
#[allow(clippy::too_many_arguments)]
pub fn run_external<R: Read + Send + 'static>(
    program: &Path,
    args: &[OsString],
    cwd: &Path,
    env: &HashMap<OsString, OsString>,
    stdin_reader: Option<R>,
    deadline: Option<Instant>,
    abort_flag: &AtomicBool,
    abort_event: Option<&OwnedHandle>,
) -> Result<ExternalResult, String> {
    if abort_flag.load(Ordering::Relaxed) || deadline.is_some_and(|dl| Instant::now() >= dl) {
        return Ok(ExternalResult {
            stdout: Vec::new(),
            stderr: Vec::new(),
            exit_code: 124,
            reaped_helpers: 0,
            timed_out: true,
        });
    }
    let mut spawned = spawn_isolated(program, args, cwd, env)?;

    let eof_state = Arc::new((Mutex::new((false, false)), Condvar::new()));

    let stdout_handle = spawned.stdout_read.take().expect("stdout_read");
    let stderr_handle = spawned.stderr_read.take().expect("stderr_read");
    let stdin_handle = spawned.stdin_write.take().expect("stdin_write");

    let eof_out = eof_state.clone();
    let stdout_thread = thread::spawn(move || {
        let data = read_pipe_to_end(stdout_handle);
        let (lock, cvar) = &*eof_out;
        if let Ok(mut guard) = lock.lock() {
            guard.0 = true;
            cvar.notify_all();
        }
        data
    });

    let eof_err = eof_state.clone();
    let stderr_thread = thread::spawn(move || {
        let data = read_pipe_to_end(stderr_handle);
        let (lock, cvar) = &*eof_err;
        if let Ok(mut guard) = lock.lock() {
            guard.1 = true;
            cvar.notify_all();
        }
        data
    });

    let stdin_thread = match stdin_reader {
        Some(mut reader) => Some(thread::spawn(move || {
            let mut buf = [0u8; 16 * 1024];
            loop {
                match reader.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if write_all_handle(&stdin_handle, &buf[..n]).is_err() {
                            break;
                        }
                    }
                }
            }
            drop(stdin_handle);
        })),
        None => {
            drop(stdin_handle);
            None
        }
    };

    // Wait for primary PID exit, deadline, or abort event with zero polling.
    let mut timed_out = false;
    let wait_ms = compute_wait_ms(deadline, Instant::now());

    if wait_ms == 0 || abort_flag.load(Ordering::Relaxed) {
        timed_out = true;
    } else if let Some(ev) = abort_event.filter(|h| h.is_valid()) {
        let handles = [spawned.process.raw(), ev.raw()];
        let status = unsafe { WaitForMultipleObjects(2, handles.as_ptr(), 0, wait_ms) };
        if status == WAIT_TIMEOUT_WIN32 || status == WAIT_OBJECT_0 + 1 {
            timed_out = true;
        } else if status == WAIT_FAILED || abort_flag.load(Ordering::Relaxed) {
            timed_out = abort_flag.load(Ordering::Relaxed);
        }
    } else {
        let status = unsafe { WaitForSingleObject(spawned.process.raw(), wait_ms) };
        if status == WAIT_TIMEOUT_WIN32 || (status != WAIT_OBJECT_0 && abort_flag.load(Ordering::Relaxed)) {
            timed_out = true;
        }
    }

    let mut reaped_helpers = 0usize;
    let exit_code: i32;

    if timed_out {
        reaped_helpers = count_surviving_helpers(&spawned.job, spawned.pid);
        unsafe {
            TerminateJobObject(spawned.job.raw(), 124);
            TerminateProcess(spawned.process.raw(), 124);
        }
        exit_code = 124;
    } else {
        let mut raw_code: u32 = 1;
        unsafe {
            GetExitCodeProcess(spawned.process.raw(), &mut raw_code);
        }
        exit_code = raw_code as i32;

        // Wait up to 150ms for both stdout and stderr pipes to hit EOF cleanly.
        let (lock, cvar) = &*eof_state;
        let mut guard = lock.lock().unwrap();
        let drain_deadline = Instant::now() + Duration::from_millis(ORPHAN_DRAIN_MS);
        while !(guard.0 && guard.1) {
            let now = Instant::now();
            if now >= drain_deadline {
                break;
            }
            let (new_guard, wait_res) = cvar
                .wait_timeout(guard, drain_deadline.duration_since(now))
                .unwrap();
            guard = new_guard;
            if wait_res.timed_out() {
                break;
            }
        }
        let pipes_closed = guard.0 && guard.1;
        drop(guard);

        let surviving = count_surviving_helpers(&spawned.job, spawned.pid);
        if !pipes_closed || surviving > 0 {
            reaped_helpers = if !pipes_closed {
                surviving.max(1)
            } else {
                surviving
            };
            unsafe {
                TerminateJobObject(spawned.job.raw(), 1);
            }
        }
    }

    // Dropping job triggers JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE and closes any remaining child handles.
    drop(spawned.job);
    drop(spawned.process);

    let stdout = stdout_thread.join().unwrap_or_default();
    let stderr = stderr_thread.join().unwrap_or_default();
    // Detach stdin_thread so an unclosed upstream pipe never deadlocks after child exit/timeout.
    drop(stdin_thread);

    Ok(ExternalResult {
        stdout,
        stderr,
        exit_code,
        reaped_helpers,
        timed_out,
    })
}

/// Inspects the Windows volume hosting `path` (e.g. `F:\`, `NTFS` vs `ReFS` Dev Drive).
pub fn inspect_volume(path: &Path) -> Option<(String, String, bool)> {
    let wide = to_wide_null(path.as_os_str());
    let mut root_buf = [0u16; 260];
    let ok = unsafe { GetVolumePathNameW(wide.as_ptr(), root_buf.as_mut_ptr(), root_buf.len() as u32) };
    if ok == 0 {
        return None;
    }
    let root_len = root_buf.iter().position(|&c| c == 0).unwrap_or(root_buf.len());
    let root_str = OsString::from_wide(&root_buf[..root_len])
        .to_string_lossy()
        .into_owned();

    let mut fs_buf = [0u16; 64];
    let ok2 = unsafe {
        GetVolumeInformationW(
            root_buf.as_ptr(),
            null_mut(),
            0,
            null_mut(),
            null_mut(),
            null_mut(),
            fs_buf.as_mut_ptr(),
            fs_buf.len() as u32,
        )
    };
    if ok2 == 0 {
        return Some((root_str, "Unknown".to_string(), false));
    }
    let fs_len = fs_buf.iter().position(|&c| c == 0).unwrap_or(fs_buf.len());
    let fs_name = OsString::from_wide(&fs_buf[..fs_len])
        .to_string_lossy()
        .into_owned();
    let is_refs = fs_name.eq_ignore_ascii_case("ReFS");
    Some((root_str, fs_name, is_refs))
}

/// Terminates a running Job Object immediately (used by `session.rs`).
pub fn terminate_job(job: &OwnedHandle, exit_code: u32) {
    if job.is_valid() {
        unsafe {
            TerminateJobObject(job.raw(), exit_code);
        }
    }
}

/// Waits indefinitely on a process handle and returns its exit code (used by `session.rs`).
pub fn wait_process_exit(process: &OwnedHandle) -> i32 {
    if !process.is_valid() {
        return 1;
    }
    unsafe {
        WaitForSingleObject(process.raw(), INFINITE);
        let mut code: u32 = 1;
        GetExitCodeProcess(process.raw(), &mut code);
        code as i32
    }
}

fn compute_wait_ms(deadline: Option<Instant>, now: Instant) -> u32 {
    match deadline {
        None => INFINITE,
        Some(dl) => {
            if now >= dl {
                0
            } else {
                let rem = dl.duration_since(now).as_millis();
                rem.max(1).min((u32::MAX - 1) as u128) as u32
            }
        }
    }
}

#[link(name = "kernel32")]
extern "system" {
    fn GetOEMCP() -> u32;
    fn GetACP() -> u32;
    fn MultiByteToWideChar(
        code_page: u32,
        dw_flags: u32,
        lp_multi_byte_str: *const u8,
        cb_multi_byte: i32,
        lp_wide_char_str: *mut u16,
        cch_wide_char: i32,
    ) -> i32;
}

/// Decodes command output as UTF-8 first, falling back to the active Windows
/// OEM/ANSI code page (e.g. CP936/GBK on Simplified Chinese Windows).
pub fn decode_win_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return String::new();
    }
    if let Ok(s) = std::str::from_utf8(bytes) {
        return s.to_owned();
    }
    let cp = unsafe {
        let oem = GetOEMCP();
        if oem != 0 && oem != 65001 {
            oem
        } else {
            GetACP()
        }
    };
    if cp == 0 || cp == 65001 {
        return String::from_utf8_lossy(bytes).into_owned();
    }
    decode_with_code_page(bytes, cp)
}

fn decode_with_code_page(bytes: &[u8], code_page: u32) -> String {
    if bytes.is_empty() {
        return String::new();
    }
    let Ok(len) = i32::try_from(bytes.len()) else {
        return String::from_utf8_lossy(bytes).into_owned();
    };
    let needed = unsafe { MultiByteToWideChar(code_page, 0, bytes.as_ptr(), len, null_mut(), 0) };
    if needed <= 0 {
        return String::from_utf8_lossy(bytes).into_owned();
    }
    let mut wide = vec![0u16; needed as usize];
    let written = unsafe {
        MultiByteToWideChar(
            code_page,
            0,
            bytes.as_ptr(),
            len,
            wide.as_mut_ptr(),
            needed,
        )
    };
    if written <= 0 {
        return String::from_utf8_lossy(bytes).into_owned();
    }
    String::from_utf16_lossy(&wide[..written as usize])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cmd_batch_arg_rejects_batbadbut_and_quotes_safe_spaces() {
        let comspec = Path::new(r"C:\Windows\System32\cmd.exe");
        let script = Path::new(r"C:\tools\demo.cmd");
        let bad_args = vec![OsString::from(r#"a"&calc.exe"#)];
        assert!(build_cmd_batch_command_line(comspec, script, &bad_args).is_err());

        let nl_args = vec![OsString::from("line1\nline2")];
        assert!(build_cmd_batch_command_line(comspec, script, &nl_args).is_err());

        let ok_args = vec![OsString::from("hello world"), OsString::from("--flag=1")];
        let wide = build_cmd_batch_command_line(comspec, script, &ok_args).unwrap();
        let text = String::from_utf16_lossy(&wide[..wide.len() - 1]);
        assert!(text.contains(r#"/d /s /c ""C:\tools\demo.cmd" "hello world" "--flag=1"""#));
    }

    #[test]
    fn env_block_dedups_case_insensitively_and_skips_invalid_eq() {
        let mut env = HashMap::new();
        env.insert(OsString::from("Path"), OsString::from("A"));
        env.insert(OsString::from("PATH"), OsString::from("B"));
        env.insert(OsString::from("BAD=KEY"), OsString::from("X"));
        env.insert(OsString::from("=C:"), OsString::from(r"C:\"));
        let block = build_env_block(&env);
        let decoded = String::from_utf16_lossy(&block);
        let entries: Vec<&str> = decoded.split('\0').filter(|s| !s.is_empty()).collect();
        assert_eq!(entries.iter().filter(|e| e.to_ascii_uppercase().starts_with("PATH=")).count(), 1);
        assert!(entries.contains(&"=C:=C:\\"));
        assert!(!entries.iter().any(|e| e.contains("BAD=KEY")));
    }

    #[test]
    fn resolve_executable_prefers_pathext_over_extensionless_shim() {
        let base = std::env::temp_dir().join(format!("fastsh_rw_pathext_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let bin = base.join("bin");
        std::fs::create_dir_all(&bin).unwrap();
        std::fs::write(bin.join("tool"), "#!/bin/sh\n").unwrap();
        std::fs::write(bin.join("tool.cmd"), "@echo ok\r\n").unwrap();

        let mut env = HashMap::new();
        env.insert(OsString::from("PATHEXT"), OsString::from(".EXE;.CMD"));
        let resolved = resolve_executable(OsStr::new("bin/tool"), &base, &env).unwrap();
        assert_eq!(
            resolved.file_name().unwrap().to_string_lossy().to_ascii_lowercase(),
            "tool.cmd"
        );
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn sub_millisecond_deadline_clamps_wait_to_at_least_one_ms() {
        let now = Instant::now();
        let sub_ms = now + Duration::from_micros(250);
        assert_eq!(compute_wait_ms(Some(sub_ms), now), 1);
        assert_eq!(compute_wait_ms(Some(now), now), 0);
        assert_eq!(compute_wait_ms(None, now), INFINITE);
    }

    #[test]
    fn decode_win_bytes_preserves_utf8_and_decodes_cp936_gbk() {
        assert_eq!(decode_win_bytes(b""), "");
        assert_eq!(decode_win_bytes("中文 UTF-8 OK".as_bytes()), "中文 UTF-8 OK");
        // "中文" in CP936/GBK: 0xD6 0xD0 0xCE 0xC4
        let gbk = [0xD6u8, 0xD0, 0xCE, 0xC4];
        assert_eq!(decode_with_code_page(&gbk, 936), "中文");
    }
}
