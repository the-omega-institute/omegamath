#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn has_lean_paths(lean: bool, path: bool) -> (valid: bool)
    ensures valid == (lean && path),
{
    lean && path
}

fn slow(seconds: u64) -> (reported: bool)
    ensures reported == (seconds > 60),
{
    seconds > 60
}

fn product_lookup(program: &str, reader: &str, operation: &str) -> (allowed: bool)
    ensures allowed == (reader@.len() > 0 && program@ == reader@ &&
        operation@ == "fetch-compiler-product"@),
{
    !reader.is_empty() && program == reader && operation == "fetch-compiler-product"
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::process::ExitStatusExt;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Output};

#[cfg(not(verus_keep_ghost))]
macro_rules! argv {
    ($($v:expr),* $(,)?)=> { [$(text($v)),*] };
}

#[cfg(not(verus_keep_ghost))]
macro_rules! args {
    ($($v:expr),* $(,)?)=> { vec![$(text($v)),*] };
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 935ebb1fa7db82e54b406acc693c757782b36770125302abff7cf02f3152895f Filter inherited OS variables before invoking Lean and Lake.
pub(crate) fn clean() -> Environment {
    std::env::vars()
        .filter(|(k, _)| {
            !matches!(
                k.as_str(),
                "LEAN_PATH"
                    | "LEAN_SRC_PATH"
                    | "OMEGA_OFFICIAL_AXIOM_REPORT"
                    | "OMEGA_CACHE_CONSUMER_MODE"
            ) && !k.starts_with("OMEGA_FROZEN_")
        })
        .collect()
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub struct Failure(pub i32);
#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for Failure {
    // verus-boundary a909eb5af7faa03a56d4f8e0dcd398ab7b3cf8127813120502ba853f08d38d7d Format the child exit status for the Rust error stream.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "command failed with status {}", self.0)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::error::Error for Failure {}

#[cfg(test)]
pub(crate) type Mock = Box<dyn FnMut(&Command, Option<&str>) -> Result<Output>>;
#[cfg(test)]
thread_local! {pub(crate) static MOCK:std::cell::RefCell<Option<Mock>>=const{std::cell::RefCell::new(None)};}

#[cfg(not(verus_keep_ghost))]
#[cfg(not(test))]
// verus-boundary 62c5cb2602c0572315a286e77f2ab341e931f5fad3a5b7c4108a81c42a0af91c Spawn the external command and drain its input and output concurrently.
fn execute(command: &mut Command, input: Option<&str>, capture: bool) -> Result<Output> {
    use std::io::Write;
    use std::process::Stdio;
    if input.is_some() {
        command.stdin(Stdio::piped());
    }
    if capture {
        command.stdout(Stdio::piped()).stderr(Stdio::piped());
    }
    let mut child = command.spawn()?;
    // Drain stdout and stderr while writing long module lists to stdin.
    std::thread::scope(|scope| {
        let writer = child
            .stdin
            .take()
            .map(|mut stdin| scope.spawn(move || stdin.write_all(input.unwrap().as_bytes())));
        let result = child.wait_with_output()?;
        if let Some(writer) = writer {
            let sent = writer
                .join()
                .map_err(|_| anyhow::anyhow!("stdin worker panicked"))?;
            if result.status.success() {
                sent?
            }
        }
        Ok(result)
    })
}
#[cfg(test)]
fn execute(command: &mut Command, input: Option<&str>, _: bool) -> Result<Output> {
    MOCK.with(|m| m.borrow_mut().as_mut().expect("missing command mock")(command, input))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 376b9a125b56ff00b282618535bb35a0cfbc3a8e84619d82c64c92a0f3fd1420 Name a command that took longer than a minute by its program and first arguments.
pub(crate) fn duration(args: &[String], seconds: u64) -> Option<String> {
    let named = args.iter().take(8).cloned().collect::<Names>().join(" ");
    slow(seconds).then(|| format!("Command took {seconds} s: {named}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 18769d04e383d3ad0ed5a920ed770ded9083607aa3aa9edd07942b058b6cb4af Set process cwd and explicit environment for a command invocation and report a slow one.
pub(crate) fn invoke(
    cwd: &Path,
    args: &[String],
    env: Option<&Environment>,
    input: Option<&str>,
    capture: bool,
) -> Result<Output> {
    let mut cmd = Command::new(&args[0]);
    cmd.current_dir(cwd).args(&args[1..]);
    if let Some(environment) = env {
        cmd.env_clear().envs(environment);
    }
    if !product_lookup(
        &args[0],
        &std::env::var("OMEGA_COMPILER_PRODUCT_READER").unwrap_or_default(),
        args.get(1).map(String::as_str).unwrap_or_default(),
    ) {
        cmd.env_remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    }
    let start = std::time::Instant::now();
    let result = execute(&mut cmd, input, capture).with_context(|| format!("running {args:?}"));
    if let Some(line) = duration(args, start.elapsed().as_secs()) {
        eprintln!("{line}")
    }
    result
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e6200b75f1c55bd2493698530ebf9fd8e39ef66f1946c85f2428a1df773b6b67 Convert OS exit and signal statuses and decode process output.
pub(crate) fn checked(args: &[String], output: Output) -> Result<String> {
    if !output.status.success() {
        let code = output
            .status
            .code()
            .unwrap_or_else(|| 128 + output.status.signal().unwrap_or_default());
        return Err(anyhow::Error::new(Failure(code)).context(format!(
            "{args:?}: {} {}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(String::from_utf8(output.stdout)?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 41fbb27f5007886f2156a3bcdc62b48a673e06004c483cb05abec814c41658b7 Execute a streaming command with inherited output.
pub(crate) fn run(args: &[String], env: Option<&Environment>) -> Result<()> {
    checked(args, invoke(checkout(), args, env, None, false)?)?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 52dd36e5ad0bc4373d508667d7071dc70964aefd837a80f2f41a09415ff17f83 Capture UTF-8 command output and optional stdin.
pub(crate) fn output(
    args: &[String],
    env: Option<&Environment>,
    input: Option<&str>,
) -> Result<String> {
    checked(args, invoke(checkout(), args, env, input, true)?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fb1cf2dc90fc77765e630a627a031b3a4282c66caa60f9b2f4889955ef9b9b7e Encode the pinned workspace directory in a Lake command.
pub(crate) fn mathlib(args: &[String]) -> Names {
    let mut a = args!["lake", "-d", path("checks/mathlib")];
    a.extend_from_slice(args);
    a
}
// macOS strips DYLD_LIBRARY_PATH when Lake launches /usr/bin/env.
// Let the calling binary write Lake's environment without a system utility.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4cbafd9d2e7e8dbeaa89883f6067eabdbe99e13493e6a7b842a4e05c1e449a1c Write the inherited OS environment as raw NUL-delimited records.
pub fn print_env0() -> Result<()> {
    use std::io::Write;
    use std::os::unix::ffi::OsStrExt;
    let mut out = std::io::stdout().lock();
    for (key, value) in std::env::vars_os() {
        out.write_all(key.as_bytes())?;
        out.write_all(b"=")?;
        out.write_all(value.as_bytes())?;
        out.write_all(b"\0")?;
    }
    out.flush()?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 116ef750558b8d560cd21b1b5c807d571694bdaa74007a2edb83c5578d6f2f68 Read NUL-delimited Lake environment variables and require its Lean paths.
pub(crate) fn environment(lake: &[String]) -> Result<Environment> {
    let raw = output(
        &[lake, &argv!["env", std::env::current_exe()?, "print-env0"]].concat(),
        Some(&clean()),
        None,
    )?;
    let mut result = Environment::new();
    for row in raw.split_terminator('\0') {
        let (k, v) = row.split_once('=').context("invalid Lake environment")?;
        result.insert(k.to_owned(), v.to_owned());
    }
    ensure!(
        has_lean_paths(
            result.contains_key("LEAN"),
            result.contains_key("LEAN_PATH")
        ),
        "missing Lean environment"
    );
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc45864c27814be2af6e3885ee03dbf119a8917b12f4aa6efc8d5103d7a11f2c Read the reference workspace environment for auditing and InitPort.
pub fn audit_environment() -> Result<Environment> {
    environment(&mathlib(&[]))
}
