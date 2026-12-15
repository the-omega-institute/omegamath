use super::*;
use std::os::unix::process::ExitStatusExt;
use std::process::{Command, Output};

macro_rules! argv {
    ($($v:expr),* $(,)?)=> { [$(text($v)),*] };
}

macro_rules! args {
    ($($v:expr),* $(,)?)=> { vec![$(text($v)),*] };
}

// verus-boundary 2e4991dc9092b24f9505cbf91b3ce846d7cec3e0ee332b736d67f8677ee34c23 Filter inherited OS variables before invoking Lean and Lake.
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

#[derive(Debug)]
pub struct Failure(pub i32);
impl std::fmt::Display for Failure {
    // verus-boundary 8c0ee573c405b67165bf30806425e484d64babca6ffcf159e6952d8553bcd298 Format the child exit status for the Rust error stream.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "command failed with status {}", self.0)
    }
}
impl std::error::Error for Failure {}

#[cfg(test)]
pub(crate) type Mock = Box<dyn FnMut(&Command, Option<&str>) -> Result<Output>>;
#[cfg(test)]
thread_local! {pub(crate) static MOCK:std::cell::RefCell<Option<Mock>>=const{std::cell::RefCell::new(None)};}

#[cfg(not(test))]
// verus-boundary bd683260aad38ef7938d96ebcca06fc97151e87bf0ddef9f1313274992b55902 Spawn the external command and drain its input and output concurrently.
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

// verus-boundary 1abeacceb0268d2cdebb85e5fe55bf24c38fa046fc0c87c01f04f989cf85f86f Set process cwd and explicit environment for a command invocation.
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
    execute(&mut cmd, input, capture).with_context(|| format!("running {args:?}"))
}

// verus-boundary c9634a60fd0fe745f2354f8ccf4399ee435804bc9d0003ab784d6214a7c1d2ce Convert OS exit and signal statuses and decode process output.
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
// verus-boundary c610f3ddd7d67bc4ecd8b23a2ac61af12c08aaa2d83f282cf1043bd6fa608f66 Execute a streaming command with inherited output.
pub(crate) fn run(args: &[String], env: Option<&Environment>) -> Result<()> {
    checked(args, invoke(checkout(), args, env, None, false)?)?;
    Ok(())
}
// verus-boundary ea475dd012d2bee993c47949725351466e5450f6b80cee019efa97d9766743f3 Capture UTF-8 command output and optional stdin.
pub(crate) fn output(
    args: &[String],
    env: Option<&Environment>,
    input: Option<&str>,
) -> Result<String> {
    checked(args, invoke(checkout(), args, env, input, true)?)
}
// verus-boundary 528c0949666b41d40bffcb5d85701c417b27b32d18638ce053d963b07990c394 Encode the pinned workspace directory in a Lake command.
pub(crate) fn mathlib(args: &[String]) -> Names {
    let mut a = args!["lake", "-d", path("checks/mathlib")];
    a.extend_from_slice(args);
    a
}
// verus-boundary dcb379279e560e4cecd9e2854780e13e4a4ae456c010acbdf301031746650b61 Read NUL-delimited Lake environment variables and require its Lean paths.
pub(crate) fn environment(lake: &[String]) -> Result<Environment> {
    let raw = output(
        &[lake, &argv!["env", "printenv", "-0"]].concat(),
        Some(&clean()),
        None,
    )?;
    let mut result = Environment::new();
    for row in raw.split_terminator('\0') {
        let (k, v) = row.split_once('=').context("invalid Lake environment")?;
        result.insert(k.to_owned(), v.to_owned());
    }
    ensure!(
        result.contains_key("LEAN") && result.contains_key("LEAN_PATH"),
        "missing Lean environment"
    );
    Ok(result)
}

// verus-boundary 460b29057d4c9a0826392343371c912b1d68c114cc40cda30e8480e15db50537 Read the reference workspace environment for auditing and InitPort.
pub fn audit_environment() -> Result<Environment> {
    environment(&mathlib(&[]))
}
