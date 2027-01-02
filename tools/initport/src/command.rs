#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Output};
#[cfg(not(any(verus_keep_ghost, test)))]
use std::{io::Write, process::Stdio, time::Duration};
#[cfg(not(any(verus_keep_ghost, test)))]
use wait_timeout::ChildExt;

#[cfg(not(verus_keep_ghost))]
macro_rules! cmd {
    ($program:expr $(, $arg:expr)* $(,)?) => {{
        let mut command = $crate::command::Call::new($program);
        $(command.arg($arg);)*
        command
    }};
}

#[cfg(not(verus_keep_ghost))]
pub struct Call {
    pub command: Command,
    pub stdin: Option<String>,
    pub timeout: Option<u64>,
}
#[cfg(not(verus_keep_ghost))]
impl Call {
    // verus-boundary 18d02fc20f4edbdd82b288481223ede5f5c22cdefce90f65605558fe47c41de5 Create a std::process command from an OS-native program path
    pub fn new(program: impl AsRef<std::ffi::OsStr>) -> Self {
        Self {
            command: Command::new(program),
            stdin: None,
            timeout: None,
        }
    }
    // verus-boundary 34db9f3350a9f20665f6094bd62ca8ac767ee59e63a49b4dea63c45a3e6732fe Pass one OS string argument to the subprocess builder
    pub fn arg(&mut self, value: impl AsRef<std::ffi::OsStr>) -> &mut Self {
        self.command.arg(value);
        self
    }
    // verus-boundary 846637df77ea9b9c80cf49e84185cfe9b315066c2201f7251e359b72c911f729 Pass a sequence of OS string arguments to the subprocess builder
    pub fn args<I: IntoIterator<Item = impl AsRef<std::ffi::OsStr>>>(
        &mut self,
        args: I,
    ) -> &mut Self {
        self.command.args(args);
        self
    }
    // verus-boundary 7b58aff3593545c28f872345d3ef4a71f5bfb3cee88bdc0d9b76ab65ad50b93f Bind a subprocess environment variable without changing the parent environment
    pub fn env(&mut self, key: &str, value: impl AsRef<std::ffi::OsStr>) -> &mut Self {
        self.command.env(key, value);
        self
    }
    // verus-boundary 8bd65a2090d61bf0e815a1d6b19429b8e8ffa2423768afa7ba5615febc20fb4b Buffer Lean source for the child stdin pipe
    pub fn input(&mut self, source: impl Into<String>) -> &mut Self {
        self.stdin = Some(source.into());
        self
    }

    #[cfg(not(test))]
    // verus-boundary 644fe0adc50efea79d8c1843fd069912100a14b63dc4f6ee6c1df4e083963f0c Spawn, drain pipes, enforce timeout, kill and reap children
    pub fn output(&mut self) -> Result<Output> {
        let c = &mut self.command;
        c.stdout(Stdio::piped()).stderr(Stdio::piped());
        if self.stdin.is_some() {
            c.stdin(Stdio::piped());
        }
        let mut child = c
            .spawn()
            .with_context(|| format!("running {:?} {:?}", c.get_program(), c.get_args()))?;
        // Drain output concurrently with writes. A verbose failure must never
        // block either side of the pipe while the other waits for EOF.
        std::thread::scope(|s| {
            let writer = child
                .stdin
                .take()
                .zip(self.stdin.take())
                .map(|(mut pipe, source)| s.spawn(move || pipe.write_all(source.as_bytes())));
            let output = if let Some(limit) = self.timeout {
                let read = |mut pipe: Box<dyn std::io::Read + Send>| -> std::io::Result<Vec<u8>> {
                    let mut bytes = Vec::new();
                    pipe.read_to_end(&mut bytes)?;
                    Ok(bytes)
                };
                let stdout = child.stdout.take().unwrap();
                let stderr = child.stderr.take().unwrap();
                let out = s.spawn(move || read(Box::new(stdout)));
                let err = s.spawn(move || read(Box::new(stderr)));
                let status = match child.wait_timeout(Duration::from_secs(limit)) {
                    Ok(Some(status)) => status,
                    failed => {
                        let _ = child.kill();
                        child.wait()?;
                        failed?;
                        bail!(
                            "command timed out after {limit}s: {:?} {:?}",
                            c.get_program(),
                            c.get_args()
                        );
                    }
                };
                Output {
                    status,
                    stdout: out.join().unwrap()?,
                    stderr: err.join().unwrap()?,
                }
            } else {
                child.wait_with_output()?
            };
            if let Some(w) = writer {
                let written = w.join().unwrap();
                if propagate_write_error(output.status.success(), written.is_err()) {
                    written?;
                }
            }
            Ok(output)
        })
    }

    #[cfg(test)]
    pub fn output(&mut self) -> Result<Output> {
        crate::tests::mock(self)
    }

    // verus-boundary cafddcc1c62c09d09138a812bf7aa85f8cf09b16557b7c236969b84e41c89d13 Preserve the compiler status and both streams when a negative client fails to finish
    pub fn rejection(&mut self) -> Result<Output> {
        let output = self.output()?;
        ensure!(
            rejection_exit(output.status.code()),
            "expected rejection from {:?} {:?}, got {}:\n{}{}",
            self.command.get_program(),
            self.command.get_args(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(output)
    }

    // verus-boundary 7475028915fb0ffafabe023e6bfa7f60dd4df54795095ca5e33dd04ec1cb9e8a Decode subprocess output and propagate exit status and diagnostics
    pub fn checked(&mut self) -> Result<String> {
        let output = self.output()?;
        let text = String::from_utf8_lossy(&output.stdout);
        let err = String::from_utf8_lossy(&output.stderr);
        ensure!(
            output.status.success(),
            "{:?} {:?} failed ({}):\n{text}{err}",
            self.command.get_program(),
            self.command.get_args(),
            output.status
        );
        eprint!("{err}");
        Ok(text.into_owned())
    }
    // verus-boundary a3fdaf8f7d485ec3fc42c2b912e8d8dfcee020647f2bbd515defcd88d2e9bd6a Forward checked child output to the invoking terminal
    pub fn run(&mut self) -> Result<()> {
        print!("{}", self.checked()?);
        Ok(())
    }
    // verus-boundary f331d9b26f04ff9aa0b944f5095c0e477cb1850a66b179f95eb1f71d6fc94d9b Write child output to audit files and relay failure status
    pub fn log(&mut self, path: &Path) -> Result<()> {
        let output = self.output()?;
        let log = [output.stdout, output.stderr].concat();
        fs::write(path, &log)?;
        print!("{}", String::from_utf8_lossy(&log));
        ensure!(
            output.status.success(),
            "{:?} {:?}: {}",
            self.command.get_program(),
            self.command.get_args(),
            output.status
        );
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary de4a7fe2beb78afd77c73695a6c7b0e934956a7029288795aa351007d8469126 Configure the Lake subprocess for the selected working directory
pub fn lake(reference: bool) -> Call {
    let mut command = Call::new("lake");
    if reference {
        command.args(["-d", "checks/mathlib"]);
    }
    command
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 62057730fdb20e0e9640786665a5a4d682c2d5efa42bc3e5e9ee32fb3c7dbf6a Build the root auditor alongside the requested generation prerequisites using the accepted root auditor cache when available.
pub fn root_auditor(targets: &[&str]) -> Call {
    let mut command = cmd!("lake", "build", "omegaAudit");
    command.args(targets);
    if let Some(environment) = omega_audit::root_native_environment("omegaAudit") {
        command.command.env_clear().envs(environment);
    }
    command
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9bbb5d4c750d7b09e8598e954234ea8906a7188873e99a22ec208a8eb607f74b Resolve the Lean helper filename and compose the Lake invocation
pub fn helper(reference: bool, program: &str) -> Call {
    let mut command = lake(reference);
    command
        .args(["env", "lean", "--run"])
        .arg(here(&format!("{program}.lean")));
    command
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A signal can interrupt Lean after it has already printed the expected error.
pub fn rejection_exit(code: Option<i32>) -> (ok: bool)
    ensures ok == match code { Some(c) => c != 0, None => false },
{
    match code { Some(c) => c != 0, None => false }
}

/// A failed child owns the diagnostic even if its stdin pipe also closed.
pub fn propagate_write_error(success: bool, write_failed: bool) -> (propagate: bool)
    ensures propagate == (success && write_failed),
{
    success && write_failed
}
}
