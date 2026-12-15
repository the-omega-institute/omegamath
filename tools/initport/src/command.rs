use super::*;
use std::process::{Command, Output};
#[cfg(not(test))]
use std::{io::Write, process::Stdio, time::Duration};
#[cfg(not(test))]
use wait_timeout::ChildExt;

macro_rules! cmd {
    ($program:expr $(, $arg:expr)* $(,)?) => {{
        let mut command = $crate::command::Call::new($program);
        $(command.arg($arg);)*
        command
    }};
}

pub struct Call {
    pub command: Command,
    pub stdin: Option<String>,
    pub timeout: Option<u64>,
}
impl Call {
    // verus-boundary 57d17f939acd223654cc325f607965c3e58218c95317e69a9966b721f06bb45e Create a std::process command from an OS-native program path
    pub fn new(program: impl AsRef<std::ffi::OsStr>) -> Self {
        Self {
            command: Command::new(program),
            stdin: None,
            timeout: None,
        }
    }
    // verus-boundary e95b2672e5eed7f2a4b993e6b7c05292ad64d6ba329ba38bc6c8430990c7617a Pass one OS string argument to the subprocess builder
    pub fn arg(&mut self, value: impl AsRef<std::ffi::OsStr>) -> &mut Self {
        self.command.arg(value);
        self
    }
    // verus-boundary 5892b60197c4d78cde7093b95747b01799c82fabaa0bb94940edc31597482146 Pass a sequence of OS string arguments to the subprocess builder
    pub fn args<I: IntoIterator<Item = impl AsRef<std::ffi::OsStr>>>(
        &mut self,
        args: I,
    ) -> &mut Self {
        self.command.args(args);
        self
    }
    // verus-boundary 5bc679fa9946fea00b9f8c1b722a18ae43dbcf09a0d27a0f3b890e43026bd709 Bind a subprocess environment variable without changing the parent environment
    pub fn env(&mut self, key: &str, value: impl AsRef<std::ffi::OsStr>) -> &mut Self {
        self.command.env(key, value);
        self
    }
    // verus-boundary fe666f425aeb8b541fe10ed2641808a87f3ae8600beac44cd9aeb25c23ea4a3b Buffer Lean source for the child stdin pipe
    pub fn input(&mut self, source: impl Into<String>) -> &mut Self {
        self.stdin = Some(source.into());
        self
    }

    #[cfg(not(test))]
    // verus-boundary 6de9d8b96108cc087cef3916e6fb0251c908cbd5e911857ce828e428f2457fd7 Spawn, drain pipes, enforce timeout, kill and reap children
    pub fn output(&mut self) -> Result<Output> {
        let c = &mut self.command;
        c.stdout(Stdio::piped()).stderr(Stdio::piped());
        if self.stdin.is_some() {
            c.stdin(Stdio::piped());
        }
        let mut child = c.spawn().with_context(|| format!("{c:?}"))?;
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
                        bail!("command timed out after {limit}s: {c:?}");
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
                if output.status.success() {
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

    // verus-boundary b56fb517ebc270b7f615e7792f33dade5f2f0364d67830ac1ca0ed131c7e9446 Decode subprocess output and propagate exit status and diagnostics
    pub fn checked(&mut self) -> Result<String> {
        let output = self.output()?;
        let text = String::from_utf8_lossy(&output.stdout);
        let err = String::from_utf8_lossy(&output.stderr);
        ensure!(
            output.status.success(),
            "{:?} failed ({}):\n{text}{err}",
            self.command,
            output.status
        );
        eprint!("{err}");
        Ok(text.into_owned())
    }
    // verus-boundary 98882859491dea0e1c7e85273d4df8eb4c13bca0d5002251ea67d469ee9c75f1 Forward checked child output to the invoking terminal
    pub fn run(&mut self) -> Result<()> {
        print!("{}", self.checked()?);
        Ok(())
    }
    // verus-boundary 6a383f6ad62419c302074f6277510ee75652fc3569f920365c62bea998e6f325 Write child output to audit files and relay failure status
    pub fn log(&mut self, path: &Path) -> Result<()> {
        let output = self.output()?;
        let log = [output.stdout, output.stderr].concat();
        fs::write(path, &log)?;
        print!("{}", String::from_utf8_lossy(&log));
        ensure!(
            output.status.success(),
            "{:?}: {}",
            self.command,
            output.status
        );
        Ok(())
    }
}

// verus-boundary cd031f976c4b37ecf8c03f0d9c3ac0738442c03ec3113fcd4c0c0e723c9f3b1f Configure the Lake subprocess for the selected working directory
pub fn lake(reference: bool) -> Call {
    let mut command = Call::new("lake");
    if reference {
        command.args(["-d", "checks/mathlib"]);
    }
    command
}
// verus-boundary a784bfd655c7b710e169ad319ecf8c8fe2a37feb23456d0ea71a26b17ea07923 Resolve the Lean helper filename and compose the Lake invocation
pub fn helper(reference: bool, program: &str) -> Call {
    let mut command = lake(reference);
    command
        .args(["env", "lean", "--run"])
        .arg(here(&format!("{program}.lean")));
    command
}
