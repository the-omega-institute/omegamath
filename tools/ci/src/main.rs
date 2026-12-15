use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

mod build;
mod cache;
mod delta;
mod policy;
mod release;
#[cfg(test)]
mod tests;
mod workflow;

type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<Output> + 'a;
type Env = BTreeMap<String, String>;

// verus-boundary bd94f8fc16ab6261f29a92f11367f575e7457a46eba14a5058bfa8a4e809b9c3 Reads a named GitHub environment input with a missing-field diagnostic.
fn required<'a>(env: &'a Env, key: &str) -> Result<&'a str> {
    env.get(key)
        .map(String::as_str)
        .with_context(|| format!("Missing {key}"))
}

// verus-boundary b9944a303cb58cbfaa7c6e55a7723a2c8dbbd5f4c5a9fdae4270130aebafac62 Appends one entry to a runner command file.
fn append(env: &Env, key: &str, line: &str) -> Result<()> {
    ensure!(!line.contains(['\r', '\n']), "Invalid {key} line");
    writeln!(
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(required(env, key)?)?,
        "{line}"
    )?;
    Ok(())
}

// verus-boundary fe30d97b62c01777042f626e1307b56ef33d6cfbd71bcfa1a6ec539aa00b0d54 Spawns the requested program, writes stdin and waits for its exit status.
fn execute(cmd: &mut Command, input: &[u8]) -> Result<Output> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .spawn()
        .with_context(|| format!("Starting {:?}", cmd.get_program()))?;
    let write = child.stdin.take().unwrap().write_all(input);
    let output = child.wait_with_output()?;
    if output.status.success() {
        write?;
    }
    Ok(output)
}

// verus-boundary f717e01621bf34adb2c03f9465728719842a261cace6b9caf75c086d25da5440 Captures command output and reports failure with process diagnostics.
fn checked(run: &mut Run<'_>, cmd: &mut Command, stdin: &[u8]) -> Result<Vec<u8>> {
    let out = run(cmd.stdout(Stdio::piped()), stdin)?;
    if !out.status.success() {
        std::io::stderr().write_all(&out.stdout)?;
        bail!(
            "{:?} failed with {} {}",
            cmd.get_program(),
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(out.stdout)
}

// verus-boundary 7ed4fc49913edf522a691dc0f539bd4911b79feeb4dc8197a03cda88c9234f28 Converts a captured command response to UTF-8 text.
fn capture(run: &mut Run<'_>, program: &str, args: &[&str]) -> Result<String> {
    Ok(
        String::from_utf8(checked(run, Command::new(program).args(args), b"")?)?
            .trim()
            .into(),
    )
}

// verus-boundary addaa2895bd43a7f907632c986b83928c1ad5ddf59c8f9c69ec2b22054a260a7 Streams build logs and propagates a failed command status.
fn show(run: &mut Run<'_>, cmd: &mut Command) -> Result<()> {
    let output = run(cmd.stdout(Stdio::inherit()), b"")?;
    ensure!(
        output.status.success(),
        "{:?} failed with {} {}",
        cmd.get_program(),
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(())
}

// verus-boundary 7ec0ca7bd1abacf1bfe750c3fef29db148f1f45e2467808c596435c9651fc21b Parses the CI command line and dispatches the selected external operation.
fn dispatch(run: &mut Run<'_>, env: &Env, args: &[&str]) -> Result<()> {
    match args {
        ["delta", path] => delta::write(run, env, Path::new(path)),
        ["restore"] => cache::restore(run, env),
        ["prepare-upload"] => cache::prepare(env),
        ["gate"] => release::gate(run, env),
        ["publish", dir] => release::publish(run, env, Path::new(dir)),
        ["install-lean"] => build::install(run, env, Path::new("lean-toolchain")),
        ["build", output] => build::offline(run, env, output),
        ["offline-smoke", output, temp] => {
            build::smoke(run, Path::new("."), output, Path::new(temp))
        }
        ["scope"] => workflow::scope(run, env),
        ["reserve-disk"] => workflow::reserve(run, env),
        ["mathlib-cache"] => workflow::mathlib(run, env),
        ["diagnostics"] => workflow::diagnostics(run, env),
        ["verify-inputs"] => workflow::verify_inputs(run),
        _ => bail!(
            "usage: omega-ci delta PATH | restore | prepare-upload | gate | publish DIR | install-lean | build (--public | DIR) | scope | reserve-disk | mathlib-cache | diagnostics | verify-inputs"
        ),
    }
}

// verus-boundary b2f4a84d1b5cb6532761ff92592f571ab1b271be256000cf652f0bb0f0346c0e Reads process arguments and the output path and maps failures to process exit codes.
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    if let ["build", output] = args.as_slice() {
        let path = Path::new(output);
        if *output != "--public" && (!path.is_absolute() || path.symlink_metadata().is_ok()) {
            eprintln!("Pass --public or a new absolute output directory.");
            std::process::exit(2);
        }
    }
    if let Err(error) = dispatch(&mut execute, &std::env::vars().collect(), &args) {
        eprintln!("omega-ci: {error:#}");
        std::process::exit(
            if matches!(args.first(), Some(&"delta")) || args.is_empty() {
                2
            } else {
                1
            },
        );
    }
}
