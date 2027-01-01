//! The binary and Verus use the same decision functions. Cargo also compiles
//! the adapters that translate runner input and perform filesystem and process I/O.
#[cfg(not(verus_keep_ghost))]
use anyhow::{Context, Result, bail, ensure};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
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
mod snapshot;
#[cfg(any(test, verus_keep_ghost))]
mod tests;
mod version_scope;
mod workflow;

#[cfg(not(verus_keep_ghost))]
type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<Output> + 'a;
#[cfg(not(verus_keep_ghost))]
type Env = BTreeMap<String, String>;

// verus-boundary 261b0056c8e761f4ba28abe14ab1f0bbbd9a421f73b7ab2400608b6fef83f7eb Reads a named GitHub environment input with a missing-field diagnostic.
#[cfg(not(verus_keep_ghost))]
fn required<'a>(env: &'a Env, key: &str) -> Result<&'a str> {
    env.get(key)
        .map(String::as_str)
        .with_context(|| format!("Missing {key}"))
}

// verus-boundary f54189627091b52bf4f7b99e1abdee08fefdcdd4073132893998d34bdae9147d Appends one entry to a runner command file.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary 990f54ee6b73d745dc4c3581ec966712720fdbaab49935e4a42bfefeb79d35a8 Spawns the requested program, writes stdin and waits for its exit status.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary bf8153d01e1ba7c4cff793ad258f85ad333f22927485e657fd2fcb2f130abc65 Parses an event commit ID and reports a diagnostic for bytes rejected by hex.
#[cfg(not(verus_keep_ghost))]
fn oid(value: &str) -> Result<&str> {
    ensure!(
        policy::hex(value.as_bytes(), 40),
        "expected a full Git commit ID, got {value:?}"
    );
    Ok(value)
}

// verus-boundary c26d4ccf920b2764983623c92d53ddfaad1471b84466fa63095212bf42a624c4 Captures command output and reports failure with process diagnostics.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary 14e60f245b138b14f73816d919b7e8ed5713a8a4095478e850d8dd9593336cef Converts a captured command response to UTF-8 text.
#[cfg(not(verus_keep_ghost))]
fn capture(run: &mut Run<'_>, program: &str, args: &[&str]) -> Result<String> {
    Ok(
        String::from_utf8(checked(run, Command::new(program).args(args), b"")?)?
            .trim()
            .into(),
    )
}

// verus-boundary edcdd2ec97a3d91d1b1b035c7dcd3224c319c0584597a7239064632e7e3bf63a Streams build logs and propagates a failed command status.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary 30d5894ca59b749a6093d7ca3dc8e0e73af31c2d3a274cc81733d72bbecb028f Parses the CI command line and dispatches the selected external operation.
#[cfg(not(verus_keep_ghost))]
fn dispatch(run: &mut Run<'_>, env: &Env, args: &[&str]) -> Result<()> {
    match args {
        ["delta", path] => delta::write(run, env, Path::new(path)),
        ["library-scope", base, candidate] => {
            println!("{}", version_scope::library_scope(run, base, candidate)?);
            Ok(())
        }
        ["restore"] => cache::restore(run, env),
        ["restore-native"] => cache::restore_native(run, env, Path::new(".")),
        ["stage-native"] => cache::stage_native(run, env, Path::new(".")),
        ["accept-native", profile, tool, cache, stage] => cache::accept_native(run, profile, tool, cache, stage),
        ["fetch-compiler-product", profile, key, parent] => {
            cache::fetch_product(run, env, profile, key, Path::new(parent))
        }
        ["prepare-compiler-product", profile, key, bundle] => {
            cache::prepare_product(env, profile, key, Path::new(bundle))
        }
        ["build-key"] => snapshot::build_key(run, env),
        ["restore-build"] => snapshot::restore(run, env, Path::new(".")),
        ["stage-build"] => snapshot::pack(
            Path::new("."),
            &Path::new(required(env, "RUNNER_TEMP")?).join(snapshot::ARCHIVE),
            env,
        ),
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
        ["restore-compiler"] => workflow::restore_compiler(run, env, Path::new(".")),
        ["restore-files-compiler", source] => {
            workflow::restore_files_compiler(run, Path::new("."), source)
        }
        ["diagnostics"] => workflow::diagnostics(run, env),
        ["verify-inputs"] => workflow::verify_inputs(run),
        _ => bail!(
            "usage: omega-ci delta PATH | library-scope BASE CANDIDATE | build-key | restore-build | stage-build | restore | prepare-upload | gate | publish DIR | install-lean | build (--public | DIR) | scope | reserve-disk | mathlib-cache | restore-compiler | restore-files-compiler SOURCE | restore-native | stage-native | fetch-compiler-product PROFILE KEY PARENT | prepare-compiler-product PROFILE KEY BUNDLE | diagnostics | verify-inputs"
        ),
    }
}

// verus-boundary 36b3aeec35510755839134098b16dc46b5e4fd3d4bc6e82800363db8d3219a61 Reads process arguments and the output path and maps failures to process exit codes.
#[cfg(not(verus_keep_ghost))]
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
