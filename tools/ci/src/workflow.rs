#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn build_needed(full: bool, cache_size: u64) -> (needed: bool)
    ensures needed == (full || cache_size > 0),
{
    full || cache_size > 0
}

pub fn sufficient_kib(free: u64) -> (ok: bool)
    ensures ok == (free >= 13631488),
{
    free >= 13 * 1024 * 1024
}

pub fn fetch_mathlib(status: u8) -> (fetch: Option<bool>)
    ensures fetch == (if status == 0 { Some(false) }
                      else if status == 3 { Some(true) } else { None }),
{
    match status {
        0 => Some(false),
        3 => Some(true),
        _ => None,
    }
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;

// verus-boundary 814d51256d43bc50e991a200d223f0c3fdb39645bd0377f04ecfd09ed4c603a1 Reads the audit planner JSON and cache targets and writes GitHub step outputs.
#[cfg(not(verus_keep_ghost))]
pub fn scope(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let output = |line: &str| append(env, "GITHUB_OUTPUT", line);
    let (full, build) = match required(env, "FULL")? {
        "true" => {
            output("report-file=.lake/build/omega-checks/official-axioms.json")?;
            (true, true)
        }
        "false" => {
            let temp = Path::new(required(env, "RUNNER_TEMP")?);
            let scope = temp.join("omega-scope.json");
            let targets = temp.join("omega-cache-targets");
            show(
                run,
                Command::new(required(env, "OMEGA_AUDIT")?)
                    .args(["check", "--changed"])
                    .arg(temp.join("omega-changed-paths"))
                    .arg("--write-scope")
                    .arg(&scope)
                    .arg("--cache-targets")
                    .arg(&targets),
            )?;
            let plan: Value = serde_json::from_slice(&fs::read(scope)?)?;
            let full = !plan["shared"]
                .as_array()
                .context("missing shared inputs")?
                .is_empty();
            (full, build_needed(full, fs::metadata(targets)?.len()))
        }
        _ => bail!("invalid FULL"),
    };
    output(if full { "mode=full" } else { "mode=delta" })?;
    if build {
        output("needs-build=true")?;
    }
    Ok(())
}

// verus-boundary e1b3d184883bc35acaeea513e016ccf27ea39f0e8dbf0fdc5b444e8029345fc3 Decodes the free-space column from df output.
#[cfg(not(verus_keep_ghost))]
fn free_kib(run: &mut Run<'_>, workspace: &str) -> Result<u64> {
    let text = capture(run, "df", &["-Pk", workspace])?;
    Ok(text
        .lines()
        .nth(1)
        .and_then(|s| s.split_whitespace().nth(3))
        .context("cannot determine free space")?
        .parse()?)
}

// verus-boundary 1982d3185da27689230a5182b8f6474cc95e21cc3f03acd9499281d2e4bd0657 Checks workspace space via df before and after disposable runner cleanup.
#[cfg(not(verus_keep_ghost))]
pub fn reserve(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let workspace = required(env, "GITHUB_WORKSPACE")?;
    if !sufficient_kib(free_kib(run, workspace)?) {
        ensure!(
            required(env, "RUNNER_ENVIRONMENT")? == "github-hosted",
            "Cleanup only permitted on a disposable hosted runner"
        );
        show(
            run,
            Command::new("sudo").args(["rm", "-rf", "--", "/usr/local/lib/android/sdk"]),
        )?;
    }
    show(
        run,
        Command::new("df").args([
            "-h",
            workspace,
            required(env, "RUNNER_TEMP")?,
            required(env, "HOME")?,
        ]),
    )?;
    ensure!(
        sufficient_kib(free_kib(run, workspace)?),
        "The Lean and full Mathlib cache need 13 GiB free on the runner workspace."
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
struct ComparisonLake<'a, 'b>(&'a mut Run<'b>);

#[cfg(not(verus_keep_ghost))]
impl lean_build_cache::Lake for ComparisonLake<'_, '_> {
    // verus-boundary e25226fdcb2e29c3700298cb4bd410a312dda0326406f0b641db19c4e3358312 Runs the shared Lake request in the comparison workspace with its deadline.
    fn run(&mut self, request: lean_build_cache::Request<'_>) -> lean_build_cache::Observation {
        use lean_build_cache::Observation;
        let mut command = Command::new("timeout");
        command
            .arg(request.timeout_secs.to_string())
            .arg(request.program)
            .args(request.args)
            .current_dir("checks/mathlib")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        match (self.0)(&mut command, b"") {
            Ok(out) if out.status.code() == Some(124) => Observation::Timeout,
            Ok(out) => {
                Observation::Exited(out.status.code().map(i64::from), out.stdout, out.stderr)
            }
            Err(err) => Observation::Io(err.to_string().into_bytes()),
        }
    }
}

// verus-boundary 1e36b5e42aeb998e088d32911c0ee5bfe8f2ee948437eada181060e2d0bfb917 Inspects restored Mathlib targets, fetches missing outputs and verifies the exact comparison facet.
#[cfg(not(verus_keep_ghost))]
pub fn mathlib(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let fetch = if env
        .get("OMEGA_MATHLIB_RESTORED")
        .is_some_and(|s| s == "true")
    {
        let report = lean_build_cache::probe("Mathlib", &mut ComparisonLake(run));
        report.write_to(std::io::stdout(), std::io::stderr())?;
        let status = report.status().1;
        fetch_mathlib(status).with_context(|| format!("Mathlib cache probe failed ({status})"))?
    } else {
        true
    };
    let lake = |args: &[&str]| {
        let mut cmd = Command::new("lake");
        cmd.current_dir("checks/mathlib").args(args);
        cmd
    };
    if fetch {
        show(run, &mut lake(&["exe", "cache", "get"]))?;
    }
    show(
        run,
        &mut lake(&[
            "--no-cache",
            "--no-build",
            "build",
            "@mathlib/+Mathlib:olean",
        ]),
    )?;
    if fetch {
        show(run, &mut lake(&["exe", "cache", "clean!"]))?;
    }
    show(
        run,
        Command::new("df").args([
            "-h",
            required(env, "GITHUB_WORKSPACE")?,
            required(env, "RUNNER_TEMP")?,
        ]),
    )
}

// verus-boundary df6222091090305ff35d985e127aaff2e068226c8be6b9e4a33e1915e6987872 Reads memory events and streams system diagnostics after audit failure.
#[cfg(not(verus_keep_ghost))]
pub fn diagnostics(run: &mut Run<'_>, env: &Env) -> Result<()> {
    show(
        run,
        Command::new("df").args(["-h", required(env, "GITHUB_WORKSPACE")?]),
    )?;
    show(run, Command::new("free").arg("-h"))?;
    if let Ok(events) = fs::read_to_string("/sys/fs/cgroup/memory.events") {
        print!("{events}");
    }
    for args in [
        &[
            "-k",
            "--no-pager",
            "-n",
            "30",
            "--grep=Out of memory|Killed process|oom-kill",
        ][..],
        &["-u", "systemd-oomd", "--no-pager", "-n", "15"],
    ] {
        if let Err(e) = show(
            run,
            Command::new("sudo")
                .args(["-n", "journalctl", "-b"])
                .args(args),
        ) {
            eprintln!("{e}");
        }
    }
    Ok(())
}

// verus-boundary 46b35b63b807f80cc9fa6ade5e8901d38c33e25287feb7b9605a63157a845ed5 Runs git diff on the pinned project and Mathlib inputs.
#[cfg(not(verus_keep_ghost))]
pub fn verify_inputs(run: &mut Run<'_>) -> Result<()> {
    show(
        run,
        Command::new("git").args([
            "diff",
            "--exit-code",
            "HEAD",
            "--",
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "checks/mathlib/lean-toolchain",
            "checks/mathlib/lakefile.toml",
            "checks/mathlib/lake-manifest.json",
        ]),
    )
}
