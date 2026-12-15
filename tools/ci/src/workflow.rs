use super::*;

// verus-boundary f427828ae835ee05ea14a0c659f86bc692bc82436c53882cf4952a8d48d435a4 Reads the audit planner JSON and cache targets and writes GitHub step outputs.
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
            (
                full,
                policy::build_needed(full, fs::metadata(targets)?.len()),
            )
        }
        _ => bail!("invalid FULL"),
    };
    output(if full { "mode=full" } else { "mode=delta" })?;
    if build {
        output("needs-build=true")?;
    }
    Ok(())
}

// verus-boundary e72cdbb21cf516d1b0226d7c72cdf5840c87446f0ecd878781e32343dac05f7e Decodes the free-space column from df output.
fn free_kib(run: &mut Run<'_>, workspace: &str) -> Result<u64> {
    let text = capture(run, "df", &["-Pk", workspace])?;
    Ok(text
        .lines()
        .nth(1)
        .and_then(|s| s.split_whitespace().nth(3))
        .context("cannot determine free space")?
        .parse()?)
}

// verus-boundary 06fe01b8029a57787133c0b114f13869a1183c3d8fe1de2684ffdd2850ed3063 Checks workspace space via df before and after disposable runner cleanup.
pub fn reserve(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let workspace = required(env, "GITHUB_WORKSPACE")?;
    if !policy::sufficient_kib(free_kib(run, workspace)?) {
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
        policy::sufficient_kib(free_kib(run, workspace)?),
        "The Lean and full Mathlib cache need 13 GiB free on the runner workspace."
    );
    Ok(())
}

// verus-boundary e4ddb1595e44793d3d4faae6d893a45348dfbcba40eb8a71626ab58182faa796 Runs Lake cache commands and reports workspace space with df.
pub fn mathlib(run: &mut Run<'_>, env: &Env) -> Result<()> {
    for args in [
        &["exe", "cache", "get"][..],
        &[
            "--no-cache",
            "--no-build",
            "build",
            "@mathlib/+Mathlib:olean",
        ],
        &["exe", "cache", "clean!"],
    ] {
        show(
            run,
            Command::new("lake")
                .current_dir("checks/mathlib")
                .args(args),
        )?;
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

// verus-boundary 992f87e12201e43900e96a60707123a467af9ccbcc1357373c6c58507a034216 Reads memory events and streams system diagnostics after audit failure.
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

// verus-boundary 5e56970d3fa0e262f3aca65ef90073bcf505f390a979f32bbd5faa16aa5fd613 Runs git diff on the pinned project and Mathlib inputs.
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
