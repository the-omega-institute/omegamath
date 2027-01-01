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

pub fn compiler_index_available(status: i32) -> (available: Option<bool>)
    ensures available == (if status == 0 { Some(true) }
                          else if status == 2 { Some(false) } else { None }),
{
    match status {
        0 => Some(true),
        2 => Some(false),
        _ => None,
    }
}

pub fn compiler_cache_mode(release_only: bool) -> (mode: (&'static str, &'static str))
    ensures mode.0@ == (if release_only { "none"@ } else { "read"@ }),
            mode.1@ == (if release_only { "0"@ } else { "1"@ }),
{
    if release_only { ("none", "0") } else { ("read", "1") }
}

pub fn compiler_install_available(status: Option<i32>) -> (available: Option<bool>)
    ensures available == if status is Some { Some(status->Some_0 == 0) } else { None },
{
    match status {
        Some(code) => Some(code == 0),
        None => None,
    }
}

pub fn compiler_index_miss(release_only: bool, status: Option<i32>) -> (optional: bool)
    ensures optional == (status == Some(2) || (release_only && status == Some(1))),
{
    status == Some(2) || (release_only && status == Some(1))
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;

// verus-boundary d4675e97d72b8d8d5a0e05867159c149db8b33042e186cbc2453cccf835f95f6 Reads the audit planner JSON and cache targets and writes GitHub step outputs.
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
            if !full
                && !plan["library"]
                    .as_array()
                    .context("missing library scope")?
                    .is_empty()
            {
                output("root-auditor=true")?;
            }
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

// verus-boundary d6d2edb52c4934bafb325a7f78584c47d462b6a6d87d1774d47c7e126a0a20d1 Runs the pinned compiler reader with read-only credentials and records the restored module names.
#[cfg(not(verus_keep_ghost))]
pub fn restore_compiler(run: &mut Run<'_>, env: &Env, root: &Path) -> Result<()> {
    let reader = required(env, "PUBLISHER")?;
    let release_only = env
        .get("OMEGA_COMPILER_RELEASE_ONLY")
        .is_some_and(|value| value == "true");
    let (actions, modules) = compiler_cache_mode(release_only);
    let temp = Path::new(required(env, "RUNNER_TEMP")?);
    let command = |args: &[&str]| {
        let mut command = Command::new(reader);
        command
            .current_dir(root)
            .args(args)
            .env("LEAN_MODULE_ACTIONS_CACHE", modules)
            .env("STRATALINT_CACHE_WRITES", "false")
            .env("ACTIONS_CACHE_MODE", actions)
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH")
            .stdout(Stdio::piped());
        if release_only {
            command
                .env("GH_CONFIG_DIR", temp)
                .env("XDG_STATE_HOME", temp)
                .env_remove("GH_TOKEN")
                .env_remove("GITHUB_TOKEN")
                .env_remove("GH_ENTERPRISE_TOKEN")
                .env_remove("GITHUB_ENTERPRISE_TOKEN");
        }
        command
    };
    let restore = required(env, "OMEGA_ROOT_RESTORE")? == "true";
    let keys: Value =
        serde_json::from_slice(&checked(run, &mut command(&["compiler-source-keys"]), b"")?)?;
    let roots: std::collections::BTreeSet<String> = serde_json::from_value(keys["roots"].clone())?;
    ensure!(
        !roots.is_empty()
            && roots
                .iter()
                .all(|name| !name.is_empty() && !name.chars().any(char::is_whitespace)),
        "invalid root compiler targets"
    );
    println!(
        "Omega root compiler graph: {} roots, {} targets",
        roots.len(),
        keys["targets"]
            .as_object()
            .context("missing compiler keys")?
            .len()
    );
    let roots = if restore && required(env, "OMEGA_ROOT_SCOPE")? == "delta" {
        let requested = fs::read_to_string(temp.join("omega-cache-targets"))?;
        roots
            .into_iter()
            .filter(|name| requested.lines().any(|line| line == name))
            .collect()
    } else {
        roots
    };
    if roots.is_empty() {
        println!("No affected published root compiler targets");
        return Ok(());
    }
    let response = run(&mut command(&["read-published-index", "compiler"]), b"")?;
    if compiler_index_miss(release_only, response.status.code()) {
        println!("No usable published Omega root compiler index ({})", response.status);
        std::io::stderr().write_all(&response.stderr)?;
        return Ok(());
    }
    ensure!(
        response.status.success(),
        "Cannot read the published compiler index ({}): {}",
        response.status,
        String::from_utf8_lossy(&response.stderr)
    );
    let index: Value = serde_json::from_slice(&response.stdout)?;
    let version = index["version"]
        .as_str()
        .context("missing compiler version")?;
    let source = version
        .strip_prefix("lean-modules-")
        .context("invalid compiler tag")?;
    ensure!(
        policy::hex(source.as_bytes(), 40),
        "invalid compiler source"
    );
    if !restore {
        println!("Omega published root compiler index: {version}");
        return Ok(());
    }
    ensure!(
        !root.join(".lake/build").try_exists()?,
        "root compiler restoration requires an empty build directory"
    );
    let targets = temp.join("omega-root-cache-targets");
    fs::write(
        &targets,
        roots
            .iter()
            .map(|name| format!("{name}\n"))
            .collect::<String>(),
    )?;
    let response = run(
        command(&["restore-published-compiler", version]).arg(targets),
        b"",
    )?;
    match compiler_index_available(response.status.code().unwrap_or(-1)) {
        Some(false) => {
            println!("Published root compiler index is no longer available");
            ensure!(
                !root.join(".lake/build").try_exists()?,
                "missing index left compiler outputs"
            );
            return Ok(());
        }
        Some(true) => (),
        None => bail!(
            "Root compiler restore failed ({}): {}",
            response.status,
            String::from_utf8_lossy(&response.stderr)
        ),
    }
    let report: Value = serde_json::from_slice(&response.stdout)?;
    ensure!(
        report["version"] == version,
        "compiler restore returned another version"
    );
    for field in ["restored", "seeded", "conflicts"] {
        ensure!(
            report[field]
                .as_array()
                .is_some_and(|list| list.iter().all(Value::is_string)),
            "invalid compiler restore result: {field}"
        );
    }
    println!("Omega root compiler restore: {report}");
    ensure!(
        report["conflicts"].as_array().unwrap().is_empty(),
        "compiler restore has conflicts"
    );
    ensure!(
        report["seeded"].as_array().unwrap().is_empty(),
        "unexpected Lake seed without seed option"
    );
    let restored = report["restored"].as_array().unwrap();
    if !restored.is_empty() {
        let output = run(
            Command::new("lake")
                .current_dir(root)
                .args(["--no-cache", "--no-build", "build"])
                .args(
                    restored
                        .iter()
                        .map(|name| format!("+{}:olean", name.as_str().unwrap())),
                )
                .env_remove("LEAN_PATH")
                .env_remove("LEAN_SRC_PATH")
                .stdout(Stdio::inherit()),
            b"",
        )?;
        match output.status.code() {
            Some(0) => println!("Lake accepted {} restored root modules", restored.len()),
            Some(3) => println!(
                "Lake requires further compilation after restoring {} root modules",
                restored.len()
            ),
            _ => bail!(
                "Lake could not verify restored root modules ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ),
        }
    }
    Ok(())
}

// verus-boundary 27fb70ec493556ab308cab0f7a19dca6b278b20e3e8a69ab0caac8048c9bdc65 Installs the fixed compiler reader from source into private scratch and invokes the read-only Release and Lake boundary.
#[cfg(not(verus_keep_ghost))]
pub fn restore_files_compiler(run: &mut Run<'_>, root: &Path, source: &str) -> Result<()> {
    oid(source)?;
    ensure!(
        !root.join(".lake/build").try_exists()?,
        "root compiler restoration requires an empty build directory"
    );
    let state = root.join(".chrono-harness/state").canonicalize()?;
    let temp = tempfile::Builder::new()
        .prefix("files-compiler-")
        .tempdir_in(state)?;
    let work = temp.path();
    let program = "trureturing-compiler-publication";
    let install = run(
        Command::new("cargo")
            .args([
                "install",
                "trureturing-compiler-cache",
                "--git",
                "https://github.com/the-omega-institute/lean-build-cache.git",
                "--rev",
                source,
                "--locked",
                "--bin",
                program,
                "--root",
            ])
            .arg(work)
            .env("CARGO_HOME", work.join("cargo"))
            .env("CARGO_TARGET_DIR", work.join("target"))
            .env("CARGO_INCREMENTAL", "0")
            .env("LEAN_CACHE_REPOSITORY", release::REPO)
            .env("LEAN_CACHE_BRANCH", "dev")
            .stdout(Stdio::inherit()),
        b"",
    )?;
    match compiler_install_available(install.status.code()) {
        Some(true) => {}
        Some(false) => {
            eprintln!(
                "Root compiler reader install ended with {}. Continuing with the registered build.",
                install.status
            );
            std::io::stderr().write_all(&install.stderr)?;
            return Ok(());
        }
        None => bail!(
            "Root compiler reader install interrupted ({}): {}",
            install.status,
            String::from_utf8_lossy(&install.stderr)
        ),
    }
    let reader = work.join("bin").join(program);
    let config = Env::from([
        (
            "PUBLISHER".into(),
            reader.to_str().context("invalid compiler reader path")?.into(),
        ),
        (
            "RUNNER_TEMP".into(),
            work.to_str().context("invalid compiler reader scratch path")?.into(),
        ),
        ("OMEGA_ROOT_RESTORE".into(), "true".into()),
        ("OMEGA_ROOT_SCOPE".into(), "full".into()),
        ("OMEGA_COMPILER_RELEASE_ONLY".into(), "true".into()),
    ]);
    restore_compiler(run, &config, root)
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
