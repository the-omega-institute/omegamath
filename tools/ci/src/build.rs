use super::*;
use std::os::unix::fs::PermissionsExt;

// verus-boundary 289c52f55d9926c72d077c961189fb54364e9d29bcf6a78d3ccc8e5474153332 Runs elan installation and version probes before writing the runner path.
pub fn install(run: &mut Run<'_>, env: &Env, pin: &Path) -> Result<()> {
    let bin = Path::new(required(env, "HOME")?).join(".elan/bin");
    if !bin
        .join("elan")
        .metadata()
        .is_ok_and(|m| m.permissions().mode() & 0o111 != 0)
    {
        let tmp = Path::new(required(env, "RUNNER_TEMP")?);
        let archive = tmp.join("elan.tar.gz");
        show(run,Command::new("curl").args(["-fsSL","https://github.com/leanprover/elan/releases/download/v4.2.0/elan-x86_64-unknown-linux-gnu.tar.gz","-o"]).arg(&archive))?;
        show(
            run,
            Command::new("tar")
                .arg("-xzf")
                .arg(&archive)
                .arg("-C")
                .arg(tmp)
                .arg("elan-init"),
        )?;
        show(
            run,
            Command::new(tmp.join("elan-init")).args([
                "-y",
                "--default-toolchain",
                "none",
                "--no-modify-path",
            ]),
        )?;
    }
    let tools = fs::read_to_string(pin)?;
    let path = format!("{}:{}", bin.display(), required(env, "PATH")?);
    for (tool, args) in [
        ("elan", &["toolchain", "install", tools.trim()][..]),
        ("lean", &["--version"]),
        ("lake", &["--version"]),
    ] {
        show(
            run,
            Command::new(bin.join(tool)).env("PATH", &path).args(args),
        )?;
    }
    append(env, "GITHUB_PATH", &bin.to_string_lossy())
}

// verus-boundary 09596a2641fad5340421d08125a40587b15b0d18fcc2c0c1961deac16d517cef Passes the runner identity and build arguments to the operating system sandbox.
pub fn offline(run: &mut Run<'_>, env: &Env, output: &str) -> Result<()> {
    let temp = env
        .get("RUNNER_TEMP")
        .or_else(|| env.get("TMPDIR"))
        .map_or("/tmp", String::as_str);
    let mut cmd = match std::env::consts::OS {
        "macos" => {
            let mut cmd = Command::new("sandbox-exec");
            cmd.args(["-p", "(version 1)(allow default)(deny network*)"]);
            cmd
        }
        "linux" => {
            let mut cmd = Command::new("sudo");
            let user = capture(run, "id", &["-un"])?;
            let home = format!("{}/.elan", required(env, "HOME")?);
            cmd.args([
                "-n", "unshare", "--net", "--", "runuser", "-u", &user, "--", "env",
            ])
            .arg(format!("PATH={}", required(env, "PATH")?));
            for (name, default) in [
                ("TMPDIR", "/tmp"),
                ("ELAN_HOME", &home),
                ("LEAN_NUM_THREADS", "1"),
            ] {
                cmd.arg(format!(
                    "{name}={}",
                    env.get(name).map_or(default, String::as_str)
                ));
            }
            cmd
        }
        _ => bail!("The offline smoke build requires Linux or macOS"),
    };
    show(
        run,
        cmd.arg(std::env::current_exe()?)
            .args(["offline-smoke", output, temp]),
    )
}

// verus-boundary 75085573eb9d26362ebbf2bb6e8bbf513216db48d8b027eb7345504830decaa4 Reads Lake manifest JSON and checks package_count on the decoded dependency list.
pub(super) fn packages(dir: &Path, consumer: bool) -> Result<()> {
    let manifest: Value = serde_json::from_slice(&fs::read(dir.join("lake-manifest.json"))?)?;
    let packages = manifest["packages"]
        .as_array()
        .context("packages must be an array")?;
    ensure!(
        policy::package_count(
            consumer,
            packages.len(),
            packages
                .first()
                .is_some_and(|p| p["name"] == "omegamath" && p["type"] == "path")
        ),
        "unexpected Lake dependencies in {}: {packages:?}",
        dir.display()
    );
    Ok(())
}

// verus-boundary 8e8e6d8b42d47a1ff00f1086a3d17323f46df33d18082734af4c9bbe2d7a8e1c Invokes cp to populate the isolated Lake workspace.
fn copy_package(run: &mut Run<'_>, source: &Path, to: &Path) -> Result<()> {
    fs::create_dir_all(to)?;
    show(
        run,
        Command::new("cp")
            .current_dir(source)
            .args([
                "-R",
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
                "src",
            ])
            .arg(to),
    )
}

// verus-boundary 78b1b478e46e404f435875625cf6e830decd40e516b04907d349afe919e4e7d4 Enumerates compiled Lake files for the downstream smoke import.
fn collect_imports(root: &Path, dir: &Path, modules: &mut Vec<String>) -> Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if entry.file_type()?.is_dir() {
            collect_imports(root, &path, modules)?;
        } else if entry.file_type()?.is_file() && path.extension().is_some_and(|s| s == "olean") {
            modules.push(
                path.strip_prefix(root)?
                    .with_extension("")
                    .to_str()
                    .context("non-UTF8 module")?
                    .replace('/', "."),
            );
        }
    }
    Ok(())
}

// verus-boundary e5db7f4fcc87e881ecebd38cedf747270b6ee69c06f904c0d784dd1a25bca4eb Runs Lake compilation and verifies imports and planner output before copying the archive.
pub fn smoke(run: &mut Run<'_>, root: &Path, output: &str, temp: &Path) -> Result<()> {
    let work = tempfile::Builder::new()
        .prefix("omega-public.")
        .tempdir_in(temp.canonicalize()?)?;
    let consumer = work.path().join("consumer");
    let package = consumer.join("omegamath");
    let pack = output != "--public";
    let producer = if pack {
        work.path().join("producer")
    } else {
        package.clone()
    };
    let toolchain = fs::read_to_string(root.join("lean-toolchain"))?;
    let command = |tool: &Path| {
        let mut cmd = Command::new(tool);
        cmd.env("ELAN_TOOLCHAIN", toolchain.trim())
            .env("LAKE_CACHE_DIR", "")
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH");
        cmd
    };
    let lake = |dir: &Path| {
        let mut cmd = command(Path::new("lake"));
        cmd.current_dir(dir).arg("--no-cache");
        cmd
    };
    fs::create_dir(&consumer)?;
    copy_package(run, root, &producer)?;
    fs::copy(root.join("lean-toolchain"), consumer.join("lean-toolchain"))?;
    packages(&producer, false)?;
    show(run, lake(&producer).arg("update"))?;
    packages(&producer, false)?;
    show(run, lake(&producer).arg("build"))?;
    show(run, lake(&producer).args(["build", "omegaBackendPlan"]))?;
    let library = producer.join(".lake/build/lib/lean");
    let mut modules = Vec::new();
    collect_imports(&library, &library, &mut modules)?;
    ensure!(!modules.is_empty(), "no compiled public modules");
    modules.sort();
    let smoke = consumer.join("Smoke.lean");
    fs::write(
        &smoke,
        format!(
            "import {}\n\nexample : Omega.Nat = Nat := rfl\n",
            modules.join("\nimport ")
        ),
    )?;
    let archive = if pack {
        let name = String::from_utf8(checked(
            run,
            command(Path::new("lean")).arg("--stdin"),
            b"import Lake\n#eval IO.println (Lake.defaultBuildArchive \x60omegamath)\n",
        )?)?;
        let file = Path::new(name.trim());
        ensure!(
            file.file_name() == Some(file.as_os_str()),
            "invalid archive name"
        );
        show(run, lake(&producer).arg("pack"))?;
        let archive = producer.join(".lake").join(file);
        ensure!(archive.metadata()?.len() > 0, "empty archive");
        copy_package(run, &producer, &package)?;
        show(run, lake(&package).arg("unpack").arg(&archive))?;
        Some(archive)
    } else {
        None
    };
    fs::write(
        consumer.join("lakefile.toml"),
        "name = \"releaseSmoke\"\n\n[[require]]\nname = \"omegamath\"\npath = \"omegamath\"\n",
    )?;
    show(run, lake(&consumer).arg("update"))?;
    packages(&consumer, true)?;
    show(
        run,
        lake(&consumer).args([
            "--no-build",
            "build",
            "@omegamath/OmegaInit",
            "@omegamath/OmegaMathlib",
            "@omegamath/OmegaMath",
            "@omegamath/OmegaBuild",
            "@omegamath/omegaBackendPlan",
        ]),
    )?;
    show(run, lake(&consumer).args(["env", "lean"]).arg(&smoke))?;
    let path = String::from_utf8(checked(
        run,
        lake(&consumer).args(["env", "printenv", "LEAN_PATH"]),
        b"",
    )?)?;
    show(
        run,
        command(&package.join(".lake/build/bin/omegaBackendPlan"))
            .args([path.trim(), "OmegaBuild.Commands"]),
    )?;
    if let Some(archive) = archive {
        let dest = Path::new(output);
        ensure!(dest.is_absolute(), "expected absolute output path");
        fs::create_dir_all(dest.parent().context("missing output parent")?)?;
        fs::create_dir(dest)?;
        fs::copy(&archive, dest.join(archive.file_name().unwrap()))?;
    }
    Ok(())
}
