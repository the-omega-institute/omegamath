#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn package_count(consumer: bool, count: usize, local: bool) -> (ok: bool)
    ensures ok == (if consumer { count == 1 && local } else { count == 0 }),
{
    if consumer { count == 1 && local } else { count == 0 }
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::PermissionsExt;

// verus-boundary 38cdede9bf784aad48aff06bb07397aca42548b114a5fe94212691d07b6c2d79 Verifies the pinned elan download before extraction and runs the toolchain probes.
#[cfg(not(verus_keep_ghost))]
pub fn install(run: &mut Run<'_>, env: &Env, pin: &Path) -> Result<()> {
    let bin = Path::new(required(env, "HOME")?).join(".elan/bin");
    if !bin
        .join("elan")
        .metadata()
        .is_ok_and(|m| m.permissions().mode() & 0o111 != 0)
    {
        let tmp = Path::new(required(env, "RUNNER_TEMP")?);
        let archive = tmp.join("elan.tar.gz");
        show(
            run,
            Command::new("curl")
                .args([
                    "-fsSL",
                    "https://github.com/leanprover/elan/releases/download/v4.2.0/elan-x86_64-unknown-linux-gnu.tar.gz",
                    "-o",
                ])
                .arg(&archive),
        )?;
        checked(
            run,
            Command::new("sha256sum")
                .current_dir(tmp)
                .args(["--check", "-"]),
            b"620db834935d0da55ac9cda207b2e370e8034061cbb0228af5eb6c14b02f0c0c  elan.tar.gz\n",
        )?;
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
    let elan = bin.join("elan");
    let toolchain = tools.trim();
    for args in [
        &["run", "--install", toolchain, "lean", "--version"][..],
        &["run", toolchain, "lake", "--version"],
    ] {
        show(run, Command::new(&elan).env("PATH", &path).args(args))?;
    }
    append(env, "GITHUB_PATH", &bin.to_string_lossy())
}

// verus-boundary 8e16c1ea7ff8b3bbb9a5677068686e6c3d6a9eecb4323c736a9ba50a8de0f426 Passes the runner identity and build arguments to the operating system sandbox.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary 0acf425bf982ead7c21521a51c0f9fee07724d698b3e0b7982b2c47b011e26d6 Reads Lake manifest JSON and checks package_count on the decoded dependency list.
#[cfg(not(verus_keep_ghost))]
pub(super) fn packages(dir: &Path, consumer: bool) -> Result<()> {
    let manifest: Value = serde_json::from_slice(&fs::read(dir.join("lake-manifest.json"))?)?;
    let packages = manifest["packages"]
        .as_array()
        .context("packages must be an array")?;
    ensure!(
        package_count(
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

// verus-boundary dcae39c1f74751ab3a809dc97bdd9173ece07dbedc5525ff8d8cd97060c7fa13 Invokes cp to populate the isolated Lake workspace.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary 5c989f983d5fb425614d82d6ff1192585260a0ddd657be7767eb375c66c41bd9 Enumerates compiled Lake files for the downstream smoke import.
#[cfg(not(verus_keep_ghost))]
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

// verus-boundary 898dcb6127a8cd816111d4e5844bda8b94fb9a91692808906a04d40aaef7e8ff Runs Lake compilation and verifies imports and planner output before copying the archive.
#[cfg(not(verus_keep_ghost))]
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
