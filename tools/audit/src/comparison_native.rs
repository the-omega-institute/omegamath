#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn comparison_native_profile(planner: bool) -> (profile: (&'static str, &'static str, &'static str, &'static str))
    ensures profile == if planner {
        ("comparison-planner", "omegaBackendPlan", "omegaBackendPlan:exe", "OmegaBuild.Plan")
    } else {
        ("comparison-auditor", "omegaAudit", "omegaAudit:exe", "OmegaChecks.Audit")
    },
{
    if planner {
        ("comparison-planner", "omegaBackendPlan", "omegaBackendPlan:exe", "OmegaBuild.Plan")
    } else {
        ("comparison-auditor", "omegaAudit", "omegaAudit:exe", "OmegaChecks.Audit")
    }
}

fn native_ready(exit: Option<i32>) -> (ready: bool)
    ensures ready == (exit == Some(0)),
{
    exit == Some(0)
}

fn refresh_planner_dependency(planner: bool, exit: Option<i32>) -> (refresh: bool)
    ensures refresh == (planner && exit == Some(3)),
{
    planner && exit == Some(3)
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96e39f905f2fad788d9bc03f3b8b732bd14d9fa600ba47fac4da00d239289b1f Bind the native target to the default comparison workspace, selected compiler closure and observed runner.
fn key(
    workspace: &Path,
    publisher: &Path,
    facet: &str,
    module: &str,
    env: &Environment,
) -> Result<String> {
    let mut env = env.clone();
    env.remove("GH_TOKEN");
    env.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    let command = argv![publisher, "compiler-source-keys", module];
    let graph: Value = serde_json::from_str(&checked(
        &command,
        invoke(workspace, &command, Some(&env), None, true)?,
    )?)?;
    let module_key = graph["targets"][module]["key"]
        .as_str()
        .context("missing comparison compiler key")?;
    ensure!(
        module_key.len() == 64
            && module_key
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
        "invalid comparison compiler key"
    );
    let locks = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
        .map(|name| bytes(workspace.join(name)).map(sha))
        .into_iter()
        .collect::<Result<Names>>()?;
    let platform = ["RUNNER_OS", "RUNNER_ARCH", "ImageOS", "ImageVersion"]
        .map(|name| {
            env.get(name)
                .filter(|value| !value.is_empty())
                .with_context(|| format!("missing {name}"))
        })
        .into_iter()
        .collect::<Result<Vec<_>>>()?;
    Ok(sha(serde_json::to_vec(&json!({
        "workspace": "checks/mathlib", "facet": facet, "module": module_key, "descriptors": locks,
        "environment": graph["environment"], "platform": platform,
    }))?))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 56f7918e5cb980869244171f2d0a25aeab6dea901e6916481b4a1e67b82115d7 Replay the authorized bundle against the default comparison configuration with an empty private build directory.
fn restore(
    publisher: &Path,
    reader: &Path,
    profile: &str,
    key: &str,
    work: &Path,
    workspace: &Path,
    facet: &str,
    env: &Environment,
) -> Result<Option<PathBuf>> {
    let response: Value = serde_json::from_str(&output(
        &argv![reader, "fetch-compiler-product", profile, key, work],
        Some(env),
        None,
    )?)?;
    if response.is_null() {
        return Ok(None);
    }
    let bundle = Path::new(
        response["bundle"]
            .as_str()
            .context("missing comparison native bundle")?,
    )
    .canonicalize()?;
    ensure!(
        bundle != work && bundle.starts_with(work),
        "comparison native bundle escapes private scratch"
    );
    let receipt: Value = super::json(bundle.join("receipt.json"))?;
    let source = response["source"]
        .as_str()
        .context("missing comparison native source")?;
    ensure!(
        receipt["request"]["input_sha256"] == key && receipt["request"]["source"] == source,
        "comparison native receipt differs from the selected product"
    );
    let request = work.join("request.json");
    fs::write(&request, serde_json::to_vec(&receipt["request"])?)?;
    let mut descriptor = lake::config(&workspace.join("lakefile.toml"))?;
    // The facet callback uses the same comparison working directory, manifest and package paths.
    // Only the package's own build directory is relocated.
    descriptor
        .as_table_mut()
        .context("invalid default comparison Lake descriptor")?
        .insert("buildDir".into(), text(work.join("build")).into());
    let file = work.join("lakefile.toml");
    fs::write(&file, toml::to_string(&descriptor)?)?;
    let cache = work.join("lake-cache");
    let digest = response["receipt_sha256"]
        .as_str()
        .context("missing comparison native receipt digest")?;
    let mut isolated = env.clone();
    isolated.remove("GH_TOKEN");
    isolated.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    strict_cache::cache_environment(&mut isolated, &cache);
    let args = argv![
        publisher,
        "restore-generated-product",
        request,
        bundle,
        digest,
        work.join("verified"),
        "--",
        std::env::current_exe()?,
        "accept-comparison-cache",
        publisher,
        file,
        &cache,
        format!("--facet={facet}")
    ];
    let _ = output(&args, Some(&isolated), None)?;
    Ok(Some(cache))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a47156822d2636d9381581dedc9f747fd8875deb3b642148f3ef873676ae1f29 Stage only the executable completed by the live target and bind its verified Lake mapping to the protected spool.
fn stage(
    publisher: &Path,
    workspace: &Path,
    profile: &str,
    key_before: &str,
    module: &str,
    facet: &str,
    work: &Path,
    spool: &Path,
    env: &Environment,
) -> Result<()> {
    let bundle = spool.join(profile);
    if bundle.try_exists()? {
        return Ok(());
    }
    fs::create_dir_all(spool)?;
    let artifacts = work.join("facets");
    lake::comparison_facets(
        "stage",
        publisher,
        &workspace.join("lakefile.toml"),
        &work.join("stage-cache"),
        &artifacts,
        &args![facet],
    )?;
    ensure!(
        key(workspace, publisher, facet, module, env)? == key_before,
        "comparison native compiler inputs changed during staging"
    );
    let members = fs::read_dir(&artifacts)?
        .map(|entry| {
            entry?
                .file_name()
                .into_string()
                .map_err(|_| std::io::Error::other("non-UTF8 comparison native artifact"))
        })
        .collect::<std::io::Result<Set>>()?;
    let mut local = env.clone();
    local.remove("GH_TOKEN");
    local.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    let source = output(
        &argv!["git", "rev-parse", "--verify", "HEAD"],
        Some(&local),
        None,
    )?;
    let request = work.join("stage-request.json");
    fs::write(
        &request,
        serde_json::to_vec(&json!({
            "source": source.trim(), "input_sha256": key_before, "files": members,
        }))?,
    )?;
    let _ = output(
        &argv![
            publisher,
            "stage-generated-product",
            request,
            artifacts,
            bundle
        ],
        Some(&local),
        None,
    )?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e8cf59c3905506e61b64d3118aba91b4eeeb04c7d802e495840dc765b3224765 Keep a valid live executable ahead of shared restore, and use the original Lake build on misses and rejections.
pub(crate) fn build(planner: bool, environment: Option<&Environment>) -> Result<()> {
    build_in(&path(lake::MATHLIB), planner, environment, &clean())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 202a794025a0b9e9c8b300225b14904b939cbebfb42a819dd80574c1b0d2df4a Use the actual comparison workspace for the live command and the isolated cache boundary.
fn build_in(
    workspace: &Path,
    planner: bool,
    environment: Option<&Environment>,
    env: &Environment,
) -> Result<()> {
    let (profile, executable, facet, module) = comparison_native_profile(planner);
    let build = argv!["lake", "-d", workspace, "build", executable];
    let cold = || checked(&build, invoke(workspace, &build, environment, None, false)?).map(drop);
    let setting = |name| {
        env.get(name)
            .map(Path::new)
            .filter(|value| value.is_absolute())
    };
    let publisher = setting("OMEGA_COMPILER_PRODUCT_PUBLISHER");
    let reader = setting("OMEGA_COMPILER_PRODUCT_READER");
    let spool = setting("OMEGA_COMPILER_PRODUCT_SPOOL");
    let Some(publisher) = publisher.filter(|_| reader.is_some() || spool.is_some()) else {
        return cold();
    };
    let probe = argv![
        "lake",
        "-d",
        workspace,
        "--no-cache",
        "--no-build",
        "build",
        facet
    ];
    if workspace.join(".lake/build/bin").join(executable).is_file() {
        let probe_status = || {
            invoke(workspace, &probe, environment, None, true)
                .ok()
                .and_then(|output| output.status.code())
        };
        let status = probe_status();
        if native_ready(status) {
            return Ok(());
        }
        // The Portable reference overlay and the default comparison workspace
        // share buildDir but write different traces for the Commands module.
        if refresh_planner_dependency(planner, status) {
            let refresh = argv![
                "lake",
                "-d",
                workspace,
                "--no-cache",
                "build",
                "+OmegaBuild.Commands:olean"
            ];
            if invoke(workspace, &refresh, environment, None, true)
                .is_ok_and(|output| native_ready(output.status.code()))
                && native_ready(probe_status())
            {
                return Ok(());
            }
        }
    }
    let prepare = || -> Result<_> {
        let work = tempfile::tempdir_in(workspace.join(".lake"))?;
        let key = key(workspace, publisher, facet, module, env)?;
        Ok((work, key))
    };
    let (work, key) = match prepare() {
        Ok(preparation) => preparation,
        Err(error) => {
            eprintln!("Omega {profile} compiler inputs unavailable: {error:#}");
            return cold();
        }
    };
    if let Some(reader) = reader {
        let result = restore(
            publisher,
            reader,
            profile,
            &key,
            work.path(),
            workspace,
            facet,
            env,
        )
        .and_then(|cache| {
            let Some(cache) = cache else { return Ok(false) };
            let mut isolated = environment.cloned().unwrap_or_else(clean);
            strict_cache::cache_environment(&mut isolated, &cache);
            checked(
                &probe,
                invoke(workspace, &probe, Some(&isolated), None, true)?,
            )?;
            Ok(true)
        });
        match result {
            Ok(true) => {
                println!("Omega {profile} compiler cache accepted {key}");
                return Ok(());
            }
            Ok(false) => (),
            Err(error) => eprintln!("Omega {profile} compiler cache unavailable: {error:#}"),
        }
    }
    cold()?;
    if let Some(spool) = spool {
        if let Err(error) = stage(
            publisher,
            workspace,
            profile,
            &key,
            module,
            facet,
            work.path(),
            spool,
            env,
        ) {
            eprintln!("Omega {profile} compiler cache staging failed: {error:#}");
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn comparison_native_profiles_have_separate_targets_and_product_addresses() {
    assert_eq!(
        comparison_native_profile(true),
        (
            "comparison-planner",
            "omegaBackendPlan",
            "omegaBackendPlan:exe",
            "OmegaBuild.Plan"
        )
    );
    assert_eq!(
        comparison_native_profile(false),
        (
            "comparison-auditor",
            "omegaAudit",
            "omegaAudit:exe",
            "OmegaChecks.Audit"
        )
    );
}

#[cfg(test)]
#[test]
fn comparison_native_build_prefers_the_live_target_and_keeps_the_cold_gate() -> Result<()> {
    use std::cell::RefCell;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};
    use std::rc::Rc;

    for (local, fault) in [
        (true, "unused"),
        (true, "overlay"),
        (true, "stale"),
        (true, "probe-failure"),
        (false, "missing"),
        (false, "wrong-workspace"),
        (false, "corrupt"),
        (false, "accepted"),
    ] {
        let scratch = tempfile::tempdir()?;
        let workspace = scratch.path().canonicalize()?;
        fs::create_dir_all(workspace.join(".lake/build/bin"))?;
        fs::write(
            workspace.join("lakefile.toml"),
            "name = \"omegamathMathlibChecks\"",
        )?;
        fs::write(
            workspace.join("lake-manifest.json"),
            "locked dependency fixture",
        )?;
        fs::write(workspace.join("lean-toolchain"), "toolchain fixture")?;
        let executable = workspace.join(".lake/build/bin/omegaBackendPlan");
        if local {
            fs::write(&executable, "local plan fixture")?;
        }
        let env: Environment = [
            ("OMEGA_COMPILER_PRODUCT_PUBLISHER", "/fixture/publisher"),
            ("OMEGA_COMPILER_PRODUCT_READER", "/fixture/reader"),
            ("RUNNER_OS", "Linux"),
            ("RUNNER_ARCH", "X64"),
            ("ImageOS", "ubuntu24"),
            ("ImageVersion", "fixture"),
        ]
        .into_iter()
        .map(|(name, value)| (name.into(), value.into()))
        .collect();
        let calls = Rc::new(RefCell::new(Vec::new()));
        let observed = calls.clone();
        let observed_workspace = workspace.clone();
        MOCK.with(|mock| {
            *mock.borrow_mut() = Some(Box::new(move |cmd, input| {
                assert!(input.is_none());
                let args = cmd.get_args().map(|arg| arg.to_str().unwrap()).collect::<Vec<_>>();
                let mut code = 0;
                let output = match cmd.get_program().to_str().unwrap() {
                    "lake" => {
                        assert_eq!(cmd.get_current_dir(), Some(observed_workspace.as_path()));
                        assert_eq!(args[1], observed_workspace.to_str().unwrap());
                        if args[2..] == ["--no-cache", "build", "+OmegaBuild.Commands:olean"] {
                            assert!(local);
                            observed.borrow_mut().push("refresh comparison dependency");
                            return Ok(Output { status: ExitStatus::from_raw(0), stdout: vec![], stderr: vec![] });
                        }
                        if args[2] == "--no-cache" {
                            assert!(local || fault == "accepted");
                            assert_eq!(args[2..], ["--no-cache", "--no-build", "build", "omegaBackendPlan:exe"]);
                            if local {
                                if fault == "stale" || (fault == "overlay" && observed.borrow().is_empty()) {
                                    code = 3;
                                } else if fault == "probe-failure" {
                                    code = 1;
                                }
                                observed.borrow_mut().push("local check");
                            } else {
                                let environment = cmd.get_envs().collect::<Vec<_>>();
                                let cache = environment.iter().find(|(name, _)| *name == "LAKE_CACHE_DIR").unwrap().1.unwrap();
                                assert!(Path::new(cache).starts_with(observed_workspace.join(".lake")));
                                assert_eq!(bytes(Path::new(cache).join("verified"))?, b"verified by scratch replay");
                                fs::write(&executable, "restored plan fixture")?;
                                observed.borrow_mut().push("live materialization");
                            }
                        } else {
                            assert_eq!(args[2..], ["build", "omegaBackendPlan"]);
                            assert_eq!(executable.exists(), local);
                            fs::write(&executable, "ordinary compiled planner fixture")?;
                            observed.borrow_mut().push("ordinary build");
                        }
                        String::new()
                    }
                    "/fixture/publisher" if args[0] == "compiler-source-keys" => {
                        assert_eq!(cmd.get_current_dir(), Some(observed_workspace.as_path()));
                        assert_eq!(args[1..], ["OmegaBuild.Plan"]);
                        observed.borrow_mut().push("comparison identity");
                        json!({"targets":{"OmegaBuild.Plan":{"key":"a".repeat(64)}},"environment":["comparison"]}).to_string()
                    }
                    "/fixture/reader" => {
                        assert_eq!(args[..2], ["fetch-compiler-product", "comparison-planner"]);
                        observed.borrow_mut().push("protected lookup");
                        if matches!(fault, "missing" | "stale" | "probe-failure") {
                            "null".into()
                        } else {
                            let bundle = Path::new(args[3]).join("bundle");
                            fs::create_dir(&bundle)?;
                            let key = if fault == "wrong-workspace" { "root-identity" } else { args[2] };
                            fs::write(bundle.join("receipt.json"), json!({
                                "request":{"source":"fixed","input_sha256":key,"files":["outputs.jsonl"]},
                            }).to_string())?;
                            json!({"bundle":bundle,"source":"fixed","receipt_sha256":"fixed-receipt"}).to_string()
                        }
                    }
                    "/fixture/publisher" => {
                        assert_eq!(args[0], "restore-generated-product");
                        assert_eq!(args[7..9], ["accept-comparison-cache", "/fixture/publisher"]);
                        assert_eq!(args[11], "--facet=omegaBackendPlan:exe");
                        let config = lake::config(Path::new(args[9]))?;
                        assert_eq!(config["name"].as_str(), Some("omegamathMathlibChecks"));
                        assert!(Path::new(config["buildDir"].as_str().unwrap()).starts_with(observed_workspace.join(".lake")));
                        if fault == "corrupt" {
                            observed.borrow_mut().push("secure replay rejected");
                            code = 1;
                        } else {
                            let cache = Path::new(args[10]);
                            fs::create_dir(cache)?;
                            fs::write(cache.join("verified"), "verified by scratch replay")?;
                            observed.borrow_mut().push("secure replay accepted");
                        }
                        String::new()
                    }
                    _ => panic!("unexpected command: {cmd:?}"),
                };
                Ok(Output { status: ExitStatus::from_raw(code << 8), stdout: output.into_bytes(), stderr: b"artifact fixture".to_vec() })
            }));
        });
        let result = build_in(&workspace, true, None, &env);
        MOCK.with(|mock| mock.borrow_mut().take());
        result?;
        let expected: &[&str] = match (local, fault) {
            (true, "overlay") => &[
                "local check",
                "refresh comparison dependency",
                "local check",
            ],
            (true, "stale") => &[
                "local check",
                "refresh comparison dependency",
                "local check",
                "comparison identity",
                "protected lookup",
                "ordinary build",
            ],
            (true, "probe-failure") => &[
                "local check",
                "comparison identity",
                "protected lookup",
                "ordinary build",
            ],
            (true, _) => &["local check"],
            (_, "corrupt") => &[
                "comparison identity",
                "protected lookup",
                "secure replay rejected",
                "ordinary build",
            ],
            (_, "accepted") => &[
                "comparison identity",
                "protected lookup",
                "secure replay accepted",
                "live materialization",
            ],
            _ => &["comparison identity", "protected lookup", "ordinary build"],
        };
        assert_eq!(*calls.borrow(), expected);
        let file = workspace.join(".lake/build/bin/omegaBackendPlan");
        assert_eq!(
            bytes(&file)?,
            if local && matches!(fault, "unused" | "overlay") {
                &b"local plan fixture"[..]
            } else if fault == "accepted" {
                &b"restored plan fixture"[..]
            } else {
                &b"ordinary compiled planner fixture"[..]
            }
        );
    }
    Ok(())
}
