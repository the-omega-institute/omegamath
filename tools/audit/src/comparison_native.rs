#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn comparison_native_profile(planner: bool, exact: bool) -> (profile: (&'static str, &'static str, &'static str, &'static str, Option<&'static str>))
    ensures profile == if planner {
        ("comparison-planner", "omegaBackendPlan", "omegaBackendPlan:exe", "OmegaBuild.Plan", None)
    } else {
        ("comparison-auditor", "omegaAudit", "omegaAudit:exe", "OmegaChecks.Audit",
          if exact { Some("OmegaChecks.Interface.Equations") } else { None })
    },
{
    if planner {
        ("comparison-planner", "omegaBackendPlan", "omegaBackendPlan:exe", "OmegaBuild.Plan", None)
    } else {
        ("comparison-auditor", "omegaAudit", "omegaAudit:exe", "OmegaChecks.Audit",
          if exact { Some("OmegaChecks.Interface.Equations") } else { None })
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
#[derive(Clone, Copy)]
enum ComparisonBuild<'a> {
    Native(bool),
    ExactAudit,
    Modules {
        live: &'a [String],
        cache: &'a [String],
    },
}

#[cfg(not(verus_keep_ghost))]
struct Selection {
    profile: &'static str,
    modules: Names,
    facets: Names,
    targets: Names,
    executable: Option<&'static str>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 23681e02ba51de1234ac76e424c30dafd71468025bc70b30fdbe12851dcd271c Attach explicit cache facets to the exact ordinary Lake targets.
fn selection(build: ComparisonBuild<'_>) -> Selection {
    match build {
        ComparisonBuild::Native(_) | ComparisonBuild::ExactAudit => {
            let planner = matches!(build, ComparisonBuild::Native(true));
            let exact = matches!(build, ComparisonBuild::ExactAudit);
            let (profile, executable, facet, module, support) = comparison_native_profile(planner, exact);
            let mut modules = args![module];
            let mut facets = args![facet];
            if let Some(support) = support {
                modules.push(support.into());
                facets.push(format!("+{support}:olean"));
            }
            Selection {
                profile,
                modules,
                facets,
                targets: args![executable],
                executable: Some(executable),
            }
        }
        ComparisonBuild::Modules { live, cache } => Selection {
            profile: "comparison-modules",
            modules: cache.to_vec(),
            facets: cache
                .iter()
                .map(|module| format!("+{module}:olean"))
                .collect(),
            targets: live.iter().map(|module| format!("+{module}")).collect(),
            executable: None,
        },
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cc63d9d343df3691b573ae055d64c42115f1b6a44dbb1da70e1897b8ce32e913 Bind the selected targets to the default comparison workspace, selected compiler closure and observed runner.
fn key(
    workspace: &Path,
    publisher: &Path,
    selected: &Selection,
    env: &Environment,
) -> Result<String> {
    let mut env = env.clone();
    env.remove("GH_TOKEN");
    env.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    let command = [
        args![publisher, "compiler-source-keys"],
        selected.modules.clone(),
    ]
    .concat();
    let graph: Value = serde_json::from_str(&checked(
        &command,
        invoke(workspace, &command, Some(&env), None, true)?,
    )?)?;
    let keys = selected
        .modules
        .iter()
        .map(|module| {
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
            Ok(module_key)
        })
        .collect::<Result<Vec<_>>>()?;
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
    let value = if selected.executable.is_some() && selected.facets.len() == 1 {
        // Preserve the deployed native product addresses.
        json!({"workspace": "checks/mathlib", "facet": selected.facets[0], "module": keys[0],
            "descriptors": locks, "environment": graph["environment"], "platform": platform})
    } else {
        json!({"workspace": "checks/mathlib", "targets": selected.facets.iter().zip(keys).collect::<Vec<_>>(),
            "descriptors": locks, "environment": graph["environment"], "platform": platform})
    };
    Ok(sha(serde_json::to_vec(&value)?))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a035d732c3638c237eacd61c41f9912509206801e02bdabdd598cb6b3f3b2216 Replay the authorized bundle against the default comparison configuration with an empty private build directory.
fn restore(
    publisher: &Path,
    reader: &Path,
    profile: &str,
    key: &str,
    work: &Path,
    workspace: &Path,
    facets: &Names,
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
            .context("missing default comparison bundle")?,
    )
    .canonicalize()?;
    ensure!(
        bundle != work && bundle.starts_with(work),
        "default comparison bundle escapes private scratch"
    );
    let receipt: Value = super::json(bundle.join("receipt.json"))?;
    let source = response["source"]
        .as_str()
        .context("missing default comparison source")?;
    ensure!(
        receipt["request"]["input_sha256"] == key && receipt["request"]["source"] == source,
        "default comparison receipt differs from the selected product"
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
        .context("missing default comparison receipt digest")?;
    let mut isolated = env.clone();
    isolated.remove("GH_TOKEN");
    isolated.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    strict_cache::cache_environment(&mut isolated, &cache);
    let mut args = args![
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
        &cache
    ];
    args.extend(facets.iter().map(|facet| format!("--facet={facet}")));
    let _ = output(&args, Some(&isolated), None)?;
    Ok(Some(cache))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 71bc7750f7ee3fd7e4bda9da87697b61e005ae3bbf387c0d9ab6275b54d9f286 Stage only the selected Lake targets completed by the ordinary build and bind their mapping to the protected spool.
fn stage(
    publisher: &Path,
    workspace: &Path,
    key_before: &str,
    selected: &Selection,
    work: &Path,
    spool: &Path,
    env: &Environment,
) -> Result<()> {
    let bundle = spool.join(selected.profile);
    if bundle.try_exists()? {
        return Ok(());
    }
    fs::create_dir_all(spool)?;
    let artifacts = work.join("facets");
    lake::comparison_facets(
        "stage",
        publisher,
        &workspace.join("lakefile.toml"),
        &work.join("lake-cache"),
        &artifacts,
        &selected.facets,
    )?;
    ensure!(
        key(workspace, publisher, selected, env)? == key_before,
        "default comparison compiler inputs changed during staging"
    );
    let members = fs::read_dir(&artifacts)?
        .map(|entry| {
            entry?
                .file_name()
                .into_string()
                .map_err(|_| std::io::Error::other("non-UTF8 default comparison artifact"))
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
// verus-boundary 5123205c7f0625fe95f39bee48babaf29c112578f99e3acea5251def7fac9536 Keep a valid live executable ahead of shared restore, and use the original Lake build on misses and rejections.
pub(crate) fn build(planner: bool, environment: Option<&Environment>) -> Result<()> {
    build_in(
        &path(lake::MATHLIB),
        ComparisonBuild::Native(planner),
        environment,
        &clean(),
    )
    .map(drop)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 26e0013fde332057166de98d05beb1c3d5ce7b53b16d1b526616c29894d488e1 Select the native comparison auditor and the interface facet needed by its exact library audit.
pub(crate) fn exact_audit() -> Result<()> {
    build_in(&path(lake::MATHLIB), ComparisonBuild::ExactAudit, None, &clean()).map(drop)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8067901dd7fcefbbd77802e3a5333e1660266252f6d706edd101e70a5d64683a Build the scheduled marker roots and return the private map for any admitted comparison product.
pub(crate) fn build_modules(
    roots: &Names,
    cache: &Names,
) -> Result<Option<tempfile::TempDir>> {
    build_in(
        &path(lake::MATHLIB),
        ComparisonBuild::Modules { live: roots, cache },
        None,
        &clean(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fe740aaaba84b547b72a71999d4b51961ce2675f3020f65deeed9eef40ac5a16 Reuse an admitted Lake map for the requested default comparison probe and run the ordinary build when it cannot satisfy the probe.
pub(crate) fn probe(
    roots: &[&str],
    admitted: Option<&tempfile::TempDir>,
    environment: Option<&Environment>,
) -> Result<()> {
    let targets = roots.iter().map(|root| format!("+{root}")).collect::<Names>();
    let workspace = path(lake::MATHLIB);
    if let Some(admitted) = admitted {
        let mut env = environment.cloned().unwrap_or_else(clean);
        strict_cache::cache_environment(&mut env, &admitted.path().join("lake-cache"));
        let command = [
            args!["lake", "-d", &workspace, "--no-cache", "--no-build", "build"],
            targets.clone(),
        ]
        .concat();
        match invoke(&workspace, &command, Some(&env), None, true) {
            Ok(output) if native_ready(output.status.code()) => return Ok(()),
            Ok(output) => {
                eprintln!(
                    "Default comparison probe requires its ordinary build: {}",
                    output.status
                );
            }
            Err(error) => eprintln!("Default comparison map unavailable: {error:#}"),
        }
    }
    run(&mathlib(&[args!["build"], targets].concat()), environment)
}

#[cfg(test)]
#[test]
fn comparison_probe_falls_back_once_when_its_admitted_map_cannot_supply_the_target() -> Result<()> {
    use std::cell::RefCell;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};
    use std::rc::Rc;

    for current in [true, false] {
        let admitted = tempfile::tempdir()?;
        let cache = admitted.path().join("lake-cache");
        let calls = Rc::new(RefCell::new(Vec::new()));
        let observed = calls.clone();
        MOCK.with(|slot| {
            *slot.borrow_mut() = Some(Box::new(move |cmd, input| {
                assert_eq!(cmd.get_program(), "lake");
                assert!(input.is_none());
                let args = cmd.get_args().map(|arg| arg.to_str().unwrap()).collect::<Vec<_>>();
                assert_eq!(args.last(), Some(&"+OmegaMath.Probe"));
                let restore = args.contains(&"--no-build");
                if restore {
                    assert!(cmd.get_envs().any(|(name, value)| {
                        name == "LAKE_CACHE_DIR" && value == Some(cache.as_os_str())
                    }));
                }
                observed.borrow_mut().push(restore);
                Ok(Output {
                    status: ExitStatus::from_raw(if restore && !current { 3 << 8 } else { 0 }),
                    stdout: vec![],
                    stderr: vec![],
                })
            }));
        });
        let result = probe(&["OmegaMath.Probe"], Some(&admitted), None);
        MOCK.with(|slot| slot.borrow_mut().take());
        result?;
        let expected: &[bool] = if current { &[true] } else { &[true, false] };
        assert_eq!(*calls.borrow(), expected);
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f42eecb07e5bac7438c339fb1db1969a4584bede93ae8e084e25cab85fe7fd47 Use the actual comparison workspace for the live command and the isolated cache boundary.
fn build_in(
    workspace: &Path,
    requested: ComparisonBuild<'_>,
    environment: Option<&Environment>,
    env: &Environment,
) -> Result<Option<tempfile::TempDir>> {
    let selected = selection(requested);
    let profile = selected.profile;
    let build = [
        args!["lake", "-d", workspace, "build"],
        selected.targets.clone(),
    ]
    .concat();
    let cold = || {
        if !selected.targets.is_empty() {
            checked(&build, invoke(workspace, &build, environment, None, false)?)?;
        }
        Ok(None)
    };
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
    let probe = [
        args!["lake", "-d", workspace, "--no-cache", "--no-build", "build"],
        if selected.executable.is_some() {
            selected.facets.clone()
        } else {
            selected.targets.clone()
        },
    ]
    .concat();
    let combined_probe = match requested {
        ComparisonBuild::Modules { live, cache } if live != cache => Some(
            [
                args!["lake", "-d", workspace, "--no-cache", "--no-build", "build"],
                cache.iter().map(|module| format!("+{module}")).collect(),
            ]
            .concat(),
        ),
        _ => None,
    };
    let local_probe = combined_probe.as_ref().unwrap_or(&probe);
    if selected
        .executable
        .is_none_or(|executable| workspace.join(".lake/build/bin").join(executable).is_file())
    {
        let probe_status = || {
            invoke(workspace, local_probe, environment, None, true)
                .ok()
                .and_then(|output| output.status.code())
        };
        let status = probe_status();
        if native_ready(status) {
            return Ok(None);
        }
        // The Portable reference overlay and the default comparison workspace
        // share buildDir but write different traces for the Commands module.
        if refresh_planner_dependency(matches!(requested, ComparisonBuild::Native(true)), status) {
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
                return Ok(None);
            }
        }
    }
    let prepare = || -> Result<_> {
        let work = tempfile::tempdir_in(workspace.join(".lake"))?;
        let key = key(workspace, publisher, &selected, env)?;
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
            &selected.facets,
            env,
        )
        .and_then(|cache| {
            let Some(cache) = cache else { return Ok(false) };
            if !selected.targets.is_empty() {
                let mut isolated = environment.cloned().unwrap_or_else(clean);
                strict_cache::cache_environment(&mut isolated, &cache);
                checked(
                    &probe,
                    invoke(workspace, &probe, Some(&isolated), None, true)?,
                )?;
            }
            Ok(true)
        });
        match result {
            Ok(true) => {
                println!("Omega {profile} compiler cache accepted {key}");
                return Ok(Some(work));
            }
            Ok(false) => (),
            Err(error) => eprintln!("Omega {profile} compiler cache unavailable: {error:#}"),
        }
    }
    cold()?;
    if let Some(spool) = spool {
        let result = (|| -> Result<_> {
            let staging = tempfile::tempdir_in(workspace.join(".lake"))?;
            stage(
                publisher,
                workspace,
                &key,
                &selected,
                staging.path(),
                spool,
                env,
            )?;
            Ok(staging.path().join("lake-cache").is_dir().then_some(staging))
        })();
        match result {
            Ok(admitted) => return Ok(admitted),
            Err(error) => eprintln!("Omega {profile} compiler cache staging failed: {error:#}"),
        }
    }
    Ok(None)
}

#[cfg(test)]
#[test]
fn comparison_native_profiles_have_separate_targets_and_product_addresses() {
    assert_eq!(
        comparison_native_profile(true, false),
        (
            "comparison-planner",
            "omegaBackendPlan",
            "omegaBackendPlan:exe",
            "OmegaBuild.Plan",
            None,
        )
    );
    assert_eq!(
        comparison_native_profile(false, false),
        (
            "comparison-auditor",
            "omegaAudit",
            "omegaAudit:exe",
            "OmegaChecks.Audit",
            None,
        )
    );
    let exact = selection(ComparisonBuild::ExactAudit);
    assert_eq!(exact.profile, "comparison-auditor");
    assert_eq!(exact.targets, ["omegaAudit"]);
    assert_eq!(exact.modules, ["OmegaChecks.Audit", "OmegaChecks.Interface.Equations"]);
    assert_eq!(exact.facets, ["omegaAudit:exe", "+OmegaChecks.Interface.Equations:olean"]);
}

#[cfg(test)]
#[test]
fn default_comparison_modules_restore_all_selected_facets_before_using_live_outputs() -> Result<()>
{
    use std::cell::RefCell;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};
    use std::rc::Rc;

    for outcome in ["local", "accepted", "rejected", "full"] {
        let scratch = tempfile::tempdir()?;
        let workspace = scratch.path().canonicalize()?;
        fs::create_dir(workspace.join(".lake"))?;
        fs::write(
            workspace.join("lakefile.toml"),
            "name = \"omegamathMathlibChecks\"",
        )?;
        fs::write(workspace.join("lake-manifest.json"), "locked inputs")?;
        fs::write(workspace.join("lean-toolchain"), "fixed toolchain")?;
        let roots = args!["OmegaMath.A", "OmegaMath.B"];
        let mut cache_roots = roots.clone();
        if outcome == "full" {
            cache_roots.push("OmegaMath.Probe".into());
        }
        let env = Map::from([
            (
                "OMEGA_COMPILER_PRODUCT_PUBLISHER".into(),
                "/fixture/publisher".into(),
            ),
            (
                "OMEGA_COMPILER_PRODUCT_READER".into(),
                "/fixture/reader".into(),
            ),
            ("RUNNER_OS".into(), "Linux".into()),
            ("RUNNER_ARCH".into(), "X64".into()),
            ("ImageOS".into(), "ubuntu24".into()),
            ("ImageVersion".into(), "fixture".into()),
        ]);
        let calls = Rc::new(RefCell::new(Vec::new()));
        let observed = calls.clone();
        let cwd = workspace.clone();
        MOCK.with(|slot| {
            *slot.borrow_mut() = Some(Box::new(move |cmd, _| {
                let args = cmd.get_args().map(|arg| arg.to_str().unwrap()).collect::<Vec<_>>();
                let isolated = cmd.get_envs().any(|(k, v)| k == "LAKE_CACHE_DIR" && v.is_some());
                let (status, data) = match cmd.get_program().to_str().unwrap() {
                    "lake" => {
                        assert_eq!(cmd.get_current_dir(), Some(cwd.as_path()));
                        if args[2] == "build" {
                            assert_eq!(args[3..], ["+OmegaMath.A", "+OmegaMath.B"]);
                            observed.borrow_mut().push("ordinary build");
                            (0, String::new())
                        } else {
                            assert_eq!(args[2..7], ["--no-cache", "--no-build", "build", "+OmegaMath.A", "+OmegaMath.B"]);
                            assert_eq!(args.get(7).copied(), (outcome == "full" && !isolated).then_some("+OmegaMath.Probe"));
                            observed.borrow_mut().push(if isolated { "materialize both" } else { "local check" });
                            (if isolated || outcome == "local" { 0 } else { 3 }, String::new())
                        }
                    }
                    "/fixture/publisher" if args[0] == "compiler-source-keys" => {
                        assert_eq!(cmd.get_current_dir(), Some(cwd.as_path()));
                        assert_eq!(args[1..3], ["OmegaMath.A", "OmegaMath.B"]);
                        assert_eq!(args.get(3).copied(), (outcome == "full").then_some("OmegaMath.Probe"));
                        observed.borrow_mut().push("selected closure");
                        (0, json!({"targets":{"OmegaMath.A":{"key":"a".repeat(64)},"OmegaMath.B":{"key":"b".repeat(64)},"OmegaMath.Probe":{"key":"c".repeat(64)}}}).to_string())
                    }
                    "/fixture/reader" => {
                        assert_eq!(args[..2], ["fetch-compiler-product", "comparison-modules"]);
                        observed.borrow_mut().push("protected lookup");
                        let bundle = Path::new(args[3]).join("bundle");
                        fs::create_dir(&bundle)?;
                        fs::write(bundle.join("receipt.json"), json!({
                            "request":{"source":"fixed","input_sha256":args[2],"files":["outputs.jsonl"]},
                        }).to_string())?;
                        (0, json!({"bundle":bundle,"source":"fixed","receipt_sha256":"fixture"}).to_string())
                    }
                    "/fixture/publisher" => {
                        assert_eq!(args[0], "restore-generated-product");
                        assert_eq!(args[11..13], ["--facet=+OmegaMath.A:olean", "--facet=+OmegaMath.B:olean"]);
                        assert_eq!(args.get(13).copied(), (outcome == "full").then_some("--facet=+OmegaMath.Probe:olean"));
                        observed.borrow_mut().push("verify both");
                        (if matches!(outcome, "accepted" | "full") { 0 } else { 1 }, String::new())
                    }
                    _ => panic!("unexpected command: {cmd:?}"),
                };
                Ok(Output { status: ExitStatus::from_raw(status << 8), stdout: data.into_bytes(), stderr: vec![] })
            }));
        });
        let result = build_in(&workspace, ComparisonBuild::Modules { live: &roots, cache: &cache_roots }, None, &env);
        MOCK.with(|slot| slot.borrow_mut().take());
        assert_eq!(result?.is_some(), matches!(outcome, "accepted" | "full"));
        let expected: &[&str] = match outcome {
            "local" => &["local check"],
            "accepted" | "full" => &[
                "local check",
                "selected closure",
                "protected lookup",
                "verify both",
                "materialize both",
            ],
            _ => &[
                "local check",
                "selected closure",
                "protected lookup",
                "verify both",
                "ordinary build",
            ],
        };
        assert_eq!(*calls.borrow(), expected);
    }
    Ok(())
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
        (false, "exact-cold"),
        (false, "exact-warm"),
    ] {
        let exact = fault.starts_with("exact-");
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
        let executable_name = if exact { "omegaAudit" } else { "omegaBackendPlan" };
        let executable = workspace.join(".lake/build/bin").join(executable_name);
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
                            assert!(local || matches!(fault, "accepted" | "exact-warm"));
                            let expected = if exact {
                                &["--no-cache", "--no-build", "build", "omegaAudit:exe", "+OmegaChecks.Interface.Equations:olean"][..]
                            } else {
                                &["--no-cache", "--no-build", "build", "omegaBackendPlan:exe"][..]
                            };
                            assert_eq!(&args[2..], expected);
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
                            assert_eq!(args[2..], ["build", executable_name]);
                            assert_eq!(executable.exists(), local);
                            fs::write(&executable, "ordinary compiled planner fixture")?;
                            observed.borrow_mut().push("ordinary build");
                        }
                        String::new()
                    }
                    "/fixture/publisher" if args[0] == "compiler-source-keys" => {
                        assert_eq!(cmd.get_current_dir(), Some(observed_workspace.as_path()));
                        let names = if exact {
                            &["OmegaChecks.Audit", "OmegaChecks.Interface.Equations"][..]
                        } else {
                            &["OmegaBuild.Plan"][..]
                        };
                        assert_eq!(&args[1..], names);
                        observed.borrow_mut().push("comparison identity");
                        json!({"targets":{
                            "OmegaBuild.Plan":{"key":"a".repeat(64)},
                            "OmegaChecks.Audit":{"key":"b".repeat(64)},
                            "OmegaChecks.Interface.Equations":{"key":"c".repeat(64)}
                        },"environment":["comparison"]}).to_string()
                    }
                    "/fixture/reader" => {
                        let profile = if exact { "comparison-auditor" } else { "comparison-planner" };
                        assert_eq!(args[..2], ["fetch-compiler-product", profile]);
                        observed.borrow_mut().push("protected lookup");
                        if matches!(fault, "missing" | "stale" | "probe-failure" | "exact-cold") {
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
                        let expected = if exact {
                            &["--facet=omegaAudit:exe", "--facet=+OmegaChecks.Interface.Equations:olean"][..]
                        } else {
                            &["--facet=omegaBackendPlan:exe"][..]
                        };
                        assert_eq!(&args[11..], expected);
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
        let request = if exact { ComparisonBuild::ExactAudit } else { ComparisonBuild::Native(true) };
        let result = build_in(&workspace, request, None, &env);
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
            (_, "accepted" | "exact-warm") => &[
                "comparison identity",
                "protected lookup",
                "secure replay accepted",
                "live materialization",
            ],
            _ => &["comparison identity", "protected lookup", "ordinary build"],
        };
        assert_eq!(*calls.borrow(), expected);
        let file = workspace.join(".lake/build/bin").join(executable_name);
        assert_eq!(
            bytes(&file)?,
            if local && matches!(fault, "unused" | "overlay") {
                &b"local plan fixture"[..]
            } else if matches!(fault, "accepted" | "exact-warm") {
                &b"restored plan fixture"[..]
            } else {
                &b"ordinary compiled planner fixture"[..]
            }
        );
    }
    Ok(())
}
