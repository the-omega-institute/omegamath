#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::sync::OnceLock;

#[cfg(not(verus_keep_ghost))]
static FIRST_PROFILE: OnceLock<()> = OnceLock::new();

#[cfg(not(verus_keep_ghost))]
const PRELUDE_PROFILE: &str = "strict";
#[cfg(not(verus_keep_ghost))]
const ISOLATED_PROFILE: &str = "strict-isolated";

#[cfg(not(verus_keep_ghost))]
const HOSTED_PROFILE: &str = "hosted";

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    #[test]
    fn no_strict_bundle_uses_only_the_registered_reader() -> Result<()> {
        let work = tempfile::tempdir()?;
        let reader = Path::new("/verified/omega-ci");
        let publisher = Path::new("/verified/compiler-publication");
        MOCK.with(|mock| {
            *mock.borrow_mut() = Some(Box::new(|command, input| {
                assert_eq!(command.get_program(), "/verified/omega-ci");
                assert!(input.is_none());
                assert_eq!(command.get_current_dir(), Some(checkout()));
                let args = command.get_args().collect::<Vec<_>>();
                assert_eq!(
                    &args[..3],
                    &["fetch-compiler-product", "strict", "effective-key"]
                );
                assert!(Path::new(args[3]).is_absolute());
                Ok(Output {
                    status: ExitStatus::from_raw(0),
                    stdout: b"null\n".to_vec(),
                    stderr: vec![],
                })
            }));
        });
        let outcome = fetch(
            PRELUDE_PROFILE,
            reader,
            publisher,
            Path::new("unused"),
            work.path(),
            "effective-key",
            &vec![],
        );
        MOCK.with(|mock| mock.borrow_mut().take());
        assert!(outcome?.is_none());
        assert!(fs::read_dir(work.path())?.next().is_none());
        Ok(())
    }

    #[test]
    fn stage_creates_the_spool_before_invoking_the_publisher() -> Result<()> {
        let work = tempfile::tempdir()?;
        let spool = work.path().join("publish");
        let seed = work.path().join("foundation.o");
        let descriptor = work.path().join("descriptor.toml");
        let publisher = Path::new("/verified/compiler-publication");
        let source = "0123456789abcdef0123456789abcdef01234567";
        fs::write(&seed, b"test seed")?;
        fs::write(
            &descriptor,
            toml::to_string(&json!({
                "moreLinkArgs": [text(&seed)],
                "lean_lib": [{"name": "OmegaChecks.InitCompiler", "roots": []}]
            }))?,
        )?;
        let graph = Graph::from([
            ("OmegaInit.Prelude".into(), Set::new()),
            ("OmegaChecks.InitPort.Alternatives".into(), Set::new()),
        ]);
        let bundle = spool.join("strict");
        let expected_receipt = bundle.join("receipt.json");
        assert!(!spool.exists());
        MOCK.with(|mock| {
            *mock.borrow_mut() = Some(Box::new(move |command, input| {
                assert!(input.is_none());
                let args = command.get_args().collect::<Vec<_>>();
                let stdout = match args.as_slice() {
                    [version] if command.get_program() == "lean" && *version == "--version" => {
                        b"Lean 4.35.0\n".to_vec()
                    }
                    [operation, head]
                        if command.get_program() == "git"
                            && *operation == "rev-parse"
                            && *head == "HEAD" =>
                    {
                        source.as_bytes().to_vec()
                    }
                    [operation, flag, _, mode, package, _, target, facet]
                        if command.get_program() == publisher
                            && *operation == "compiler-artifact-facets"
                            && *flag == "--file"
                            && *mode == "stage"
                            && *package == "omegamath"
                            && *facet == "+OmegaInit.Prelude:olean" =>
                    {
                        let target = Path::new(target);
                        fs::create_dir(target)?;
                        fs::write(target.join("facet"), b"staged facet")?;
                        vec![]
                    }
                    [operation, request, staged, destination]
                        if command.get_program() == publisher
                            && *operation == "stage-generated-product" =>
                    {
                        let destination = Path::new(destination);
                        assert_eq!(destination, bundle);
                        assert!(destination.parent().unwrap().is_dir());
                        let request: Request = super::super::json(Path::new(request))?;
                        assert_eq!(request.source, source);
                        assert_eq!(request.files, ["facet"]);
                        assert_eq!(fs::read(Path::new(staged).join("facet"))?, b"staged facet");
                        fs::create_dir(destination)?;
                        fs::write(destination.join("receipt.json"), b"staged")?;
                        vec![]
                    }
                    _ => panic!("unexpected command {command:?}"),
                };
                Ok(Output {
                    status: ExitStatus::from_raw(0),
                    stdout,
                    stderr: vec![],
                })
            }));
        });
        let targets = vec!["+OmegaInit.Prelude:olean".into()];
        let result = input_key(PRELUDE_PROFILE, &graph, &descriptor, &targets).and_then(|key| {
            stage(
                PRELUDE_PROFILE,
                &graph,
                publisher,
                &descriptor,
                work.path(),
                &spool,
                &key,
                &targets,
            )
        });
        MOCK.with(|mock| mock.borrow_mut().take());
        result?;
        assert_eq!(fs::read(expected_receipt)?, b"staged");
        Ok(())
    }

    #[test]
    fn an_isolated_dependency_changes_only_the_isolated_request() -> Result<()> {
        let work = tempfile::tempdir()?;
        let seed = work.path().join("native.o");
        let descriptor = work.path().join("isolated.toml");
        fs::write(&seed, b"test seed")?;
        fs::write(&descriptor, toml::to_string(&json!({
            "moreLinkArgs": [text(&seed)],
            "lean_lib": [{"name": "OmegaChecks.InitCompiler", "roots": []}]
        }))?)?;
        let selected = "OmegaChecks.InitPort.Translation";
        let dependency = "OmegaChecks.InitPort.ReferenceModify";
        let graph = Graph::from([
            ("OmegaInit.Prelude".into(), Set::new()),
            ("OmegaChecks.InitPort.Alternatives".into(), Set::new()),
            (selected.into(), Set::new()),
            (dependency.into(), Set::new()),
        ]);
        let mut changed = graph.clone();
        changed.get_mut(selected).unwrap().insert(dependency.into());
        MOCK.with(|mock| {
            *mock.borrow_mut() = Some(Box::new(|command, input| {
                assert!(input.is_none());
                assert_eq!(command.get_args().collect::<Vec<_>>(), ["--version"]);
                let stdout = match command.get_program().to_str().unwrap() {
                    "lean" => b"Lean 4.35.0\n".to_vec(),
                    "leanc" => b"clang 21\nTarget: x86_64-unknown-linux-gnu\n".to_vec(),
                    program => panic!("unexpected command {program}"),
                };
                Ok(Output { status: ExitStatus::from_raw(0), stdout, stderr: vec![] })
            }));
        });
        let result = (|| -> Result<()> {
            let targets = args!["+OmegaInit.Prelude:olean"];
            assert_eq!(
                input_key(PRELUDE_PROFILE, &graph, &descriptor, &targets)?,
                input_key(PRELUDE_PROFILE, &changed, &descriptor, &targets)?,
            );
            let targets = args![format!("+{selected}:olean")];
            assert_ne!(
                input_key(ISOLATED_PROFILE, &graph, &descriptor, &targets)?,
                input_key(ISOLATED_PROFILE, &changed, &descriptor, &targets)?,
            );
            assert_ne!(
                input_key(HOSTED_PROFILE, &graph, &descriptor, &targets)?,
                input_key(ISOLATED_PROFILE, &graph, &descriptor, &targets)?,
            );
            assert_ne!(
                input_key(HOSTED_PROFILE, &graph, &descriptor, &targets)?,
                input_key(HOSTED_PROFILE, &changed, &descriptor, &targets)?,
            );
            Ok(())
        })();
        MOCK.with(|mock| mock.borrow_mut().take());
        result
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Product {
    bundle: PathBuf,
    source: String,
    receipt_sha256: String,
    hosted: Option<Box<Product>>,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct HostedHandoff {
    work: tempfile::TempDir,
    publisher: PathBuf,
    parent_key: String,
    incoming: Option<Product>,
    writer: Option<HostedWriter>,
}

#[cfg(not(verus_keep_ghost))]
struct HostedWriter {
    spool: PathBuf,
    descriptor: PathBuf,
    key: String,
    targets: Names,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct Request {
    source: String,
    input_sha256: String,
    files: Names,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct Replay {
    publisher: PathBuf,
    workspace: PathBuf,
    descriptor: PathBuf,
    cache: PathBuf,
    targets: Names,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8b8f2ab7ed0cbbf71da81057b40e7c536faad5027480516ee60f8c598fc25e8 Bind Lake to a private artifact store without enabling remote service access.
pub(crate) fn cache_environment(env: &mut Environment, cache: &Path) {
    env.retain(|name, _| !name.starts_with("LAKE_CACHE_") && !name.starts_with("RESERVOIR_API_"));
    env.insert("LAKE_CACHE_DIR".into(), text(cache));
    env.insert("LAKE_CONFIG".into(), "/dev/null".into());
    env.insert("LAKE_ARTIFACT_CACHE".into(), "true".into());
    env.insert("LAKE_RESTORE_ARTIFACTS".into(), "true".into());
    env.insert("CURL".into(), "/usr/bin/false".into());
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6301b8967d92994afc27a83e3a99ca5f40b0c6a074e654fb74ad82a9422a2316 Hash the normalized isolated Lake inputs and the configured compiler plugin closure.
fn input_key(profile: &str, graph: &Graph, descriptor: &Path, targets: &[String]) -> Result<String> {
    let mut config = lake::config(descriptor)?;
    let libraries = config["lean_lib"]
        .as_array()
        .context("strict libraries missing")?;
    let plugin = libraries
        .iter()
        .find(|item| item["name"].as_str() == Some("OmegaChecks.InitCompiler"))
        .context("strict compiler plugin missing")?;
    let mut roots: Names = plugin["roots"].clone().try_into()?;
    roots.extend(args![
        "OmegaInit.Prelude",
        "OmegaChecks.InitPort.Alternatives"
    ]);
    if profile != PRELUDE_PROFILE {
        roots.extend(targets.iter().map(|target| {
            target.strip_prefix('+').and_then(|name| name.strip_suffix(":olean"))
                .map(str::to_owned).context("invalid isolated compiler facet")
        }).collect::<Result<Names>>()?);
    }
    let mut inputs = Vec::new();
    for name in scope::closure(graph, &roots)? {
        let dir = if matches!(root(&name), "OmegaInit" | "OmegaMathlib") {
            "strict"
        } else {
            "src"
        };
        let file = at(Path::new(dir), &name, "lean");
        inputs.push((text(&file), sha(bytes(path(file))?)));
    }
    let links: Names = config["moreLinkArgs"].clone().try_into()?;
    let [seed] = links.as_slice() else {
        bail!("unexpected strict native link arguments")
    };
    let seed = sha(bytes(seed)?);
    config["moreLinkArgs"] = toml::Value::try_from([&seed])?;
    let normalized = toml::to_string(&config)?.replace(&format!("{}/", checkout().display()), "");
    let mut identity = json!({
        "schema": "omega-strict-facets/v1",
        "platform": [std::env::consts::OS, std::env::consts::ARCH],
        "toolchain": sha(bytes(path("lean-toolchain"))?),
        "lean": output(&argv!["lean", "--version"], Some(&clean()), None)?.trim(),
        "manifest": sha(bytes(path("checks/mathlib/lake-manifest.json"))?),
        "descriptor": normalized, "targets": targets, "sources": inputs
    });
    if profile != PRELUDE_PROFILE {
        ensure!(
            std::env::var_os("LEAN_CC").is_none(),
            "isolated compiler product requires the pinned Lean compiler driver"
        );
        identity["schema"] = if profile == HOSTED_PROFILE {
            json!("omega-strict-hosted-facets/v1")
        } else {
            json!("omega-strict-isolated-facets/v1")
        };
        identity["native"] = json!({
            "compiler": output(&argv!["leanc", "--version"], Some(&clean()), None)?
                .lines().filter(|line| !line.starts_with("InstalledDir:")).collect::<Vec<_>>().join("\n"),
            "runner_image": [std::env::var("ImageOS").ok(), std::env::var("ImageVersion").ok()]
        });
    }
    Ok(sha(serde_json::to_vec(&identity)?))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d407cee601a93f931aa2588b8bcfa7541bea693493caf19bf412d3d3d68fdc23 Bind the exact mixed witness inputs to their admitted isolated parent key.
fn hosted_key(graph: &Graph, descriptor: &Path, targets: &[String], parent: &str) -> Result<String> {
    ensure!(!parent.is_empty(), "missing isolated parent key");
    let inputs = input_key(HOSTED_PROFILE, graph, descriptor, targets)?;
    Ok(sha(serde_json::to_vec(&json!({"parent":parent,"hosted":inputs}))?))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 575a4558df34d3a3f712369dc9e08ba8ba58e8188ed0ece8a77e6ee89fe0c17e Invoke shared facet staging or no-build replay in the selected workspace.
fn facets(replay: &Replay, mode: &str, stage: &Path) -> Result<()> {
    let mut argv = args![
        &replay.publisher,
        "compiler-artifact-facets",
        "--file",
        &replay.descriptor,
        mode,
        "omegamath",
        &replay.cache,
        stage
    ];
    argv.extend(replay.targets.iter().cloned());
    let mut env = clean();
    cache_environment(&mut env, &replay.cache);
    checked(
        &argv,
        invoke(&replay.workspace, &argv, Some(&env), None, false)?,
    )?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c37d05c8504671cf0b422747f633a9824c189539d92fcb532840d95710cda221 Read the locally issued replay request and run the actual Lake verifier.
pub(crate) fn replay(request: &Path, stage: &Path) -> Result<()> {
    facets(&super::json(request)?, "restore", stage)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c4adcd3ccc25b150e7d8e3dd64c601b3cbc383e964e54eafbf39e03245ff6a5 Restore protected bytes before exposing the Lake artifact mapping to the live build.
fn fetch(
    profile: &str,
    reader: &Path,
    publisher: &Path,
    descriptor: &Path,
    work: &Path,
    key: &str,
    targets: &Names,
) -> Result<Option<(PathBuf, Option<Product>)>> {
    let raw = output(
        &argv![reader, "fetch-compiler-product", profile, key, work],
        None,
        None,
    )?;
    let Some(product) = serde_json::from_str::<Option<Product>>(&raw)? else {
        return Ok(None);
    };
    let cache = restore_product(&product, publisher, descriptor, work, key, targets)?;
    let label = if profile == PRELUDE_PROFILE { "Strict" } else { "Strict isolated" };
    println!("{label} compiler product restored from {}", product.source);
    let hosted = product.hosted
        .filter(|hosted| hosted.source == product.source && hosted.bundle == product.bundle.join("hosted"))
        .map(|hosted| *hosted);
    Ok(Some((cache, hosted)))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6440e12c14f0c30c54bff8a48883533eb8a2e43aa32884979d9a995ca1b76ba1 Admit the exact receipt and run the no-build verifier before handing its private Lake map to the live build.
fn restore_product(
    product: &Product,
    publisher: &Path,
    descriptor: &Path,
    work: &Path,
    key: &str,
    targets: &Names,
) -> Result<PathBuf> {
    let bundle = product.bundle.canonicalize()?;
    ensure!(
        bundle.starts_with(work) && bundle != work,
        "strict product bundle is outside private work"
    );
    let receipt: Value = super::json(bundle.join("receipt.json"))?;
    let request: Request = serde_json::from_value(receipt["request"].clone())?;
    ensure!(
        request.source == product.source && request.input_sha256 == key,
        "strict product identity differs from request"
    );
    let request_file = work.join("product-request.json");
    fs::write(&request_file, serde_json::to_vec(&request)?)?;

    let workspace = work.join("replay");
    fs::create_dir(&workspace)?;
    let mut config = lake::config(descriptor)?;
    let mut manifest: Value = super::json(path("checks/mathlib/lake-manifest.json"))?;
    let packages = path(lake::MATHLIB).join(
        manifest["packagesDir"]
            .as_str()
            .context("missing package directory")?,
    );
    config
        .as_table_mut()
        .context("invalid strict descriptor")?
        .insert("packagesDir".into(), text(&packages).into());
    config["buildDir"] = text(workspace.join("build")).into();
    if let Some(basis) = config.get("leanLibDir").and_then(toml::Value::as_str) {
        let basis = Path::new(basis);
        let view = workspace.join("hosted");
        for file in hosted::foundation_files(basis)? {
            let target = view.join(file.strip_prefix(basis)?);
            fs::create_dir_all(target.parent().context("missing Hosted output parent")?)?;
            std::os::unix::fs::symlink(&file, target)?;
        }
        for file in files(&basis.join("OmegaChecks/InitCompiler"))? {
            let target = view.join(file.strip_prefix(basis)?);
            fs::create_dir_all(target.parent().context("missing Hosted compiler parent")?)?;
            fs::copy(&file, target)?;
        }
        config["leanLibDir"] = text(view).into();
    }
    manifest["packagesDir"] = json!(packages);
    let replay_file = workspace.join("omega-isolated.toml");
    fs::write(&replay_file, toml::to_string(&config)?)?;
    fs::write(
        workspace.join("lake-manifest.json"),
        serde_json::to_vec(&manifest)?,
    )?;
    fs::copy(path("lean-toolchain"), workspace.join("lean-toolchain"))?;
    let cache = work.join("lake-cache");
    let replay_request = work.join("facet-replay.json");
    fs::write(
        &replay_request,
        serde_json::to_vec(&Replay {
            publisher: publisher.to_owned(),
            workspace,
            descriptor: replay_file,
            cache: cache.clone(),
            targets: targets.clone(),
        })?,
    )?;
    run(
        &argv![
            publisher,
            "restore-generated-product",
            &request_file,
            &bundle,
            &product.receipt_sha256,
            work.join("verified-bundle"),
            "--",
            std::env::current_exe()?,
            "strict-cache-replay",
            replay_request
        ],
        Some(&clean()),
    )?;
    Ok(cache)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 46ec458eea2d5793e3e60804621bdf71ffd54b4ffbd7baffe919489a8b932c00 Admit the mixed witnesses against the current hosted projection and preserve the original build on a cache miss.
pub(crate) fn hosted_profile(
    graph: &Graph,
    descriptor: &Path,
    args: &[String],
    handoff: Option<HostedHandoff>,
) -> Result<()> {
    let targets = lake::strict_isolated_targets(graph, args, false);
    let Some(handoff) = handoff.filter(|_| !targets.is_empty()) else {
        return lake::profile_with_cache(descriptor, args, None);
    };
    let key = match hosted_key(graph, descriptor, &targets, &handoff.parent_key) {
        Ok(key) => key,
        Err(error) => {
            eprintln!("Strict Hosted compiler inputs unavailable: {error:#}");
            return lake::profile_with_cache(descriptor, args, None);
        }
    };
    if let Some(child) = handoff.incoming {
        let verified = restore_product(&child, &handoff.publisher, descriptor, handoff.work.path(), &key, &targets)
            .and_then(|cache| {
                let probe = [args!["--no-build"], args.to_vec()].concat();
                lake::profile_with_cache(descriptor, &probe, Some(&cache))
            });
        match verified {
            Ok(()) => {
                println!("Strict Hosted compiler product restored from {}", child.source);
                return Ok(());
            }
            Err(error) => eprintln!("Strict Hosted compiler product unavailable: {error:#}"),
        }
    }
    lake::profile_with_cache(descriptor, args, None)?;
    if let Some(writer) = handoff.writer {
        let result = (|| -> Result<()> {
            let parent = writer.spool.join(ISOLATED_PROFILE);
            if !parent.try_exists()? {
                let staging = tempfile::tempdir_in(handoff.work.path())?;
                stage(ISOLATED_PROFILE, graph, &handoff.publisher, &writer.descriptor,
                    staging.path(), &writer.spool, &writer.key, &writer.targets)?;
            }
            let receipt: Value = super::json(parent.join("receipt.json"))?;
            ensure!(receipt["request"]["input_sha256"] == writer.key,
                "Strict Hosted parent receipt differs from the selected isolated product");
            let staging = tempfile::tempdir_in(handoff.work.path())?;
            stage(HOSTED_PROFILE, graph, &handoff.publisher, descriptor,
                staging.path(), &parent, &key, &targets)
        })();
        if let Err(error) = result {
            eprintln!("Strict Hosted compiler product could not be staged: {error:#}");
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 26c2ce4ba058e0a83b37da0484ba8e11ca06f2f8da9f75e249200d4f28897a71 Create the writer spool and package the facets after the live Lake build has succeeded.
fn stage(
    profile: &str,
    graph: &Graph,
    publisher: &Path,
    descriptor: &Path,
    work: &Path,
    spool: &Path,
    key: &str,
    targets: &Names,
) -> Result<()> {
    let staged = work.join("facets");
    facets(
        &Replay {
            publisher: publisher.to_owned(),
            workspace: path(lake::MATHLIB),
            descriptor: descriptor.to_owned(),
            cache: work.join("stage-cache"),
            targets: targets.clone(),
        },
        "stage",
        &staged,
    )?;
    let parent: Option<Request> = if profile == HOSTED_PROFILE {
        let receipt: Value = super::json(spool.join("receipt.json"))?;
        Some(serde_json::from_value(receipt["request"].clone())?)
    } else {
        None
    };
    let observed = if let Some(parent) = &parent {
        hosted_key(graph, descriptor, targets, &parent.input_sha256)?
    } else {
        input_key(profile, graph, descriptor, targets)?
    };
    ensure!(
        observed == key,
        "strict compiler inputs changed during preparation"
    );
    let mut files: Names = files(&staged)?
        .iter()
        .map(|file| Ok(text(file.strip_prefix(&staged)?)))
        .collect::<Result<_>>()?;
    files.sort();
    let source = output(&argv!["git", "rev-parse", "HEAD"], Some(&clean()), None)?;
    ensure!(parent.as_ref().is_none_or(|parent| parent.source == source.trim()),
        "Strict Hosted parent was staged by another source");
    let request = work.join("write-request.json");
    fs::write(
        &request,
        serde_json::to_vec(&Request {
            source: source.trim().into(),
            input_sha256: key.into(),
            files,
        })?,
    )?;
    fs::create_dir_all(spool).context("create strict compiler product spool")?;
    output(
        &argv![
            publisher,
            "stage-generated-product",
            request,
            staged,
            spool.join(profile)
        ],
        Some(&clean()),
        None,
    )?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9fc78f6dab3b02762d0404ab8e6aa6666878f42e04d412241c8381dcbd4f4f1d Apply a verified private Lake restore and preserve the observed live build status.
pub(crate) fn profile(
    graph: &Graph,
    descriptor: &Path,
    args: &[String],
    explicit: bool,
    reusable: Option<&[String]>,
) -> Result<Option<HostedHandoff>> {
    let publisher = std::env::var_os("OMEGA_COMPILER_PRODUCT_PUBLISHER").map(PathBuf::from);
    let reader = std::env::var_os("OMEGA_COMPILER_PRODUCT_READER").map(PathBuf::from);
    let spool = std::env::var_os("OMEGA_COMPILER_PRODUCT_SPOOL").map(PathBuf::from);
    let Some(publisher) = publisher.filter(|p| p.is_absolute()) else {
        return lake::profile_with_cache(descriptor, args, None).map(|_| None);
    };
    let spool = spool.filter(|p| p.is_absolute());
    let reader = reader.filter(|p| p.is_absolute());
    let reusable_args = reusable.unwrap_or(args);
    let isolated = lake::strict_isolated_targets(graph, reusable_args, explicit);
    let prelude = lake::strict_product_targets(graph, reusable_args, explicit)?;
    if (isolated.is_empty() && prelude.is_empty())
        || (reader.is_none() && spool.is_none())
        || FIRST_PROFILE.set(()).is_err()
    {
        return lake::profile_with_cache(descriptor, args, None).map(|_| None);
    }
    let local_library = path(lake::BUILD).join("lib/lean");
    let local_current = if args.iter().all(|target| at(
        &local_library, target.trim_start_matches('+'), "olean",
    ).is_file()) {
        let current = [args!["--no-cache", "--no-build"], args.to_vec()].concat();
        lake::profile_with_cache(descriptor, &current, None).is_ok()
    } else {
        false
    };
    if local_current && spool.is_none() {
        return Ok(None);
    }
    let work = match tempfile::tempdir_in(path(".lake")) {
        Ok(work) => work,
        Err(error) => {
            eprintln!("Strict compiler product requires private storage: {error:#}");
            if local_current {
                return Ok(None);
            }
            return lake::profile_with_cache(descriptor, args, None).map(|_| None);
        }
    };
    let mut cached = None;
    let mut missing = Vec::new();
    let mut writer = None;
    let mut incoming = None;
    let mut parent_key = String::new();
    for (profile, targets) in [(ISOLATED_PROFILE, isolated), (PRELUDE_PROFILE, prelude)] {
        if targets.is_empty() {
            continue;
        }
        let key = match input_key(profile, graph, descriptor, &targets) {
            Ok(key) => key,
            Err(error) => {
                eprintln!("{profile} compiler product input unavailable: {error:#}");
                continue;
            }
        };
        if reusable.is_some() && profile == ISOLATED_PROFILE {
            parent_key = key.clone();
            writer = spool.as_ref().map(|spool| HostedWriter {
                spool: spool.clone(),
                descriptor: descriptor.to_owned(),
                key: key.clone(),
                targets: targets.clone(),
            });
        }
        let local = work.path().join(profile);
        let fetched = reader.as_ref().filter(|_| !local_current)
            .map(|reader| {
                fs::create_dir(&local)?;
                fetch(profile, reader, &publisher, descriptor, &local, &key, &targets)
            });
        match fetched {
            Some(Ok(Some((cache, hosted)))) => {
                cached = Some(cache);
                if reusable.is_some() && profile == ISOLATED_PROFILE {
                    incoming = hosted;
                }
                break;
            }
            Some(Err(error)) => eprintln!("{profile} compiler product unavailable: {error:#}"),
            _ => (),
        }
        if spool.as_ref().is_some_and(|spool| !spool.join(profile).exists()) {
            missing.push((profile, key, targets));
        }
    }
    if !local_current {
        lake::profile_with_cache(descriptor, args, cached.as_deref())?;
    }
    if let Some(spool) = spool {
        for (profile, key, targets) in missing {
            let staging = tempfile::tempdir_in(work.path());
            let result = staging.map_err(anyhow::Error::from).and_then(|staging| stage(
                profile, graph, &publisher, descriptor, staging.path(), &spool, &key, &targets,
            ));
            if let Err(error) = result {
                eprintln!("{profile} compiler product could not be staged: {error:#}");
            }
        }
    }
    Ok((incoming.is_some() || writer.is_some()).then_some(HostedHandoff {
        work,
        publisher,
        parent_key,
        incoming,
        writer,
    }))
}
