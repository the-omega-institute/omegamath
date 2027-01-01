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
        let result = input_key(&graph, &descriptor, &targets).and_then(|key| {
            stage(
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
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Product {
    bundle: PathBuf,
    source: String,
    receipt_sha256: String,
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
// verus-boundary 37fefaa6ad5b89b1e7d958de3f86eb40f22e00f9d59c718bd1374701d562eaa7 Hash the normalized isolated Lake inputs and the configured compiler plugin closure.
fn input_key(graph: &Graph, descriptor: &Path, targets: &[String]) -> Result<String> {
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
    Ok(sha(serde_json::to_vec(&json!({
        "schema": "omega-strict-facets/v1",
        "platform": [std::env::consts::OS, std::env::consts::ARCH],
        "toolchain": sha(bytes(path("lean-toolchain"))?),
        "lean": output(&argv!["lean", "--version"], Some(&clean()), None)?.trim(),
        "manifest": sha(bytes(path("checks/mathlib/lake-manifest.json"))?),
        "descriptor": normalized, "targets": targets, "sources": inputs
    }))?))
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
// verus-boundary d25d495c251ce5ec5de368a928234b0246f94b020a85d18c42159d24afe61f97 Restore protected bytes before exposing the Lake artifact mapping to the live build.
fn fetch(
    reader: &Path,
    publisher: &Path,
    descriptor: &Path,
    work: &Path,
    key: &str,
    targets: &Names,
) -> Result<Option<PathBuf>> {
    let raw = output(
        &argv![reader, "fetch-compiler-product", "strict", key, work],
        None,
        None,
    )?;
    let Some(product) = serde_json::from_str::<Option<Product>>(&raw)? else {
        return Ok(None);
    };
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
    println!("Strict compiler product restored from {}", product.source);
    Ok(Some(cache))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 14ad75b022f6482a34eb42c855484d089a8ccb0060b619cf39a7d2101b48b5ac Create the writer spool and package the facets after the live Lake build has succeeded.
fn stage(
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
    ensure!(
        input_key(graph, descriptor, targets)? == key,
        "strict compiler inputs changed during preparation"
    );
    let mut files: Names = files(&staged)?
        .iter()
        .map(|file| Ok(text(file.strip_prefix(&staged)?)))
        .collect::<Result<_>>()?;
    files.sort();
    let source = output(&argv!["git", "rev-parse", "HEAD"], Some(&clean()), None)?;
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
    run(
        &argv![
            publisher,
            "stage-generated-product",
            request,
            staged,
            spool.join("strict")
        ],
        Some(&clean()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 70cf5b78fdd2d66f7de7224d5cc1ecbd4257202988385167d2c542ed3e4a67fa Apply a verified private Lake restore and preserve the observed live build status.
pub(crate) fn profile(
    graph: &Graph,
    descriptor: &Path,
    args: &[String],
    explicit: bool,
) -> Result<()> {
    let publisher = std::env::var_os("OMEGA_COMPILER_PRODUCT_PUBLISHER").map(PathBuf::from);
    let reader = std::env::var_os("OMEGA_COMPILER_PRODUCT_READER").map(PathBuf::from);
    let spool = std::env::var_os("OMEGA_COMPILER_PRODUCT_SPOOL").map(PathBuf::from);
    let Some(publisher) = publisher.filter(|p| p.is_absolute()) else {
        return lake::profile_with_cache(descriptor, args, None);
    };
    let spool = spool.filter(|p| p.is_absolute() && !p.join("strict").exists());
    let reader = reader.filter(|p| p.is_absolute());
    let targets = lake::strict_product_targets(graph, args, explicit)?;
    if targets.is_empty() || (reader.is_none() && spool.is_none()) || FIRST_PROFILE.set(()).is_err()
    {
        return lake::profile_with_cache(descriptor, args, None);
    }
    let (work, key) = match tempfile::tempdir_in(path(".lake"))
        .map_err(anyhow::Error::from)
        .and_then(|work| Ok((work, input_key(graph, descriptor, &targets)?)))
    {
        Ok(preparation) => preparation,
        Err(error) => {
            eprintln!("Strict compiler product input unavailable: {error:#}");
            return lake::profile_with_cache(descriptor, args, None);
        }
    };
    let mut cache = None;
    if let Some(reader) = reader {
        match fetch(&reader, &publisher, descriptor, work.path(), &key, &targets) {
            Ok(restored) => cache = restored,
            Err(error) => eprintln!("Strict compiler product unavailable: {error:#}"),
        }
    }
    lake::profile_with_cache(descriptor, args, cache.as_deref())?;
    if let Some(spool) = spool.filter(|_| cache.is_none()) {
        if let Err(error) = stage(
            graph,
            &publisher,
            descriptor,
            work.path(),
            &spool,
            &key,
            &targets,
        ) {
            eprintln!("Strict compiler product could not be staged: {error:#}");
        }
    }
    Ok(())
}
