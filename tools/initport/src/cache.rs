#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Read};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use walkdir::WalkDir;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (schema && source && input),
))]
fn receipt_matches(schema: bool, source: bool, input: bool) -> bool {
    schema && source && input
}

#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "omega-initport-lean/v2";
#[cfg(not(verus_keep_ghost))]
const DECLARED_INPUTS: &[&str] = &[
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "checks/mathlib/lean-toolchain",
    "checks/mathlib/lakefile.toml",
    "checks/mathlib/lake-manifest.json",
    "tools/audit/Cargo.toml",
    "tools/audit/Cargo.lock",
    "tools/audit/src",
    "tools/initport/Cargo.toml",
    "tools/initport/Cargo.lock",
    "tools/initport/src",
    "src/OmegaChecks",
    "strict/OmegaChecks/InitPort",
    "strict/OmegaInit",
    "strict/OmegaInit.lean",
];
#[cfg(not(verus_keep_ghost))]
const METADATA: [&str; 3] = [
    "interface-rejections.jsonl",
    "inventory.jsonl",
    "modules.json",
];

#[cfg(not(verus_keep_ghost))]
pub struct Scope<'a> {
    pub roots: &'a [String],
    pub exclude: &'a [String],
    pub isolated: bool,
    pub native_replay: bool,
}

#[cfg(not(verus_keep_ghost))]
pub struct Identity {
    source: String,
    input_sha256: String,
    native_replay: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Scope<'_> {
    // verus-boundary e65d2a45a6ff632cda3580c862456163bbbeab370fd8c12fdcdde2b8dce027c2 Convert the selected official module names to safe explicit Lean imports.
    pub fn check(&self) -> Result<()> {
        ensure!(
            !self.roots.is_empty(),
            "generated cache requires an explicit Init root"
        );
        for root in self.roots {
            ensure!(
                (root == "Init" || root.starts_with("Init."))
                    && root.split('.').all(|part| {
                        !part.is_empty()
                            && part
                                .bytes()
                                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
                    }),
                "invalid cached Init root: {root}"
            );
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 386cb1de285afd39229be55421d7b705439c8e29b342f65f788aef6aee2bbbf8 Read the tracked and untracked checkout state and bind the current commit after checking cleanliness.
fn source() -> Result<String> {
    ensure!(
        cmd!(
            "git",
            "status",
            "--porcelain=v1",
            "--untracked-files=normal"
        )
        .checked()?
        .is_empty(),
        "generated cache requires a clean source checkout"
    );
    Ok(cmd!("git", "rev-parse", "--verify", "HEAD")
        .checked()?
        .trim()
        .into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2a39c558b23ccabcb1f7ea8e54950d8dc79579061101c6402b79381ef5a51cf3 Enumerate regular files from the application-owned declared root, rejecting links and unexpected members.
fn regular_files(root: &Path) -> Result<Vec<PathBuf>> {
    let mut result = Vec::new();
    ensure!(
        root.symlink_metadata()?.is_dir(),
        "expected a directory: {}",
        root.display()
    );
    for row in WalkDir::new(root).min_depth(1).sort_by_file_name() {
        let row = row?;
        if row.file_type().is_file() {
            result.push(row.into_path());
        } else {
            ensure!(
                row.file_type().is_dir(),
                "unexpected generated path: {}",
                row.path().display()
            );
        }
    }
    result.sort_unstable();
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b56560a0e54d5a6eb25460d05fdf7f9aafd7261e4d5eaa0b957923e35fa1fd2 Replace the blob of the root Lake configuration by its settings without the package version, which Lake does not use for compilation.
fn tracked_inputs(tracked: &str, config: &str) -> Result<String> {
    let mut table = toml::from_str::<toml::Table>(config)?;
    table.remove("version");
    let config = serde_json::to_string(&table)?;
    Ok(tracked
        .lines()
        .map(|row| match row.split_once('\t') {
            Some((_, "lakefile.toml")) => format!("lakefile.toml\t{config}\n"),
            _ => format!("{row}\n"),
        })
        .collect())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary de5655dff84b0f3208a61ba18cf0f5c4b05e9a877d57b2e1fce9720026380a76 Frame scoped selection and hash the exact selected strict seed and native seed bytes.
fn input_digest(
    scope: &Scope<'_>,
    stage: &Path,
    lean: &str,
    heartbeats: Option<&str>,
    tracked: &str,
    config: &str,
    native_abi: Option<&str>,
) -> Result<String> {
    let tracked = tracked_inputs(tracked, config)?;
    let heartbeats = match heartbeats {
        Some(value) if !value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit()) => {
            let significant = value.trim_start_matches('0');
            if significant.is_empty() {
                "0"
            } else {
                significant
            }
        }
        _ => "5000",
    };
    let mut hash = Sha256::new();
    hash.update(serde_json::to_vec(&json!([
        SCHEMA,
        scope.roots,
        scope.exclude,
        scope.isolated,
        lean,
        heartbeats,
        tracked,
        scope.native_replay,
        native_abi,
    ]))?);
    for name in ["seed", "seed-native"] {
        let directory = stage.join(name);
        if name == "seed-native" && !directory.try_exists()? {
            continue;
        }
        for path in regular_files(&directory)? {
            let relative = path
                .strip_prefix(stage)?
                .to_str()
                .context("non-Unicode seed input")?;
            let mut bytes = Sha256::new();
            let count = io::copy(&mut fs::File::open(&path)?, &mut bytes)?;
            hash.update(serde_json::to_vec(&json!([relative, count]))?);
            hash.update(bytes.finalize());
        }
    }
    Ok(format!("{:x}", hash.finalize()))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f33a265d8cb79b943ae06892045421aa8bce2f6d4694e0916ee18e739e516cce Obtain the same source and effective scoped input from either a producer or a reader.
pub fn identity(scope: &Scope<'_>, stage: &Path) -> Result<Identity> {
    scope.check()?;
    let source = source()?;
    let lean = cmd!("lean", "--version").checked()?;
    let native_abi = if scope.native_replay {
        ensure!(
            std::env::var_os("LEAN_CC").is_none(),
            "native generated cache requires the pinned Lean compiler driver"
        );
        let description = cmd!("leanc", "--version").checked()?;
        Some(
            description
                .lines()
                .filter(|line| !line.starts_with("InstalledDir:"))
                .collect::<Vec<_>>()
                .join("\n"),
        )
    } else {
        None
    };
    let tracked = cmd!(
        "git",
        "-c",
        "core.quotePath=true",
        "ls-tree",
        "--full-tree",
        "-r",
        &source,
        "--"
    )
    .args(DECLARED_INPUTS.iter().copied())
    .checked()?;
    ensure!(
        !tracked.is_empty(),
        "missing declared generated product inputs"
    );
    let config = fs::read_to_string("lakefile.toml")?;
    let heartbeats = std::env::var_os("OMEGA_PORT_HEARTBEATS");
    let heartbeats = heartbeats
        .as_deref()
        .map(|value| value.to_str().context("non-Unicode OMEGA_PORT_HEARTBEATS"))
        .transpose()?;
    Ok(Identity {
        source,
        input_sha256: input_digest(
            scope,
            stage,
            lean.trim(),
            heartbeats,
            &tracked,
            &config,
            native_abi.as_deref(),
        )?,
        native_replay: scope.native_replay,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a877bdd0756769754cce6dda97e6b2b5b6c8560a0dada7c85f2211ece7b73ac4 Select files for the scoped Lean consumer and forward its exact request to the existing publisher.
pub fn stage(
    publisher: &Path,
    bundle: &Path,
    scratch: &Path,
    product: &Path,
    key: &Identity,
) -> Result<()> {
    ensure!(
        source()? == key.source,
        "generation source changed during build"
    );
    let transfer = scratch.join("cache-product");
    fs::create_dir(&transfer)?;
    let mut files = regular_files(&product.join("lib"))?;
    ensure!(!files.is_empty(), "generated Lean library is empty");
    if key.native_replay {
        validate_native(product)?;
        let native = regular_files(&product.join("native"))?;
        ensure!(
            native
                .iter()
                .all(|path| path.extension().is_some_and(|ext| ext == "o")),
            "unexpected non-object native product member"
        );
        files.extend(native);
    }
    files.extend(METADATA.iter().map(|name| product.join(name)));
    let mut members = Vec::with_capacity(files.len());
    for path in files {
        ensure!(
            path.symlink_metadata()?.is_file(),
            "expected a regular product file"
        );
        let relative = path.strip_prefix(product)?;
        let destination = transfer.join(relative);
        fs::create_dir_all(destination.parent().context("missing product parent")?)?;
        fs::hard_link(&path, destination)?;
        members.push(
            relative
                .to_str()
                .context("non-Unicode generated path")?
                .to_owned(),
        );
    }
    members.sort_unstable();
    let request = scratch.join("generated-product-request.json");
    write_json(
        &request,
        json!({"source": key.source, "input_sha256": key.input_sha256, "files": members}),
    )?;
    cmd!(
        publisher,
        "stage-generated-product",
        request,
        transfer,
        bundle
    )
    .run()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5cd379c259f1bad78a78efada2c19d8b3626b67940194150411af2291e7213a6 Read the authenticated member list while keeping local source and effective-input identity authoritative.
fn reader_request(bundle: &Path, digest: &str, key: &Identity) -> Result<Value> {
    const MAX_RECEIPT: u64 = 128 * 1024 * 1024;
    let path = bundle.join("receipt.json");
    ensure!(
        path.symlink_metadata()?.is_file(),
        "expected a regular generated receipt"
    );
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(MAX_RECEIPT + 1)
        .read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() as u64 <= MAX_RECEIPT && format!("{:x}", Sha256::digest(&bytes)) == digest,
        "generated receipt digest mismatch"
    );
    let receipt: Value = serde_json::from_slice(&bytes)?;
    let request = &receipt["request"];
    ensure!(
        receipt_matches(
            receipt["schema"] == "lean-generated-product/v1",
            request["source"] == key.source,
            request["input_sha256"] == key.input_sha256,
        ),
        "generated receipt has a different source or inputs"
    );
    let files = request["files"]
        .as_array()
        .context("missing cached Lean product inventory")?;
    ensure!(
        files
            .iter()
            .any(|path| path.as_str().is_some_and(|path| path.starts_with("lib/")))
            && METADATA
                .iter()
                .all(|name| files.iter().any(|path| path == name))
            && files.iter().all(|path| {
                path.as_str().is_some_and(|path| {
                    METADATA.contains(&path)
                        || path.starts_with("lib/")
                        || (key.native_replay
                            && path.starts_with("native/")
                            && path.ends_with(".o"))
                })
            })
            && (!key.native_replay
                || files.iter().any(|path| {
                    path.as_str().is_some_and(|path| {
                        path.starts_with("native/generated/") && path.ends_with(".o")
                    })
                })),
        "unexpected cached product inventory"
    );
    Ok(json!({"source": key.source, "input_sha256": key.input_sha256, "files": files}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bb8b826897253a41762de682315cf4dcf46ff403bf30f6e826414e364faf9440 Invoke the cache transport with the locally recomputed request and current binary as private consumer.
pub fn restore(
    publisher: &Path,
    bundle: &Path,
    digest: &str,
    producer_source: Option<&str>,
    output: &Path,
    scope: &Scope<'_>,
) -> Result<()> {
    let output = std::path::absolute(output)?;
    ensure!(
        !output.try_exists()?,
        "output directory already exists: {}",
        output.display()
    );
    let parent = output.parent().context("missing generated output parent")?;
    fs::create_dir_all(parent)?;
    let stage = Builder::new()
        .prefix(".init-cache-request-")
        .tempdir_in(parent)?;
    let seed = Path::new(DEFAULT_SEED);
    ensure!(
        seed.join("OmegaInit.olean.private").is_file(),
        "compiled strict OmegaInit seed missing"
    );
    build::snapshot_seed(seed, stage.path(), Some(Path::new("strict")), seed)?;
    let mut key = identity(scope, stage.path())?;
    if let Some(producer_source) = producer_source {
        key.source = producer_source.to_owned();
    }
    let request = stage.path().join("generated-product-request.json");
    write_json(&request, reader_request(bundle, digest, &key)?)?;
    let mut invocation = cmd!(
        publisher,
        "restore-generated-product",
        request,
        bundle,
        digest,
        output,
        "--",
        std::env::current_exe()?,
        "validate-generated"
    );
    if scope.isolated {
        invocation.arg("--isolated-only");
    }
    if scope.native_replay {
        invocation.arg("--native-replay");
    }
    for exclusion in scope.exclude {
        invocation.arg(format!("--exclude={exclusion}"));
    }
    for root in scope.roots {
        invocation.arg(format!("--root={root}"));
    }
    invocation.run()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a8d513d6bac705934432986c527188911a6ca68929889fd0346499d28546ae7 Emit the scoped product's independently observed digest to the ordinary audit consumer.
pub fn request(scope: &Scope<'_>) -> Result<()> {
    scope.check()?;
    eprint!("{}", strict_seed()?.checked()?);
    let scratch = tempfile::tempdir_in(".lake")?;
    let seed = Path::new(DEFAULT_SEED);
    build::snapshot_seed(seed, scratch.path(), Some(Path::new("strict")), seed)?;
    let key = identity(scope, scratch.path())?;
    println!(
        "{}",
        json!({"source": key.source, "input_sha256": key.input_sha256})
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3c42164cff6bcecb47d80123b5c787afafab3c8052b4da4d666463123a3885e7 Compile, link and execute the existing native consumer against the product's verified objects.
fn validate_native(product: &Path) -> Result<()> {
    cmd!(
        "lean",
        "--run",
        here("NativeConsumer.lean"),
        product.join("lib")
    )
    .run()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c7999abcbedd10a997d50c089672618dfd7f99e2ac12522796fcb61fdfeb8f42 Replay the exact generated library and verify the current isolated and Hosted consumers before publication.
pub fn validate(product: &Path, scope: &Scope<'_>) -> Result<()> {
    scope.check()?;
    let graph = build::graph(product)?;
    let roots: Vec<_> = scope
        .roots
        .iter()
        .map(|root| format!("Omega{root}"))
        .collect();
    ensure!(
        roots.iter().all(|root| graph.contains_key(root)
            && module(&product.join("lib"), root, "olean").is_file()),
        "restored library does not cover requested Init roots"
    );
    cmd!(
        "lake",
        "build",
        "omegaAudit",
        "+OmegaChecks.InitPort.Kernel"
    )
    .run()?;
    let mut axioms = helper(false, "ExportAxioms");
    axioms
        .arg("--check")
        .arg(product.join("lib"))
        .args(graph.keys())
        .run()?;
    let mut audit = cmd!(
        ".lake/build/bin/omegaAudit",
        "--exact-roots",
        product.join("lib")
    );
    audit.command.envs(omega_audit::audit_environment()?);
    audit
        .args(graph.keys())
        .arg("--")
        .args(build::layers(&graph)?.iter().flatten())
        .run()?;
    let scratch = tempfile::tempdir()?;
    build::check_views(
        scratch.path(),
        product,
        &format!("Omega{}", scope.roots[0]),
        scope.isolated,
        scope.exclude.is_empty(),
        true,
    )?;
    if scope.native_replay {
        validate_native(product)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_new_package_version_keeps_the_generated_inputs() -> Result<()> {
        let stage = tempfile::tempdir()?;
        fs::create_dir(stage.path().join("seed"))?;
        let scope = Scope {
            roots: &["Init.Prelude".into()],
            exclude: &[],
            isolated: false,
            native_replay: false,
        };
        let digest = |root: &str, other: &str, config: &str| {
            let rows = format!(
                "100644 blob {root}\tlakefile.toml\n\
                 100644 blob {other}\tchecks/mathlib/lakefile.toml\n\
                 100644 blob same\tstrict/OmegaInit/Prelude.lean\n"
            );
            input_digest(&scope, stage.path(), "Lean 4.35", None, &rows, config, None)
        };
        let config = "name = \"omegamath\"\nversion = \"0.8.0\"\n\
                      [leanOptions]\nmaxSynthPendingDepth = 3\n\
                      [[lean_lib]]\nname = \"OmegaMath\"\nversion = \"1\"\n";
        let first = digest("a", "x", config)?;
        assert_eq!(first, digest("b", "x", &config.replace("0.8.0", "0.9.0"))?);
        for (old, new) in [
            ("Depth = 3", "Depth = 4"),
            ("\"OmegaMath\"", "\"OmegaInit\""),
            ("version = \"1\"", "version = \"2\""),
        ] {
            assert_ne!(first, digest("b", "x", &config.replace(old, new))?);
        }
        assert_ne!(first, digest("a", "y", config)?);
        assert!(digest("a", "x", "name =").is_err());
        Ok(())
    }

    #[test]
    fn generated_view_identity_binds_root_order_and_selected_seed_bytes() -> Result<()> {
        let stage = tempfile::tempdir()?;
        let roots = vec!["Init.Prelude".into(), "Init.Core".into()];
        let scope = Scope {
            roots: &roots,
            exclude: &[],
            isolated: false,
            native_replay: false,
        };
        let seed = stage.path().join("seed");
        fs::create_dir(&seed)?;
        let part = seed.join("OmegaInit.olean.private");
        fs::write(&part, "seed-a")?;
        let key = input_digest(&scope, stage.path(), "Lean 4.35", None, "tracked-a", "", None)?;
        let native = Scope {
            native_replay: true,
            ..scope
        };
        assert_ne!(
            key,
            input_digest(
                &native,
                stage.path(),
                "Lean 4.35",
                None,
                "tracked-a",
                "",
                Some("abi-a")
            )?
        );
        assert_ne!(
            key,
            input_digest(&scope, stage.path(), "Lean 4.35", None, "tracked-b", "", None)?
        );
        assert_eq!(
            key,
            input_digest(
                &scope,
                stage.path(),
                "Lean 4.35",
                Some("005000"),
                "tracked-a",
                "",
                None,
            )?
        );
        let reverse: Vec<_> = roots.iter().rev().cloned().collect();
        let reordered = Scope {
            roots: &reverse,
            ..scope
        };
        assert_ne!(
            key,
            input_digest(
                &reordered,
                stage.path(),
                "Lean 4.35",
                None,
                "tracked-a",
                "",
                None
            )?
        );
        assert_ne!(
            key,
            input_digest(
                &scope,
                stage.path(),
                "Lean 4.35",
                Some("9000"),
                "tracked-a",
                "",
                None
            )?
        );
        fs::write(&part, "seed-b")?;
        assert_ne!(
            key,
            input_digest(&scope, stage.path(), "Lean 4.35", None, "tracked-a", "", None)?
        );
        Ok(())
    }

    #[test]
    fn exact_receipt_must_match_already_computed_source_and_inputs() -> Result<()> {
        let bundle = tempfile::tempdir()?;
        let identity = Identity {
            source: "a".repeat(40),
            input_sha256: "b".repeat(64),
            native_replay: false,
        };
        let path = bundle.path().join("receipt.json");
        let write = |source: &str, input: &str, member: &str| -> Result<String> {
            let body = serde_json::to_vec(&json!({
                "schema": "lean-generated-product/v1",
                "request": {"source": source, "input_sha256": input, "files": [
                    "modules.json", "inventory.jsonl", "interface-rejections.jsonl", member,
                ]},
            }))?;
            fs::write(&path, &body)?;
            Ok(format!("{:x}", Sha256::digest(&body)))
        };
        let digest = write(
            &identity.source,
            &identity.input_sha256,
            "lib/OmegaInit.olean",
        )?;
        assert!(reader_request(bundle.path(), &digest, &identity).is_ok());
        assert!(reader_request(bundle.path(), &"c".repeat(64), &identity).is_err());
        let changed = write(&identity.source, &"d".repeat(64), "lib/OmegaInit.olean")?;
        assert!(reader_request(bundle.path(), &changed, &identity).is_err());
        let wrong = write(&identity.source, &identity.input_sha256, "native/runtime.o")?;
        assert!(reader_request(bundle.path(), &wrong, &identity).is_err());
        let native = Identity {
            native_replay: true,
            ..identity
        };
        let missing = write(&native.source, &native.input_sha256, "lib/OmegaInit.olean")?;
        assert!(reader_request(bundle.path(), &missing, &native).is_err());
        Ok(())
    }
}
