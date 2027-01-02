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

#[cfg_attr(verus_keep_ghost, verus_spec(guide => ensures
    guide == (path@ == "src/OmegaChecks/InitPort/README.md"@
        || path@ == "src/OmegaChecks/InitPort/README.zh-CN.md"@),
))]
fn initport_guide(path: &str) -> bool {
    path == "src/OmegaChecks/InitPort/README.md" || path == "src/OmegaChecks/InitPort/README.zh-CN.md"
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == if isolated { !owners && !frontends }
    else { owners && complete && (tactics == frontends) },
))]
fn hosted_matches(
    isolated: bool, owners: bool, complete: bool, tactics: bool, frontends: bool,
) -> bool {
    if isolated {
        !owners && !frontends
    } else {
        owners && complete && (tactics == frontends)
    }
}

#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "omega-initport-lean/v3";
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
    isolated: bool,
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
// verus-boundary e443a960ccb8b92ade843542911b1bcd53e7c2e4d275f543d283b69b3afaa76d Record the regular projection output while checking that omitted links belong to its own library.
fn hosted_files(product: &Path) -> Result<Vec<PathBuf>> {
    let view = product.join("hosted");
    ensure!(view.symlink_metadata()?.is_dir(), "expected a Hosted directory");
    let mut files = Vec::new();
    for row in WalkDir::new(&view).min_depth(1) {
        let row = row?;
        if row.file_type().is_file() {
            files.push(row.into_path());
        } else if row.file_type().is_symlink() {
            let expected = product.join("lib").join(row.path().strip_prefix(&view)?);
            ensure!(
                !fs::read_link(row.path())?.is_absolute()
                    && row.path().canonicalize()? == expected.canonicalize()?,
                "Hosted link does not refer to its isolated library: {}",
                row.path().display()
            );
        } else {
            ensure!(row.file_type().is_dir(), "unexpected Hosted product member");
        }
    }
    Ok(files)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6425ea9b9e5d347530a50a4f9d89ad23b59876ec4332eb336569e5cba2495222 Require complete serialized owner groups or pinned frontend groups in the authenticated inventory.
fn hosted_inventory(files: &Set<&str>, isolated: bool) -> Result<()> {
    let mut owners: Map<&str, Set<&str>> = Map::new();
    let mut frontends: Map<&str, Set<&str>> = Map::new();
    for name in files.iter().filter_map(|p| p.strip_prefix("hosted/")) {
        let (owner, part) = name.split_once('.').context("missing Hosted artifact part")?;
        ensure!(
            owner.split('/').all(|component| !component.is_empty() && component.bytes().all(
                |byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'\''
            )),
            "invalid Hosted owner path"
        );
        if let Some(frontend) = owner.strip_prefix("OmegaChecks/InitCompiler/") {
            ensure!(!frontend.contains('/'), "invalid Hosted frontend owner");
            frontends.entry(owner).or_default().insert(part);
        } else {
            let root = owner.split('/').next().context("missing Hosted root")?;
            ensure!(
                ["OmegaInit", "OmegaMathlib", "OmegaMath"].contains(&root)
                    && files.contains(format!("lib/{name}").as_str()),
                "Hosted owner has no corresponding isolated file"
            );
            owners.entry(owner).or_default().insert(part);
        }
    }
    let triplet = Set::from(["olean", "olean.server", "olean.private"]);
    let frontend_parts = Set::from(["olean", "olean.server", "olean.private", "ir", "ir.sig"]);
    let complete = owners.values().all(|parts| parts == &triplet)
        && frontends.values().all(|parts| parts == &frontend_parts);
    ensure!(
        hosted_matches(
            isolated,
            !owners.is_empty(),
            complete,
            files.contains("lib/OmegaInit/Tactics.olean"),
            !frontends.is_empty(),
        ),
        "unexpected or incomplete Hosted inventory"
    );
    Ok(())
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
// verus-boundary c892ad52ee7cab4a9b1e67f779eb256deed08fdeb4be42e736132c783f91627a Frame scoped selection and hash the exact selected strict seed and native seed bytes.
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
    let tracked: String = tracked.split_inclusive('\n').filter(|row| {
        let row = row.strip_suffix('\n').unwrap_or(row);
        !row.split_once('\t').is_some_and(|(_, path)| initport_guide(path))
    }).collect();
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
// verus-boundary e617c784a304f03f6d6fbbf4b6107edf56a6f9fccf26852c76b03e468d25d97b Obtain the same source and effective scoped input from either a producer or a reader.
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
        isolated: scope.isolated,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0d956892bb055c5c02622a83afe5f44eed77832620ce9c4dc4578a7d96f0a52b Select files for the scoped Lean consumer and forward its exact request to the existing publisher.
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
    if !key.isolated {
        files.extend(hosted_files(product)?);
    }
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
    hosted_inventory(&members.iter().map(String::as_str).collect(), key.isolated)?;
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
// verus-boundary 9b7ae593805fcfbe761022674acf682101c0cb998b2b0ff7c2bf3a243d94afd0 Read the authenticated member list while keeping local source and effective-input identity authoritative.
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
                        || path.starts_with("hosted/")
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
    hosted_inventory(&files.iter().filter_map(Value::as_str).collect(), key.isolated)?;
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
// verus-boundary 223aa74982999a423e768b33ccab81fdda8f3c739e97893e28ed58af1d49340a Replay the exact generated library and verify the current isolated and Hosted consumers before publication.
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
    command::root_auditor(&["+OmegaChecks.InitPort.Kernel"]).run()?;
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
        if scope.isolated { build::Views::Isolated } else { build::Views::RestoreHosted },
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
    fn editing_only_the_registered_guides_preserves_the_generated_key() -> Result<()> {
        let stage = tempfile::tempdir()?;
        fs::create_dir(stage.path().join("seed"))?;
        let roots = ["Init.Prelude".into()];
        let scope = Scope { roots: &roots, exclude: &[], isolated: false, native_replay: false };
        let tracked = |implementation, guide| {
            format!("100644 blob {implementation}\tsrc/OmegaChecks/InitPort/Select.lean\n\
                     100644 blob {guide}\tsrc/OmegaChecks/InitPort/README.md\n\
                     100644 blob {guide}\tsrc/OmegaChecks/InitPort/README.zh-CN.md\n\
                     100644 blob {implementation}\tstrict/OmegaInit/Prelude.lean\n")
        };
        let key = |rows: &str| input_digest(&scope, stage.path(), "Lean 4.35", None, rows, "", None);
        let first = key(&tracked("same", "old"))?;
        assert_eq!(first, key(&tracked("same", "new"))?);
        assert_ne!(first, key(&tracked("changed", "new"))?);
        Ok(())
    }

    #[test]
    fn scoped_receipt_accepts_complete_hosted_triplets_and_rejects_partial_or_foreign_parts() -> Result<()> {
        let bundle = tempfile::tempdir()?;
        let identity = Identity {
            source: "a".repeat(40),
            input_sha256: "b".repeat(64),
            native_replay: false,
            isolated: false,
        };
        let check = |hosted: &[&str]| -> Result<bool> {
            let mut files = vec![
                "modules.json", "inventory.jsonl", "interface-rejections.jsonl",
                "lib/OmegaInit/Prelude.olean", "lib/OmegaInit/Prelude.olean.server",
                "lib/OmegaInit/Prelude.olean.private",
            ];
            files.extend_from_slice(hosted);
            let bytes = serde_json::to_vec(&json!({
                "schema": "lean-generated-product/v1",
                "request": {"source":identity.source,"input_sha256":identity.input_sha256,"files":files},
            }))?;
            fs::write(bundle.path().join("receipt.json"), &bytes)?;
            let digest = format!("{:x}", Sha256::digest(&bytes));
            Ok(reader_request(bundle.path(), &digest, &identity).is_ok())
        };
        let parts = [
            "hosted/OmegaInit/Prelude.olean",
            "hosted/OmegaInit/Prelude.olean.server",
            "hosted/OmegaInit/Prelude.olean.private",
        ];
        assert!(check(&parts)?);
        assert!(!check(&[])?);
        assert!(!check(&parts[..2])?);
        assert!(!check(&[
            "hosted/OmegaInit/Foreign.olean",
            "hosted/OmegaInit/Foreign.olean.server",
            "hosted/OmegaInit/Foreign.olean.private",
        ])?);
        Ok(())
    }

    #[test]
    fn hosted_frontends_require_the_tactics_owner_and_complete_parts() -> Result<()> {
        let mut files = Set::from([
            "lib/OmegaInit/Prelude.olean",
            "lib/OmegaInit/Prelude.olean.server",
            "lib/OmegaInit/Prelude.olean.private",
            "hosted/OmegaInit/Prelude.olean",
            "hosted/OmegaInit/Prelude.olean.server",
            "hosted/OmegaInit/Prelude.olean.private",
            "hosted/OmegaChecks/InitCompiler/BinderSyntax.olean",
            "hosted/OmegaChecks/InitCompiler/BinderSyntax.olean.server",
            "hosted/OmegaChecks/InitCompiler/BinderSyntax.olean.private",
            "hosted/OmegaChecks/InitCompiler/BinderSyntax.ir",
        ]);
        assert!(hosted_inventory(&files, false).is_err());
        files.insert("lib/OmegaInit/Tactics.olean");
        assert!(hosted_inventory(&files, false).is_err());
        files.insert("hosted/OmegaChecks/InitCompiler/BinderSyntax.ir.sig");
        hosted_inventory(&files, false)?;
        assert!(hosted_inventory(&files, true).is_err());
        files.insert("hosted/OmegaChecks/InitCompiler/../Audit.olean");
        assert!(hosted_inventory(&files, false).is_err());
        Ok(())
    }

    #[test]
    fn hosted_replay_keeps_projected_bytes_and_constructs_only_relative_library_links() -> Result<()> {
        let product = tempfile::tempdir()?;
        let lib = product.path().join("lib");
        let view = product.path().join("hosted");
        fs::create_dir_all(lib.join("OmegaInit"))?;
        fs::create_dir_all(view.join("OmegaInit"))?;
        fs::write(lib.join("OmegaInit/Prelude.olean"), b"isolated")?;
        fs::write(lib.join("OmegaInit/Prelude.ir.sig"), b"signature")?;
        let projected = view.join("OmegaInit/Prelude.olean");
        fs::write(&projected, b"projected")?;
        let signature = view.join("OmegaInit/Prelude.ir.sig");
        assert_eq!(hosted_files(product.path())?, vec![projected.clone()]);
        omega_audit::restore_view(&lib, &view)?;
        assert_eq!(fs::read(&projected)?, b"projected");
        assert_eq!(fs::read_link(&signature)?, Path::new("../../lib/OmegaInit/Prelude.ir.sig"));
        assert_eq!(fs::read(&signature)?, b"signature");
        assert_eq!(hosted_files(product.path())?, vec![projected]);
        fs::remove_file(&signature)?;
        std::os::unix::fs::symlink("../../lib/OmegaInit/Prelude.olean", &signature)?;
        assert!(hosted_files(product.path()).is_err());
        Ok(())
    }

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
            isolated: true,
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
