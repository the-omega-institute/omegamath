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
const SCHEMA: &str = "omega-initport-lean/v1";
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
}

#[cfg(not(verus_keep_ghost))]
pub struct Identity {
    source: String,
    input_sha256: String,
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
// verus-boundary d15d21238a3ac011f2f5adb524d8adb807741400198d4deb0612426253581874 Frame scoped selection and hash the exact selected strict seed and native seed bytes.
fn input_digest(
    scope: &Scope<'_>,
    stage: &Path,
    lean: &str,
    heartbeats: Option<&str>,
) -> Result<String> {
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
// verus-boundary 73574e0f306d8901f91b5c8d798f27f8f9f2c1857b7806d464f10e2645308508 Obtain the same source and effective scoped input from either a producer or a reader.
pub fn identity(scope: &Scope<'_>, stage: &Path) -> Result<Identity> {
    scope.check()?;
    let source = source()?;
    let lean = cmd!("lean", "--version").checked()?;
    let heartbeats = std::env::var_os("OMEGA_PORT_HEARTBEATS");
    let heartbeats = heartbeats
        .as_deref()
        .map(|value| value.to_str().context("non-Unicode OMEGA_PORT_HEARTBEATS"))
        .transpose()?;
    Ok(Identity {
        source,
        input_sha256: input_digest(scope, stage, lean.trim(), heartbeats)?,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f8db9b735533e2d4bb167d53f95091d44bcac0ff7581f0faba1185b2ff5181d8 Select files for the scoped Lean consumer and forward its exact request to the existing publisher.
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
// verus-boundary afd862ade4f640d9d049233508315b81f3e8ad782eae11ffdafcdf66bd0af620 Read the authenticated member list while keeping local source and effective-input identity authoritative.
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
                path.as_str()
                    .is_some_and(|path| METADATA.contains(&path) || path.starts_with("lib/"))
            }),
        "unexpected cached Lean product inventory"
    );
    Ok(json!({"source": key.source, "input_sha256": key.input_sha256, "files": files}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 61a0717a0cc33d98e0ee68bdeb578ef80eb9ef1158b9747874e6f79ac14fda9d Invoke the cache transport with the locally recomputed request and current binary as private consumer.
pub fn restore(
    publisher: &Path,
    bundle: &Path,
    digest: &str,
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
    let key = identity(scope, stage.path())?;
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
    for exclusion in scope.exclude {
        invocation.arg(format!("--exclude={exclusion}"));
    }
    for root in scope.roots {
        invocation.arg(format!("--root={root}"));
    }
    invocation.run()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9eb2eac54e2a7859d5a06798caf30faa5fc49a4ce6803a238fabd1d6285ff826 Replay the exact generated library and verify the current isolated and Hosted consumers before publication.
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
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_view_identity_binds_root_order_and_selected_seed_bytes() -> Result<()> {
        let stage = tempfile::tempdir()?;
        let roots = vec!["Init.Prelude".into(), "Init.Core".into()];
        let scope = Scope {
            roots: &roots,
            exclude: &[],
            isolated: false,
        };
        let seed = stage.path().join("seed");
        fs::create_dir(&seed)?;
        let part = seed.join("OmegaInit.olean.private");
        fs::write(&part, "seed-a")?;
        let key = input_digest(&scope, stage.path(), "Lean 4.35", None)?;
        assert_eq!(
            key,
            input_digest(&scope, stage.path(), "Lean 4.35", Some("005000"))?
        );
        let reverse: Vec<_> = roots.iter().rev().cloned().collect();
        let reordered = Scope {
            roots: &reverse,
            ..scope
        };
        assert_ne!(
            key,
            input_digest(&reordered, stage.path(), "Lean 4.35", None)?
        );
        assert_ne!(
            key,
            input_digest(&scope, stage.path(), "Lean 4.35", Some("9000"))?
        );
        fs::write(&part, "seed-b")?;
        assert_ne!(key, input_digest(&scope, stage.path(), "Lean 4.35", None)?);
        Ok(())
    }

    #[test]
    fn exact_receipt_must_match_already_computed_source_and_inputs() -> Result<()> {
        let bundle = tempfile::tempdir()?;
        let identity = Identity {
            source: "a".repeat(40),
            input_sha256: "b".repeat(64),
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
        Ok(())
    }
}
