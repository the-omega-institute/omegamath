#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn stage_allowed(owned: bool, shadowed: bool, linked: bool, traced: bool) -> (ok: bool)
    ensures ok == (owned && !shadowed && !linked && traced),
{
    owned && !shadowed && !linked && traced
}

pub fn hosted_cache_fits(index: usize, bytes: u64) -> (ok: bool)
    ensures ok == (index < 8192 && bytes <= 134217728),
{
    index < 8192 && bytes <= 134217728
}

pub fn compatible_measurement(known: bool, identical: bool) -> (accept: bool)
    ensures accept == (!known || identical),
{
    !known || identical
}

const COMPARISON: &str = "comparison";
const COMMON_PRODUCT: &str = "portable-common";
const STRICT_PRODUCT: &str = "portable-strict";
const HOSTED_PRODUCT: &str = "portable-hosted";

fn try_hosted_sibling(status: Option<i32>, available: bool) -> (restore: bool)
    ensures restore == (status == Some(3) && available),
{
    status == Some(3) && available
}

fn product_profile(strict: bool, common: bool, hosted: bool, empty: bool)
    -> (profile: Option<&'static str>)
    ensures profile == if hosted || empty { None }
        else if strict { Some(STRICT_PRODUCT) }
        else if common { Some(COMMON_PRODUCT) } else { Some(COMPARISON) },
{
    if hosted || empty { None }
    else if strict { Some(STRICT_PRODUCT) }
    else if common { Some(COMMON_PRODUCT) }
    else { Some(COMPARISON) }
}

pub fn import_header(meta: bool) -> (header: &'static str)
    ensures meta ==> header@ == "public meta import "@,
            !meta ==> header@ == "public import "@,
{
    if meta { "public meta import " } else { "public import " }
}

pub fn word_order_import(owner: &str) -> (private: bool)
    ensures private == (owner@ == "OmegaInit.Data.UInt.Package"@ || owner@ == "OmegaInit.Data.SInt.Package"@),
{
    owner == "OmegaInit.Data.UInt.Package" || owner == "OmegaInit.Data.SInt.Package"
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use lake::{AUDIT, COMMON, MATHLIB};
#[cfg(not(verus_keep_ghost))]
pub(crate) const EXPORTS_PROBE: &str = "OmegaChecks.Portable.Exports";
#[cfg(not(verus_keep_ghost))]
use scope::{CERT, closure};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::symlink;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum Backend {
    Both,
    Mathlib,
    Strict,
}

#[cfg(not(verus_keep_ghost))]
type Snapshot = Map<PathBuf, Fingerprint>;
#[cfg(not(verus_keep_ghost))]
type Inventory = Map<PathBuf, Snapshot>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary e908f9e936c4b3d4a0741f89dfb0bea26a4a255afbc10c5537535a4dcc5c4e74 Fingerprint files in the compiler output directory.
pub fn snapshot(dir: &Path) -> Result<Snapshot> {
    files(dir)?
        .into_iter()
        .map(|p| Ok((p.clone(), source_fingerprint(&p)?)))
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bb8568042f76a820d01fc5960bfc8b2f5f6f72de70b20780ce71872c2b4b7a0b Hash the named projected inputs using the captured file bytes.
pub(crate) fn hosted_basis(strict_key: &str, view: &Path, projection: &Snapshot) -> Result<String> {
    let mut hash = Sha256::new();
    hash.update(b"omega-portable-hosted-v1\0");
    hash.update(strict_key.as_bytes());
    hash.update([0]);
    for (file, stamp) in projection {
        hash.update(file.strip_prefix(view)?.as_os_str().as_encoded_bytes());
        hash.update([0]);
        hash.update(stamp.digest);
    }
    Ok(format!("{:x}", hash.finalize()))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 12ba98795297c1465a6a7ddbff8dbce93e225f13f0e36e967430f307ef57ad45 Discard the optional Hosted cache when it exceeds its ZIP allocation.
pub(crate) fn limit_hosted_cache(cache: &Path) -> Result<()> {
    let mut size = 0u64;
    for (index, file) in files(cache)?.into_iter().enumerate() {
        size = size.saturating_add(file.metadata()?.len());
        if !hosted_cache_fits(index, size) {
            fs::remove_dir_all(cache)?;
            eprintln!("Portable Hosted cache exceeded its ZIP allocation and was discarded");
            break;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96945d9ba6e5022f9a08433e69fa4c8c78f393aca1a83bb0f8d808b1962d9a4f Configure a private local store for the Hosted Lake query.
fn hosted_query_environment(environment: &Environment, cache: &Path) -> Environment {
    let mut env = environment.clone();
    env.retain(|name, _| !name.starts_with("LAKE_CACHE_") && !name.starts_with("RESERVOIR_API_"));
    env.insert("LAKE_CACHE_DIR".into(), text(cache));
    env.insert("LAKE_CONFIG".into(), "/dev/null".into());
    env.insert("LAKE_ARTIFACT_CACHE".into(), "false".into());
    env.insert("LAKE_RESTORE_ARTIFACTS".into(), "false".into());
    // Lake's per-artifact fetch can invoke CURL even with --no-cache.
    env.insert("CURL".into(), "/usr/bin/false".into());
    env
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 06acb8ccc5b2f45fa2ff5e2f3ccc61070fabb08ad1a42e76742158aafa40db7f Re-read staged inputs after the backend command and detect replacements.
fn verify(snapshots: &Inventory) -> Result<()> {
    for (dir, expected) in snapshots {
        ensure!(
            &snapshot(dir)? == expected,
            "staged artifacts changed during the backend check: {}",
            dir.display()
        )
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2810623f6d06860fb421db829d7d40cb2f695a886415f39c997b2ad404584011 Decode the pinned Mathlib package directories from Lake JSON.
pub fn reference_packages() -> Result<BTreeSet<PathBuf>> {
    let manifest: Value = json(path("checks/mathlib/lake-manifest.json"))?;
    let packages = path(MATHLIB).join(manifest["packagesDir"].as_str().context("packagesDir")?);
    manifest["packages"]
        .as_array()
        .context("packages")?
        .iter()
        .map(|p| {
            Ok(packages
                .join(p["name"].as_str().context("package name")?)
                .join(".lake/build/lib/lean"))
        })
        .collect()
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Exports {
    imports: Vec<(String, Vec<(String, bool)>)>,
    names: Vec<[String; 4]>,
    seals: Vec<(String, String)>,
}
#[cfg(not(verus_keep_ghost))]
type Facades = Map<String, (String, String)>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary b9676fe9126f29384c585b8116ac18c373234e48739e01b4d607efa9c933fb03 Run the compiled export enumerator and serialize normal and sealed Lean interfaces.
pub(crate) fn facades(
    lean: &str,
    strict: &Path,
    basis: &[String],
    search: &str,
    comparison: Option<&tempfile::TempDir>,
) -> Result<Facades> {
    let env = clean();
    comparison_native::probe(&[EXPORTS_PROBE], comparison, Some(&env))?;
    let mut cmd = mathlib(&argv![
        "env",
        lean,
        "--run",
        path("src/OmegaChecks/Portable/Exports.lean"),
        strict,
        search
    ]);
    cmd.extend_from_slice(basis);
    let surface: Exports = serde_json::from_str(&output(&cmd, Some(&env), None)?)?;
    let imports: Map<_, _> = surface.imports.into_iter().collect();
    let mut aliases: Map<String, Map<(String, String), Names>> = Map::new();
    let mut seals: Map<String, Names> = Map::new();
    for [owner, namespace, original, leaf] in surface.names {
        aliases
            .entry(owner)
            .or_default()
            .entry((namespace, original))
            .or_default()
            .push(leaf)
    }
    for (owner, name) in surface.seals {
        seals
            .entry(owner)
            .or_default()
            .push(format!("_root_.{name}"))
    }
    let mut result = Facades::new();
    for name in basis {
        let mut deps: BTreeSet<_> = imports
            .get(name)
            .with_context(|| format!("missing exports for {name}"))?
            .iter()
            .cloned()
            .collect();
        let upstream = name.strip_prefix("Omega").context("not a foundation")?;
        if name != "OmegaMathlib" {
            deps.insert((upstream.to_owned(), false));
        }
        let finite = match name.as_str() {
            "OmegaInit.Data.Slice.Operations" => Some((
                "OmegaBuild.Finite.Slice",
                "Omega.Std.Slice",
                "_finiteToArray _finiteToList _finiteToListRev",
            )),
            "OmegaInit.Data.String.Iter.Basic" => Some((
                "OmegaBuild.Finite.String",
                "Omega.Std.Iter",
                "_finiteToStringArray _finiteToStringList",
            )),
            "OmegaInit.Data.String.Iter.Intercalate" => Some((
                "OmegaBuild.Finite.String",
                "Omega.Std.Iter",
                "_finiteIntercalateString _finiteJoinString",
            )),
            _ => None,
        };
        if let Some((source, ..)) = finite {
            deps.insert((source.to_owned(), false));
        }
        let mut body = String::from("module\n");
        for (d, meta) in deps {
            body.push_str(&format!("{}{d}\n", import_header(meta)));
        }
        if word_order_import(name) {
            body.push_str(&format!("import all {upstream}\n"));
        } else if name == "OmegaInit.Data.Format.Syntax" {
            body.push_str("import OmegaInit.Data.ToString.Name\nimport OmegaInit.Data.Format.Instances\nimport OmegaInit.Data.Format.Macro\n");
        }
        body.push_str(
            "\n/-! Namespace aliases to the pinned public interface. -/\npublic section\n",
        );
        let mut scoped = match name.as_str() {
            "OmegaInit.Grind.Interactive" => Some((
                "Omega.Lean.Parser.Tactic.Grind",
                "attribute [scoped grind_parser] _root_.Lean.Parser.Tactic.Grind.withAnnotateState\n",
            )),
            "OmegaInit.Internal.Order.Tactic" => Some((
                "Omega.Lean.Order",
                "attribute [scoped tactic_parser] _root_.Lean.Order.monotonicity\n",
            )),
            _ => None,
        };
        for ((ns, original), mut leaves) in aliases.remove(name).unwrap_or_default() {
            leaves.sort();
            body.push_str(&format!(
                "namespace {ns}\nexport {original} ({})\n",
                leaves.join(" ")
            ));
            if scoped.is_some_and(|(owner, _)| owner == ns) {
                body.push_str(scoped.take().unwrap().1);
            }
            body.push_str(&format!("end {ns}\n"));
        }
        ensure!(scoped.is_none(), "missing parser namespace for {name}");
        if matches!(
            name.as_str(),
            "OmegaInit.Data.Array.Perm" | "OmegaInit.Data.Vector.Perm"
        ) {
            let ns = name.split('.').nth(2).unwrap();
            body.push_str(&format!("\nnamespace Omega.{ns}\n\
                attribute [scoped term_parser] _root_.{ns}.«term_~_»\n\
                attribute [scoped macro {ns}.«term_~_»] _root_.{ns}.«_aux_Init_Data_{ns}_Perm___macroRules_{ns}_term_~__1»\n\
                attribute [scoped app_unexpander _root_.{ns}.Perm] _root_.{ns}._aux_Init_Data_{ns}_Perm___unexpand_{ns}_Perm_1\n\
                end Omega.{ns}\n"));
        }
        if let Some((source, ns, names)) = finite {
            body.push_str(&format!(
                "\nnamespace {ns}\nexport {source} ({names})\nend {ns}\n"
            ));
        }
        if name == "OmegaInit.Data.BitVec.Basic" {
            body.push_str("namespace Omega.BitVec\nattribute [scoped term_parser] _root_.BitVec.«term__#'__»\nend Omega.BitVec\n");
        }
        let mut common = body.clone();
        if let Some(mut hidden) = seals.remove(name) {
            hidden.sort();
            common.push_str(&format!(
                "\nset_option allowUnsafeReducibility true in\nattribute [irreducible] {}\n",
                hidden.join(" ")
            ));
        }
        result.insert(name.clone(), (body, common));
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c38b19fff5fa40c1591dc102a9e88461137e36f7fc40c934ef9b7b2c3e4b4ff5 Compile strict modules and replace generated interfaces without following links.
pub fn regenerate() -> Result<()> {
    let lean = output(&argv!["lake", "env", "printenv", "LEAN"], None, None)?;
    let (sources, g) = import_graph(lean.trim(), scope::STRICT)?;
    let basis: Names = g.keys().filter(|n| basis(n)).cloned().collect();
    ensure!(
        g.contains_key("OmegaInit") && g.contains_key("OmegaMathlib"),
        "strict foundation roots are missing"
    );
    let (mut cmd, strict) = lake::layout(true, false, None)?;
    cmd.extend(lake::build_args(&basis));
    run(&cmd, None)?;
    let search = output(&mathlib(&argv!["env", "printenv", "LEAN_PATH"]), None, None)?;
    let mut changes = vec![];
    for (name, (body, _)) in facades(lean.trim(), &strict, &basis, search.trim(), None)? {
        let base = if root(&name) == "OmegaInit" {
            "src"
        } else {
            "checks/mathlib/src"
        };
        let target = path(base).join(sources[&name].strip_prefix(path("strict"))?);
        for p in target.ancestors() {
            ensure!(
                !p.is_symlink(),
                "refusing to write facade through symlink: {}",
                target.display()
            );
        }
        if !target.exists() || bytes(&target)? != body.as_bytes() {
            changes.push((target, body));
        }
    }
    for (file, body) in &changes {
        write_atomic(file, body.as_bytes())?;
        println!("Updated {}", file.display());
    }
    println!(
        "Updated {} of {} official facade modules",
        changes.len(),
        basis.len()
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub struct Stage<'a> {
    pub lean: &'a str,
    pub packages: &'a BTreeSet<PathBuf>,
    pub environment: &'a Environment,
    pub snapshots: Inventory,
    pub(crate) hosted_bundle: Option<Value>,
}
#[cfg(not(verus_keep_ghost))]
impl Stage<'_> {
    // verus-boundary 303bff70a2e74c7c7fbcae69ba13061376ed025b75ba4c6bb2efbcf1988b0c73 Query Lake facets, stage trace parts and check their hashes using Lean.
    pub fn stage(
        &mut self,
        lake: &[String],
        libraries: &Sources,
        sources: &Sources,
        target: &Path,
        cache: Option<&Path>,
    ) -> Result<String> {
        let env = Some(self.environment);
        let search = output(
            &[lake, &argv!["env", "printenv", "LEAN_PATH"]].concat(),
            env,
            None,
        )?;
        let paths = std::env::split_paths(search.trim())
            .map(path)
            .map(|p| p.canonicalize().unwrap_or(p))
            .collect::<Vec<_>>();
        let system =
            path(output(&argv![self.lean, "--print-libdir"], env, None)?.trim()).canonicalize()?;
        let mut expected = self.packages.clone();
        expected.extend(libraries.values().cloned());
        expected.insert(system);
        ensure!(
            paths.len() == expected.len() && paths.iter().all(|p| expected.remove(p)),
            "unexpected Lake import path: {paths:?}"
        );
        let mut query = lake.to_vec();
        let query_env = cache.map(|cache| {
            query.extend(argv!["--no-cache", "--rehash"]);
            hosted_query_environment(self.environment, cache)
        });
        query.push("query".into());
        for n in sources.keys() {
            query.extend([format!("+{n}:lean"), format!("+{n}:olean")]);
        }
        let response = if sources.is_empty() {
            String::new()
        } else {
            output(&query, query_env.as_ref().or(env), None)?
        };
        let mut queried = response.lines().map(path);
        let mut hashes = vec![];
        let mut staged_files = vec![];
        fs::create_dir_all(target)?;
        for (n, src) in sources {
            let lib = libraries.get(root(n)).unwrap_or(&libraries[""]);
            let artifact = at(lib, n, "olean");
            let linked = src.canonicalize()? != *src || artifact.canonicalize()? != artifact;
            let owned =
                queried.next().as_ref() == Some(src) && queried.next().as_ref() == Some(&artifact);
            let shadowed = paths.iter().any(|p| p != lib && at(p, n, "olean").exists());
            let trace: Value = json(at(lib, n, "trace"))?;
            let outputs = &trace["outputs"];
            let mut parts = outputs["o"]
                .as_array()
                .context("missing trace artifacts")?
                .clone();
            for key in ["rs", "r"] {
                if let Some(v) = outputs.get(key) {
                    parts.push(v.clone());
                }
            }
            let traced = parts
                .iter()
                .any(|p| p.as_str().is_some_and(|name| name.ends_with(".olean")));
            ensure!(
                stage_allowed(owned, shadowed, linked, traced),
                "invalid Lake source or artifact for {n}: owned={owned}, linked={linked}, shadowed={shadowed}, traced={traced}"
            );
            for part in parts {
                let (digest, suffix) = part
                    .as_str()
                    .context("invalid trace part")?
                    .split_once('.')
                    .context("invalid trace suffix")?;
                ensure!(
                    matches!(
                        suffix,
                        "olean" | "olean.server" | "olean.private" | "ir" | "ir.sig"
                    ),
                    "unexpected import artifact {part} for {n}"
                );
                let file = at(lib, n, suffix);
                ensure!(
                    file.canonicalize()? == file,
                    "unexpected linked compiler artifact: {}",
                    file.display()
                );
                let dest = at(target, n, suffix);
                fs::create_dir_all(dest.parent().unwrap())?;
                fs::copy(&file, &dest)?;
                staged_files.push(text(dest));
                hashes.push(digest.to_string());
            }
        }
        ensure!(queried.next().is_none(), "unexpected Lake query result");
        let saved = snapshot(target)?;
        if !staged_files.is_empty() {
            let actual = output(
                &argv![
                    self.lean,
                    "--run",
                    path("src/OmegaChecks/Portable/ArtifactHashes.lean")
                ],
                env,
                Some(&staged_files.join("\n")),
            )?;
            ensure!(
                actual.lines().eq(hashes.iter().map(String::as_str)),
                "artifact differs from its Lake trace"
            );
        }
        ensure!(
            snapshot(target)? == saved,
            "staged compiler artifacts changed during trace verification"
        );
        self.snapshots.insert(target.to_owned(), saved);
        Ok(text(std::env::join_paths(
            std::iter::once(target).chain(
                paths
                    .iter()
                    .filter(|p| !libraries.values().any(|l| l == *p))
                    .map(PathBuf::as_path),
            ),
        )?))
    }

    // verus-boundary 3c8dcdb8a758a849b079d9bcb8ece4f88b4f5e9bd189a91e58f222621d1980f6 Build or recover the selected Lake profile and preserve hosted projection checks.
    fn compile(
        &mut self,
        strict: bool,
        common: bool,
        sources: &Sources,
        target: &Path,
        hosted: Option<(&Path, &str)>,
    ) -> Result<String> {
        let local = target.parent().unwrap().join("hosted-lake");
        let mut inputs = Snapshot::new();
        let mut basis = None;
        let cache = if hosted.is_some()
            && self
                .environment
                .get("GITHUB_ACTIONS")
                .is_some_and(|v| v == "true")
            && self
                .environment
                .get("RUNNER_OS")
                .is_some_and(|v| v == "Linux")
            && self
                .environment
                .get("RUNNER_ARCH")
                .is_some_and(|v| v == "X64")
        {
            let dir = path(".lake/build/omega-portable-hosted-cache");
            fs::create_dir_all(&dir)?;
            ensure!(!dir.is_symlink(), "linked Portable Hosted cache");
            limit_hosted_cache(&dir)?;
            Some(dir)
        } else {
            None
        };
        if let Some((view, key)) = hosted {
            let projection = &self.snapshots[view];
            basis = Some(hosted_basis(key, view, projection)?);
            fs::create_dir(&local)?;
            for (src, stamp) in projection {
                for base in [local.as_path(), target] {
                    let dest = base.join(src.strip_prefix(view)?);
                    fs::create_dir_all(dest.parent().unwrap())?;
                    fs::copy(src, &dest)?;
                    let copy = source_fingerprint(&dest)?;
                    ensure!(
                        copy.digest == stamp.digest,
                        "copy differs from staged projection: {}",
                        dest.display()
                    );
                    inputs.insert(dest, copy);
                }
            }
        }
        let (cmd, library) = lake::layout(
            strict,
            common,
            basis
                .as_deref()
                .map(|key| (local.as_path(), key, cache.is_some())),
        )?;
        if let Some(name) = product_profile(strict, common, hosted.is_some(), sources.is_empty()) {
            let product = PortableProduct {
                name,
                config: Path::new(cmd.last().context("missing generated Lake descriptor")?),
                sources,
                facets: sources.keys().map(|name| format!("+{name}:olean")).collect(),
                projection: None,
            };
            return self.compile_cached(&cmd, &library, &product, target);
        }
        let staged = if let (Some((projection, _)), Some(cache)) = (hosted, cache.as_deref()) {
            self.compile_hosted(
                &cmd, &library, sources, target, cache, projection,
            )?
        } else {
            self.stage(&cmd, &Sources::from([("".into(), library)]), sources, target, None)?
        };
        for (file, fp) in inputs {
            ensure!(
                source_fingerprint(&file)? == fp,
                "hosted projection changed during Lake compilation: {}",
                file.display()
            );
        }
        if let Some(cache) = cache {
            limit_hosted_cache(&cache)?;
        }
        Ok(staged)
    }

    // verus-boundary ef713310ec2321de4cf8a474f6b86f74285dcdbdc82c7656d3b2dce1e22cb7a7 Preserve the current local Hosted hit, optionally recover an authenticated sibling, and check the actual staged trace.
    fn compile_hosted(
        &mut self, cmd: &Names, library: &Path, sources: &Sources, target: &Path,
        cache: &Path, projection: &Path,
    ) -> Result<String> {
        let libraries = Sources::from([("".into(), library.to_owned())]);
        let publisher = self.environment.get("OMEGA_COMPILER_PRODUCT_PUBLISHER")
            .map(Path::new).filter(|p| p.is_absolute());
        let spool = self.environment.get("OMEGA_COMPILER_PRODUCT_SPOOL")
            .map(Path::new).filter(|p| p.is_absolute());
        let product = PortableProduct {
            name: HOSTED_PRODUCT,
            config: Path::new(cmd.last().context("missing Hosted Lake descriptor")?),
            sources,
            facets: sources.keys().map(|name| format!("+{name}:olean")).collect(),
            projection: Some(projection),
        };
        let mut restored = None;
        if let (Some(publisher), Some(bundle)) = (publisher, self.hosted_bundle.take()) {
            let mut verify = cmd.clone();
            verify.push("--no-build".into());
            match self.stage(&verify, &libraries, sources, target, Some(cache)) {
                Ok(output) => return Ok(output),
                Err(error) if try_hosted_sibling(error.downcast_ref::<Failure>().map(|f| f.0), true) => (),
                Err(error) => return Err(error),
            }
            let work = target.parent().context("missing Hosted work directory")?;
            let result = product.key(publisher)
                .and_then(|key| replay_portable_product(publisher, &key, work, &product, &bundle));
            match result {
                Ok(Some(replay)) => {
                    let projection = snapshot(target)?;
                    match self.accept_hosted_stage(&replay, sources, target) {
                        Ok(output) => {
                            eprintln!("Portable Hosted compiler cache accepted");
                            restored = Some(output);
                        }
                        Err(error) => {
                            ensure!(snapshot(target)? == projection, "cannot quarantine rejected Hosted outputs: {error:#}");
                            eprintln!("Portable Hosted compiler cache rejected: {error:#}");
                        }
                    }
                }
                Ok(None) => (),
                Err(error) => eprintln!("Portable Hosted compiler cache unavailable: {error:#}"),
            }
        }
        let result = match restored {
            Some(output) => output,
            None => self.stage(cmd, &libraries, sources, target, Some(cache))?,
        };
        if let (Some(publisher), Some(spool)) = (publisher, spool) {
            let bundle = spool.join(COMPARISON).join("hosted");
            if spool.join(COMPARISON).join("receipt.json").is_file() && !sources.is_empty() {
                let staged = product.key(publisher)
                    .and_then(|key| stage_portable_product(publisher, &bundle, &key, &product));
                if let Err(error) = staged {
                    eprintln!("Portable Hosted compiler staging failed: {error:#}");
                }
            }
        }
        Ok(result)
    }

    // verus-boundary acc1b71cb09c1f11132936a5f5f1f6105a627ed42f3425a2a4c47aec1e1ecfdb Verify the siblings' source and trace from their private projected library before adding outputs to the live presentation.
    fn accept_hosted_stage(
        &mut self, replay: &PortableReplay, sources: &Sources, target: &Path,
    ) -> Result<String> {
        let work = target.parent().context("missing Hosted work directory")?;
        let scratch = tempfile::tempdir_in(work)?;
        let candidate = scratch.path();
        let config = lake::config(&replay.config)?;
        let library = PathBuf::from(config["leanLibDir"].as_str().context("missing replay library")?);
        let command = mathlib(&argv!["-f", &replay.config, "--no-build"]);
        let libraries = Sources::from([("".into(), library)]);
        let result = self.stage(&command, &libraries, sources, candidate, Some(&replay.cache));
        self.snapshots.remove(candidate);
        let search = result?;
        let mut paths = std::env::split_paths(&search);
        ensure!(paths.next().as_deref() == Some(candidate), "invalid Hosted replay search path");
        let search = std::env::join_paths(std::iter::once(target.to_owned()).chain(paths))?;
        let entries = files(candidate)?.into_iter().map(|file| {
            let output = target.join(file.strip_prefix(candidate)?);
            ensure!(!output.try_exists()?, "Hosted replay shadows a projected file: {}", output.display());
            fs::create_dir_all(output.parent().context("missing Hosted output parent")?)?;
            Ok((file, output))
        }).collect::<Result<Vec<_>>>()?;
        let mut added = Vec::new();
        let adoption = (|| {
            for (file, output) in &entries {
                fs::hard_link(file, output)?;
                added.push(output);
            }
            drop(scratch);
            self.snapshots.insert(target.to_owned(), snapshot(target)?);
            Ok(())
        })();
        if let Err(error) = adoption {
            for output in added {
                fs::remove_file(output).with_context(|| format!("cannot discard a rejected Hosted file: {error:#}"))?;
            }
            return Err(error);
        }
        Ok(text(search))
    }

    // verus-boundary 2628fcb961932da321ed69d299e38f29dd51b7c45f92453a580c42e334f2f0a7 Recover exact facets privately and preserve cold builds and replacement staging on cache rejection.
    fn compile_cached(
        &mut self, cmd: &Names, library: &Path, product: &PortableProduct<'_>, target: &Path,
    ) -> Result<String> {
        let configured_path = |name| self.environment.get(name)
            .filter(|value| !value.is_empty()).map(Path::new);
        let publisher = configured_path("OMEGA_COMPILER_PRODUCT_PUBLISHER");
        let reader = configured_path("OMEGA_COMPILER_PRODUCT_READER");
        let spool = configured_path("OMEGA_COMPILER_PRODUCT_SPOOL");
        let libraries = Sources::from([("".into(), library.to_owned())]);
        if spool.is_none()
            && publisher.is_some()
            && reader.is_some()
            && product.sources.keys().next().is_some_and(|name| at(library, name, "olean").is_file())
        {
            let mut current = cmd.clone();
            current.push("--no-build".into());
            match self.stage(&current, &libraries, product.sources, target, None) {
                Ok(result) => return Ok(result),
                Err(error) if error.downcast_ref::<Failure>().is_some_and(|failure| failure.0 == 3) => (),
                Err(error) => return Err(error),
            }
        }
        let name = product.name;
        let mut request = None;
        if let Some(publisher) = publisher.filter(|_| reader.is_some() || spool.is_some()) {
            match product.key(publisher) {
                Ok(key) => {
                    if let Some(reader) = reader {
                        match self.restore_product(publisher, reader, &key, product, target) {
                            Ok(Some(result)) => {
                                eprintln!("{name} compiler cache accepted {key}");
                                return Ok(result);
                            }
                            Ok(None) => (),
                            Err(error) => {
                                ensure!(!target.try_exists()?, "cannot quarantine rejected {name} artifacts: {error:#}");
                                eprintln!("{name} compiler cache unavailable: {error:#}");
                            }
                        }
                    }
                    request = Some(key);
                }
                Err(error) => eprintln!("{name} compiler cache unavailable: {error:#}"),
            }
        }
        let result = self.stage(cmd, &libraries, product.sources, target, None)?;
        if let (Some(publisher), Some(spool), Some(key)) = (publisher, spool, request) {
            if let Err(error) = stage_portable_product(publisher, &spool.join(name), &key, product) {
                eprintln!("{name} compiler cache staging failed: {error:#}");
            }
        }
        Ok(result)
    }

    // verus-boundary b85011921615a53c986dc32f9c0d8969144d2796b42ed33db2107c8c0cdbb3a1 Run the independent trace checks on a private replay and quarantine partial output if they fail.
    fn restore_product(
        &mut self, publisher: &Path, reader: &Path, key: &str,
        product: &PortableProduct<'_>, target: &Path,
    ) -> Result<Option<String>> {
        if target.try_exists()? {
            return Ok(None);
        }
        let work = target.parent().context("missing Portable work directory")?;
        let Some(replay) = portable_cache_inputs(publisher, reader, key, work, product)? else {
            return Ok(None);
        };
        let mut command = mathlib(&argv!["-f", replay.config]);
        command.push("--no-build".into());
        match self.stage(
            &command, &Sources::from([("".into(), replay.build.join("lib/lean"))]),
            product.sources, target, None,
        ) {
            Ok(result) => {
                if product.name == COMPARISON {
                    self.hosted_bundle = replay.hosted;
                }
                Ok(Some(result))
            }
            Err(error) => {
                self.snapshots.remove(target);
                if target.try_exists()? {
                    let quarantine = tempfile::tempdir_in(work)?;
                    fs::rename(target, quarantine.path().join(product.name))?;
                }
                Err(error)
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
struct PortableProduct<'a> {
    name: &'static str,
    config: &'a Path,
    sources: &'a Sources,
    facets: Names,
    projection: Option<&'a Path>,
}

#[cfg(not(verus_keep_ghost))]
impl PortableProduct<'_> {
    // verus-boundary 24719875e5e45d95d0a23ab33e5e2fd9e2b60f533bc3b105e2c690c2357ebb9d Hash the exact generated Common source bytes, descriptor, pinned comparison packages and Lean identity.
    fn key(&self, publisher: &Path) -> Result<String> {
        if self.name == COMPARISON {
            return Ok(lake::comparison_request(publisher, &self.facets)?["key"]
                .as_str().context("missing comparison cache key")?.into());
        }
        let args = argv!["lean", "--version"];
        let version = checked(&args, invoke(&path(MATHLIB), &args, Some(&clean()), None, true)?)?;
        self.overlay_key(checkout(), version.trim(), publisher)
    }

    // verus-boundary bea16074ffde20088afb06949092045174d9be122dc84c8a5aa77bdf064899aa Observe the native seed, runner image and configured roots of the implicit Strict compiler plugin.
    fn strict_inputs(&self, publisher: &Path, descriptor: &mut toml::Value) -> Result<Value> {
        let libraries = descriptor["lean_lib"].as_array().context("missing Strict libraries")?;
        let compiler = libraries.iter().find(|library| {
            library["name"].as_str() == Some("OmegaChecks.InitCompiler")
        }).context("missing Strict compiler plugin")?;
        let mut roots: Names = compiler["roots"].clone().try_into()?;
        roots.push("OmegaChecks.InitPort.Alternatives".into());
        let mut args = args![publisher, "compiler-source-keys"];
        args.extend(roots.iter().cloned());
        let observed: Value = serde_json::from_str(&output(&args, Some(&clean()), None)?)?;
        let keys = roots.iter().map(|name| {
            observed["targets"][name]["key"].as_str().context("missing Strict compiler module key")
        }).collect::<Result<Vec<_>>>()?;
        let link: Names = descriptor["moreLinkArgs"].clone().try_into()?;
        let [seed] = link.as_slice() else { bail!("unexpected Strict native link inputs"); };
        let digest = sha(bytes(seed)?);
        descriptor["moreLinkArgs"] = toml::Value::try_from([digest])?;
        Ok(json!({
            "compiler": keys,
            "platform": [std::env::consts::OS, std::env::consts::ARCH],
            "runner_image": [std::env::var("ImageOS").ok(),std::env::var("ImageVersion").ok()],
        }))
    }

    // verus-boundary 58a96a8637e312b9c5598891071484fad10d33d207db80ff5bc4c75bf9dbee7d Read the exact configured overlay source bytes and pinned inputs at the supplied checkout.
    fn overlay_key(&self, root: &Path, lean_version: &str, publisher: &Path) -> Result<String> {
        let root = root.canonicalize()?;
        let mut config = if self.projection.is_some() {
            let mut config = lake::config(self.config)?;
            config["buildDir"] = text(root.join(".lake/portable-hosted-witness")).into();
            config["leanLibDir"] = "verified-hosted-projection".into();
            let links: Names = config["moreLinkArgs"].clone().try_into()?;
            let links = links.iter().map(|file| Ok(sha(bytes(file)?))).collect::<Result<Names>>()?;
            config["moreLinkArgs"] = toml::Value::try_from(links)?;
            lake::normalize_overlay(config, &root)?
        } else {
            lake::reference_input(self.config, &root)?
        };
        let native = if self.name == STRICT_PRODUCT {
            self.strict_inputs(publisher, &mut config)?
        } else {
            Value::Null
        };
        let inputs = self.sources.iter().map(|(name, file)| {
            let file = file.canonicalize()?;
            Ok((name, text(file.strip_prefix(&root)?), sha(bytes(&file)?)))
        }).collect::<Result<Vec<_>>>()?;
        let toolchain = bytes(root.join(MATHLIB).join("lean-toolchain"))?;
        let lock = bytes(root.join(MATHLIB).join("lake-manifest.json"))?;
        let input = serde_json::json!({
            "workspace": self.name,
            "configuration": config,
            "manifest_sha256": sha(lock),
            "toolchain_sha256": sha(toolchain),
            "lean_version": lean_version,
            "inputs": inputs,
            "native": native,
        });
        Ok(sha(serde_json::to_vec(&input)?))
    }
}

#[cfg(test)]
#[test]
fn portable_common_cache_key_uses_the_generated_facades_and_locked_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut keys = Vec::new();
    for (checkout, facade, manifest, version) in [
        ("a", "opaque example : True", "locked", "Lean 4.35 Linux x64"),
        ("b", "opaque example : True", "locked", "Lean 4.35 Linux x64"),
        ("changed-facade", "opaque example : False", "locked", "Lean 4.35 Linux x64"),
        ("changed-lock", "opaque example : True", "new lock", "Lean 4.35 Linux x64"),
        ("changed-toolchain", "opaque example : True", "locked", "Lean 4.35 Linux arm64"),
    ] {
        let root = tmp.path().canonicalize()?.join(checkout);
        let mathlib = root.join(MATHLIB);
        let facade_dir = root.join(COMMON);
        fs::create_dir_all(&mathlib)?;
        fs::create_dir_all(&facade_dir)?;
        fs::write(mathlib.join("lean-toolchain"), "leanprover/lean4:v4.35.0")?;
        fs::write(mathlib.join("lake-manifest.json"), manifest)?;
        let source = facade_dir.join("OmegaInit.lean");
        fs::write(&source, facade)?;
        let file = root.join("generated.toml");
        let config = toml::toml! {
            buildDir = (text(root.join(".lake/build/omega-common")))
            [[lean_lib]]
            srcDir = (text(&facade_dir))
            [[lean_exe]]
            srcDir = (text(root.join("src")))
        };
        fs::write(&file, toml::to_string(&config)?)?;
        let sources = Sources::from([("OmegaInit".into(), source)]);
        let product = PortableProduct {
            name: COMMON_PRODUCT,
            config: &file,
            sources: &sources,
            facets: vec!["+OmegaInit:olean".into()],
            projection: None,
        };
        keys.push(product.overlay_key(&root, version, Path::new("/unused"))?);
    }
    assert_eq!(keys[0], keys[1]);
    assert!(keys[2..].iter().all(|key| key != &keys[0]));
    Ok(())
}

#[cfg(test)]
#[test]
fn hosted_handoff_distinguishes_a_missing_local_facet_from_a_failed_check() {
    assert!(try_hosted_sibling(Some(3), true));
    assert!(!try_hosted_sibling(Some(3), false));
    assert!(!try_hosted_sibling(Some(0), true));
    assert!(!try_hosted_sibling(Some(2), true));
    assert!(!try_hosted_sibling(None, true));
}

#[cfg(test)]
#[test]
fn hosted_product_key_binds_projected_imports_and_link_input_across_relocations() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let mut keys = Vec::new();
    for (directory, basis, seed) in [
        ("writer", "basis-a", "seed-a"),
        ("reader", "basis-a", "seed-a"),
        ("changed-basis", "basis-b", "seed-a"),
        ("changed-native", "basis-a", "seed-b"),
    ] {
        let root = temp.path().join(directory);
        let profile = root.join(MATHLIB);
        let source_dir = root.join("src");
        let volatile = temp.path().join(format!("{directory}-volatile"));
        fs::create_dir_all(&profile)?;
        fs::create_dir_all(&source_dir)?;
        fs::create_dir(&volatile)?;
        let source = source_dir.join("Consumer.lean");
        let native = volatile.join("strict.o");
        let descriptor = volatile.join("lakefile.toml");
        let view = volatile.join("projected");
        fs::write(&source, "import OmegaInit.Prelude\n")?;
        fs::write(&native, seed)?;
        fs::write(profile.join("lean-toolchain"), "leanprover/lean4:v4.35.0")?;
        fs::write(profile.join("lake-manifest.json"), "locked")?;
        let config = toml::toml! {
            buildDir = (text(volatile.join("witness-build")))
            leanLibDir = (text(&view))
            moreLinkArgs = [(text(&native))]
            moreLeanArgs = [(format!("-Dweak.omegaHostedBasis={basis}"))]
            [[lean_lib]]
            srcDir = (text(&source_dir))
            [[lean_exe]]
            srcDir = (text(&source_dir))
        };
        fs::write(&descriptor, toml::to_string(&config)?)?;
        let sources = Sources::from([("Consumer".into(), source)]);
        let product = PortableProduct {
            name: HOSTED_PRODUCT,
            config: &descriptor,
            sources: &sources,
            facets: vec!["+Consumer:olean".into()],
            projection: Some(&view),
        };
        keys.push(product.overlay_key(&root, "Lean 4.35 Linux x64", Path::new("/unused"))?);
    }
    assert_eq!(keys[0], keys[1]);
    assert_ne!(keys[0], keys[2]);
    assert_ne!(keys[0], keys[3]);
    Ok(())
}

#[cfg(test)]
#[test]
fn hosted_sibling_failed_trace_leaves_the_original_projection_available() -> Result<()> {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    let scratch = tempfile::tempdir()?;
    let root = scratch.path().canonicalize()?;
    let library = root.join("verified-lean");
    let system = root.join("system-lean");
    let target = root.join("witnesses");
    for directory in [&library, &system, &target] {
        fs::create_dir(directory)?;
    }
    let source = root.join("Witness.lean");
    fs::write(&source, "module")?;
    fs::write(library.join("Witness.olean"), "verified member")?;
    fs::write(library.join("Witness.trace"), r#"{"outputs":{"o":["a1.olean"]}}"#)?;
    fs::write(target.join("Foundation.olean"), "existing projected member")?;
    let projection = snapshot(&target)?;
    let descriptor = root.join("replay.toml");
    fs::write(&descriptor, toml::to_string(&toml::toml! {leanLibDir = (text(&library))})?)?;
    let replay = PortableReplay {
        config: descriptor,
        build: root.join("build"),
        cache: root.join("lake-cache"),
        hosted: None,
    };
    let sources = Sources::from([("Witness".into(), source.clone())]);
    let environment = Environment::new();
    let packages = BTreeSet::new();
    for trace_matches in [false, true] {
        let mut stage = Stage {
            lean: "lean",
            packages: &packages,
            environment: &environment,
            snapshots: Map::new(),
            hosted_bundle: None,
        };
        let search = format!("{}:{}", library.display(), system.display());
        let system = text(&system);
        let query = format!("{}\n{}\n", source.display(), library.join("Witness.olean").display());
        MOCK.with(|mock| {
            *mock.borrow_mut() = Some(Box::new(move |command, input| {
                let args = command.get_args().map(|arg| arg.to_str().unwrap()).collect::<Vec<_>>();
                let stdout = if args.contains(&"printenv") {
                    search.clone()
                } else if args == ["--print-libdir"] {
                    system.clone()
                } else if args.contains(&"query") {
                    assert!(args.contains(&"--no-build") && args.contains(&"--rehash"));
                    query.clone()
                } else {
                    assert!(Path::new(input.unwrap()).is_file());
                    if trace_matches { "a1\n".into() } else { "wrong\n".into() }
                };
                Ok(Output { status: ExitStatus::from_raw(0), stdout: stdout.into_bytes(), stderr: vec![] })
            }));
        });
        let response = stage.accept_hosted_stage(&replay, &sources, &target);
        MOCK.with(|mock| mock.borrow_mut().take());
        if trace_matches {
            assert!(response?.starts_with(target.to_str().unwrap()));
            assert_eq!(bytes(target.join("Witness.olean"))?, b"verified member");
            verify(&stage.snapshots)?;
        } else {
            assert!(format!("{:#}", response.unwrap_err()).contains("artifact differs from its Lake trace"));
            assert_eq!(snapshot(&target)?, projection);
            assert!(stage.snapshots.is_empty());
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn hosted_consumer_prefers_the_local_hit_and_builds_after_a_corrupt_sibling_trace() -> Result<()> {
    use std::cell::RefCell;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};
    use std::rc::Rc;

    for local in [true, false] {
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        let target = work.join("witnesses");
        let library = work.join("live-lean");
        let projection = work.join("projection");
        let system = work.join("system");
        let bundle = work.join("bundle");
        for directory in [&target, &library, &projection, &system, &bundle] {
            fs::create_dir(directory)?;
        }
        fs::write(target.join("Foundation.olean"), "verified foundation")?;
        fs::write(projection.join("Foundation.olean"), "verified foundation")?;
        let seed = work.join("seed.o");
        fs::write(&seed, "seed fixture")?;
        let source = path("src/OmegaChecks/Portable/BinderNameHint.lean");
        let sources = Sources::from([("Witness".into(), source.clone())]);
        let descriptor = work.join("live.toml");
        let data = toml::toml! {
            buildDir = (text(work.join("live-build")))
            leanLibDir = (text(&library))
            moreLinkArgs = [(text(&seed))]
            moreLeanArgs = ["-Dweak.omegaHostedBasis=fixture"]
            [[lean_lib]]
            srcDir = (text(path("src")))
            [[lean_exe]]
            srcDir = (text(path("src")))
        };
        fs::write(&descriptor, toml::to_string(&data)?)?;
        let publisher = Path::new("/fixture/shared-publisher");
        let product = PortableProduct {
            name: HOSTED_PRODUCT,
            config: &descriptor,
            sources: &sources,
            facets: args!["+Witness:olean"],
            projection: Some(&projection),
        };
        let key = product.overlay_key(checkout(), "fixture Lean", publisher)?;
        fs::write(bundle.join("receipt.json"), json!({"request":{"input_sha256":key,"files":[]}}).to_string())?;
        let env = Environment::from([("OMEGA_COMPILER_PRODUCT_PUBLISHER".into(), text(publisher))]);
        let packages = BTreeSet::new();
        let mut stage = Stage {
            lean: "lean",
            packages: &packages,
            environment: &env,
            snapshots: Map::new(),
            hosted_bundle: Some(json!({
                "bundle":bundle,"source":"fixed-source","receipt_sha256":"trusted-fixture"
            })),
        };
        let make_member = |lib: &Path, body: &str| -> Result<()> {
            fs::write(lib.join("Witness.olean"), body)?;
            fs::write(lib.join("Witness.trace"), r#"{"outputs":{"o":["a1.olean"]}}"#)?;
            Ok(())
        };
        if local {
            make_member(&library, "current local output")?;
        }
        let calls = Rc::new(RefCell::new(Vec::new()));
        let observed = calls.clone();
        let live_config = descriptor.clone();
        let live_target = target.clone();
        MOCK.with(|mock| {
            *mock.borrow_mut() = Some(Box::new(move |command, input| {
                let args = command.get_args().map(|arg| arg.to_str().unwrap()).collect::<Vec<_>>();
                let mut status = 0;
                let output = match command.get_program().to_str().unwrap() {
                    "lean" if args == ["--version"] => "fixture Lean".to_owned(),
                    "lean" if args == ["--print-libdir"] => text(&system),
                    "lean" => {
                        let part = Path::new(input.unwrap());
                        if part.starts_with(&live_target) {
                            "a1\n".to_owned()
                        } else {
                            observed.borrow_mut().push("rejected trace");
                            "wrong\n".to_owned()
                        }
                    }
                    "/fixture/shared-publisher" => {
                        assert_eq!(args[0], "restore-generated-product");
                        assert_eq!(args[3], "trusted-fixture");
                        let config = lake::config(Path::new(args[9]))?;
                        let restored = Path::new(config["leanLibDir"].as_str().unwrap());
                        assert_eq!(bytes(restored.join("Foundation.olean"))?, b"verified foundation");
                        make_member(restored, "corrupt sibling output")?;
                        observed.borrow_mut().push("sibling replay");
                        String::new()
                    }
                    "lake" => {
                        let config_path = Path::new(args[args.iter().position(|arg| *arg == "-f").unwrap() + 1]);
                        let config = lake::config(config_path)?;
                        let output_library = Path::new(config["leanLibDir"].as_str().unwrap());
                        if args.contains(&"printenv") {
                            text(std::env::join_paths([output_library, &system])?)
                        } else {
                            assert!(args.contains(&"query") && args.contains(&"--rehash"));
                            if config_path == live_config {
                                if args.contains(&"--no-build") {
                                    observed.borrow_mut().push("local probe");
                                    if !local {
                                        status = 3;
                                    }
                                } else {
                                    assert!(!live_target.join("Witness.olean").exists());
                                    assert_eq!(bytes(live_target.join("Foundation.olean"))?, b"verified foundation");
                                    observed.borrow_mut().push("cold query");
                                    make_member(output_library, "ordinary cold output")?;
                                }
                            } else {
                                assert!(args.contains(&"--no-build"));
                            }
                            format!("{}\n{}\n", source.display(), output_library.join("Witness.olean").display())
                        }
                    }
                    _ => panic!("unexpected Hosted subprocess: {command:?}"),
                };
                Ok(Output { status: ExitStatus::from_raw(status << 8), stdout: output.into_bytes(), stderr: vec![] })
            }));
        });
        let result = stage.compile_hosted(
            &mathlib(&argv!["-f", &descriptor]), &library, &sources, &target,
            &work.join("existing-cache"), &projection,
        );
        MOCK.with(|mock| mock.borrow_mut().take());
        assert!(result?.starts_with(target.to_str().unwrap()));
        let (calls_expected, output): (&[&str], &[u8]) = if local {
            (&["local probe"], b"current local output")
        } else {
            (&["local probe", "sibling replay", "rejected trace", "cold query"], b"ordinary cold output")
        };
        assert_eq!(*calls.borrow(), calls_expected);
        assert_eq!(bytes(target.join("Witness.olean"))?, output);
        assert_eq!(bytes(target.join("Foundation.olean"))?, b"verified foundation");
        verify(&stage.snapshots)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 70cabe994123a95949fd78f7f85f82acff6b87b89e194af00e4dd87022e9c8f0 Verify the producer receipt at the current cache key and replay the selected Portable artifacts privately.
fn portable_cache_inputs(
    publisher: &Path, reader: &Path, key: &str, work: &Path, product: &PortableProduct<'_>,
) -> Result<Option<PortableReplay>> {
    ensure!(reader.is_absolute(), "Portable cache requires an absolute reader");
    let args = argv![reader, "fetch-compiler-product", product.name, key, work];
    let response: Value = serde_json::from_str(&output(&args, Some(&clean()), None)?)?;
    replay_portable_product(publisher, key, work, product, &response)
}

#[cfg(not(verus_keep_ghost))]
struct PortableReplay {
    config: PathBuf,
    build: PathBuf,
    cache: PathBuf,
    hosted: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 28bc129d5108fe77d5880d90a35fc93223c51ece006a2fdc1beb6761aecb2af4 Replay the pinned compiler product without writing into the live Portable projection.
fn replay_portable_product(
    publisher: &Path, key: &str, work: &Path, product: &PortableProduct<'_>, response: &Value,
) -> Result<Option<PortableReplay>> {
    if response.is_null() {
        return Ok(None);
    }
    let replay = tempfile::tempdir_in(work)?;
    let dir = replay.path();
    let bundle = Path::new(response["bundle"].as_str().context("missing Portable bundle")?).canonicalize()?;
    ensure!(bundle.starts_with(work), "Portable bundle escapes private work directory");
    let receipt = json::<Value>(bundle.join("receipt.json"))?;
    if receipt["request"]["input_sha256"] != key {
        return Ok(None);
    }
    let request = dir.join("request.json");
    fs::write(&request, serde_json::to_vec(&serde_json::json!({
        "source": response["source"],
        "input_sha256": key,
        "files": receipt["request"]["files"],
    }))?)?;
    let build = dir.join("build");
    let mut overlay = lake::config(product.config)?;
    overlay["buildDir"] = text(&build).into();
    if let Some(projection) = product.projection {
        let library = dir.join("hosted-lake");
        fs::create_dir(&library)?;
        for original in files(projection)? {
            let output = library.join(original.strip_prefix(projection)?);
            fs::create_dir_all(output.parent().context("missing Hosted projection parent")?)?;
            fs::copy(original, output)?;
        }
        overlay["leanLibDir"] = text(library).into();
    }
    let config = dir.join("lakefile.toml");
    fs::write(&config, toml::to_string(&overlay)?)?;
    let digest = response["receipt_sha256"].as_str().context("missing Portable receipt hash")?;
    let lake_cache = dir.join("lake-cache");
    let consumer = std::env::current_exe()?;
    let mut args = args![
        publisher, "restore-generated-product", request, bundle, digest, dir.join("verified"),
        "--", consumer, "accept-comparison-cache", publisher, &config, &lake_cache
    ];
    for facet in &product.facets {
        args.push(format!("--facet={facet}"));
    }
    let mut environment = clean();
    if product.projection.is_some() {
        environment = hosted_query_environment(&environment, &lake_cache);
    }
    environment.remove("GH_TOKEN");
    environment.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    let _ = output(&args, Some(&environment), None)?;
    let _ = replay.keep();
    let sibling = response.get("hosted").filter(|sibling| sibling["source"] == response["source"]);
    Ok(Some(PortableReplay { config, build, cache: lake_cache, hosted: sibling.cloned() }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f62da213d494158b331666791b0956d4329a73f2eb34c2fd8f2f7a1a94b02bd4 Stage the verified Portable facets in the protected writer spool using the shared generated-product publisher.
fn stage_portable_product(publisher: &Path, bundle: &Path, key: &str, product: &PortableProduct<'_>) -> Result<()> {
    ensure!(bundle.is_absolute(), "Portable cache requires an absolute writer spool");
    if bundle.try_exists()? {
        return Ok(());
    }
    let spool = bundle.parent().context("missing Portable writer spool")?;
    fs::create_dir_all(spool)?;
    let work = tempfile::tempdir_in(spool)?;
    let stage = work.path().join("facets");
    ensure!(product.key(publisher)? == key, "Portable compiler inputs changed before staging");
    let cache = work.path().join("lake-cache");
    if product.projection.is_some() {
        lake::observed_facets(
            "stage", publisher, product.config, &cache, &stage, &product.facets,
            &hosted_query_environment(&clean(), &cache),
        )?;
    } else {
        lake::comparison_facets("stage", publisher, product.config, &cache, &stage, &product.facets)?;
    }
    ensure!(product.key(publisher)? == key, "Portable compiler inputs changed during staging");
    let files = fs::read_dir(&stage)?
        .map(|entry| Ok(entry?.file_name().into_string().map_err(|_| anyhow::anyhow!("non-UTF8 Portable artifact"))?))
        .collect::<Result<Set>>()?;
    let source = output(&argv!["git", "rev-parse", "--verify", "HEAD"], Some(&clean()), None)?;
    let request = work.path().join("request.json");
    fs::write(&request, serde_json::to_vec(&serde_json::json!({
        "source": source.trim(),
        "input_sha256": key,
        "files": files,
    }))?)?;
    let args = argv![publisher, "stage-generated-product", request, stage, bundle];
    let _ = output(&args, Some(&clean()), None)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e8b0947a555252f287e0af3972b7b280e4630822c178cb7fca9f7ab8cc8db2cc Lock the generation store and atomically switch only managed outputs.
pub fn publish(tree: &Path, target: &Path) -> Result<()> {
    let parent = target.parent().context("output has no parent")?;
    let store = parent.join(format!(
        ".{}.generations",
        target
            .file_name()
            .context("invalid output")?
            .to_string_lossy()
    ));
    fs::create_dir_all(&store)?;
    let mut hash = Sha256::new();
    for file in files(tree)? {
        if file.extension().is_some_and(|s| s == "lean") {
            fs::remove_file(file)?;
            continue;
        }
        hash.update(text(file.strip_prefix(tree)?));
        hash.update([0]);
        hash.update(source_fingerprint(&file)?.digest);
    }
    let generation = store.join(format!("{:x}", hash.finalize()));
    let lock = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(store.join(".lock"))?;
    lock.lock()?;
    if target.is_symlink() {
        ensure!(
            target.read_link()?.parent() == Some(store.strip_prefix(parent)?),
            "output belongs to another build: {}",
            target.display()
        );
    } else if target.exists() {
        fs::remove_dir(target)?;
    }
    if !generation.exists() {
        fs::rename(tree, &generation)?;
    }
    let temp = tempfile::tempdir_in(store)?;
    let link = temp.path().join("current");
    symlink(generation.strip_prefix(parent)?, &link)?;
    fs::rename(link, target)?;
    println!("Lean artifacts: {}", target.display());
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 015fffa78f2473e324a1de2a2413c93eb47b09e68aa2e5f1d62845d1c3e11938 Decode and group official JSON measurements by declaration and defining module.
pub fn merge(rows: &mut Map<(String, String), Value>, report: Value) -> Result<()> {
    for row in report["declarations"]
        .as_array()
        .context("missing declaration measurements")?
    {
        let field = |key: &str| {
            row[key]
                .as_str()
                .map(str::to_string)
                .with_context(|| format!("missing declaration {key}"))
        };
        let identity = (field("name")?, field("module")?);
        let prior = rows.get(&identity);
        ensure!(
            compatible_measurement(prior.is_some(), prior == Some(row)),
            "inconsistent official axiom measurement for {identity:?}"
        );
        rows.insert(identity, row.clone());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b58a34c50877d06eff34610f8a69f5274eac571f82cde04defa67db53024146 Bind Lean module identifiers to source paths, reporting missing owners.
fn subset(sources: &Sources, names: &[String]) -> Result<Sources> {
    names
        .iter()
        .map(|name| {
            Ok((
                name.clone(),
                sources
                    .get(name)
                    .with_context(|| format!("missing source {name}"))?
                    .clone(),
            ))
        })
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2315ec1c28826201a44e5a19705a0aad9472fcfd19d5c43b89cb5ff3d83c0c94 Encode downstream names for the consumer audit CLI using the verified root filter.
fn clients(modules: &[String]) -> Names {
    modules
        .iter()
        .filter(|n| policy::is_downstream(root(n)))
        .cloned()
        .collect()
}

#[cfg(not(verus_keep_ghost))]
struct Comparison<'a> {
    graph: &'a Graph,
    mixed: &'a Set,
    isolated: String,
    hosted: Names,
    environment: &'a Environment,
}
#[cfg(not(verus_keep_ghost))]
impl Comparison<'_> {
    // verus-boundary 6aa943801de851991bd976a06ee92ac4a67511a1b668b9aadcae910d3259054b Invoke the consumer auditor and collect its per-group JSON reports.
    fn compare(
        &self,
        search: &str,
        names: &[String],
        ports: &[String],
        report: Option<&Path>,
    ) -> Result<Vec<Value>> {
        let pure = names
            .iter()
            .filter(|n| !self.mixed.contains(*n))
            .cloned()
            .collect::<Names>();
        let mixed = names
            .iter()
            .filter(|n| self.mixed.contains(*n))
            .cloned()
            .collect::<Names>();
        let mut groups = vec![];
        if !pure.is_empty() || !ports.is_empty() {
            groups.push((args![path(AUDIT), "--consumer", &self.isolated], pure));
        }
        if !mixed.is_empty() {
            let deps: Set = closure(self.graph, &mixed)?.into_iter().collect();
            groups.push((
                self.hosted.clone(),
                names
                    .iter()
                    .filter(|n| deps.contains(*n))
                    .cloned()
                    .collect(),
            ));
        }
        let mut env = self.environment.clone();
        env.insert(
            "OMEGA_CACHE_CONSUMER_MODE".into(),
            if report.is_some() {
                "official-interface"
            } else {
                "common-interface"
            }
            .to_string(),
        );
        if let Some(file) = report {
            env.insert("OMEGA_OFFICIAL_AXIOM_REPORT".into(), text(file));
        }
        let mut rows = Map::new();
        for (mut cmd, targets) in groups {
            cmd.push(search.into());
            cmd.extend(targets);
            cmd.push("--basis".into());
            cmd.extend_from_slice(ports);
            if let Some(file) = report.filter(|file| file.exists()) {
                fs::remove_file(file)?;
            }
            run(&cmd, Some(&env))?;
            if let Some(file) = report {
                merge(&mut rows, json(file)?)?;
            }
        }
        Ok(rows.into_values().collect())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 39d1b5e4f0e642abb76da356842d44de84991f6a59b67ea2687aff2e81b0a809 Coordinate immutable Lake snapshots, compile each requested backend and publish selected outputs.
pub fn check(
    only: &[String],
    backend: Backend,
    destination: Option<&Path>,
    scope: Option<&scope::Scope>,
    comparison: Option<&tempfile::TempDir>,
) -> Result<()> {
    let lean = output(&argv!["lake", "env", "printenv", "LEAN"], None, None)?;
    let lean = lean.trim();
    let (sources, graph) = import_graph(lean, &[scope::STRICT, scope::LIBRARY].concat())?;
    let candidates = scope::consumers(&graph)?;
    let limited = scope.is_some() || !only.is_empty();
    let mut selected = if limited {
        only.to_vec()
    } else {
        candidates.iter().cloned().collect()
    };
    selected.sort();
    selected.dedup();
    for n in &selected {
        ensure!(
            candidates.contains(n),
            "outside the strict downstream closure: {n}"
        );
    }
    ensure!(
        !selected.is_empty() || scope.is_some_and(|s| !s.basis.is_empty()),
        "no downstream consumers selected"
    );
    println!(
        "Portable consumer targets ({}): {}",
        selected.len(),
        selected.join(" ")
    );
    let all_basis: Set = graph.keys().filter(|n| basis(n)).cloned().collect();
    let (official_basis, facade_graph) = import_graph(lean, scope::OFFICIAL)?;
    ensure!(
        all_basis.iter().eq(official_basis.keys()),
        "standard and strict module trees differ"
    );
    let mut roots = selected.clone();
    if let Some(s) = scope {
        roots.extend_from_slice(&s.basis)
    } else if !limited {
        roots.extend(all_basis.iter().cloned())
    }
    let modules = closure(&graph, &roots)?;
    let ports = modules
        .iter()
        .filter(|n| basis(n))
        .cloned()
        .collect::<Names>();
    let mut downstream = clients(&modules);
    let mut common_roots = if let Some(s) = scope {
        s.common.clone()
    } else if backend == Backend::Both {
        all_basis
            .iter()
            .chain(
                candidates
                    .iter()
                    .filter(|n| n.starts_with("OmegaChecks.Portable.")),
            )
            .cloned()
            .collect()
    } else {
        vec![]
    };
    let mut compiled = modules.clone();
    let mut seen: Set = compiled.iter().cloned().collect();
    compiled.extend(
        closure(&graph, &common_roots)?
            .into_iter()
            .filter(|n| seen.insert(n.clone())),
    );
    let mut strict_sources = subset(&sources, &compiled)?;
    let mut official_graph = graph.clone();
    official_graph.extend(facade_graph);
    let mut official_inputs = sources.clone();
    official_inputs.extend(official_basis.clone());
    let mut certificates = vec![];
    if backend == Backend::Both {
        let mut required = args![CERT];
        if !scope::hosts(&graph, &compiled, false)?.is_empty() {
            required.push("OmegaChecks.InitPort.HostedBitwise".into());
        }
        certificates = closure(&graph, &required)?;
    }
    let official_sources = subset(
        &official_inputs,
        &closure(
            &official_graph,
            &[compiled.as_slice(), &certificates].concat(),
        )?,
    )?;
    let mut tracked: BTreeSet<_> = official_sources.values().cloned().collect();
    tracked.extend(scope::RULES.map(path));
    tracked.extend(files(&path("tools/audit/src"))?);
    tracked.insert(path("src/OmegaChecks/Portable/ArtifactHashes.lean"));
    if backend != Backend::Mathlib {
        tracked.extend(strict_sources.values().cloned());
        let mut tools = args![
            "OmegaChecks.InitCompiler",
            "OmegaBuild.Commands",
            "OmegaBuild.Plan",
            "OmegaChecks.InitPort.Hosted"
        ];
        if backend == Backend::Both {
            tools.push("OmegaChecks.Portable.Exports".into());
        }
        tracked.extend(subset(&sources, &closure(&graph, &tools)?)?.into_values());
    }
    let mut hashes = Snapshot::new();
    for p in tracked {
        hashes.insert(p.clone(), source_fingerprint(&p)?);
    }
    let packages = reference_packages()?;
    let environment = clean();
    let destination = destination.map(std::path::absolute).transpose()?;
    let temp = if let Some(dest) = destination.as_ref() {
        let parent = dest.parent().context("output directory requires parent")?;
        fs::create_dir_all(parent)?;
        tempfile::tempdir_in(parent)?
    } else {
        tempfile::tempdir()?
    };
    let dir = temp.path().canonicalize()?;
    let strict = dir.join("strict");
    let official = dir.join("standard");
    let mut stage = Stage {
        lean,
        packages: &packages,
        environment: &environment,
        snapshots: Map::new(),
        hosted_bundle: None,
    };
    let official_path = stage.compile(false, false, &official_sources, &official, None)?;
    let mut plan = lake::Plan::default();
    let mut mixed = Set::new();
    let mut isolated = String::new();
    let mut hosted = vec![];
    if backend != Backend::Mathlib {
        plan = lake::backend_plan(&official_path, &compiled, Some(&environment))?;
        strict_sources.retain(|n, _| !plan.skipped.contains_key(n));
        downstream.retain(|n| !plan.skipped.contains_key(n));
        common_roots.retain(|n| !plan.skipped.contains_key(n));
        fs::create_dir(&strict)?;
        if !strict_sources.is_empty() {
            if backend == Backend::Both {
                mixed = scope::hosts(
                    &graph,
                    &strict_sources.keys().cloned().collect::<Names>(),
                    false,
                )?;
                mixed.retain(|n| strict_sources.contains_key(n));
            }
            let mut pure = strict_sources.clone();
            pure.retain(|n, _| !mixed.contains(n));
            isolated = stage.compile(true, false, &pure, &strict, None)?;
            if !mixed.is_empty() {
                let projection = dir.join("projection");
                let parts = hosted::foundation_files(&strict)?;
                let key = hosted::fingerprint(&strict, &parts)?;
                hosted::project(&strict, &projection, &parts, true)?;
                stage
                    .snapshots
                    .insert(projection.clone(), snapshot(&projection)?);
                let required: Set = closure(&graph, &mixed.iter().cloned().collect::<Names>())?
                    .into_iter()
                    .collect();
                strict_sources.retain(|n, _| required.contains(n) && !foundation(n));
                let search = stage.compile(
                    true,
                    false,
                    &strict_sources,
                    &dir.join("witnesses"),
                    Some((&projection, &key)),
                )?;
                hosted = args![
                    path(AUDIT),
                    "--hosted-consumer",
                    &strict,
                    dir.join("witnesses"),
                    search
                ];
            }
        }
    }
    let compare = Comparison {
        graph: &graph,
        mixed: &mixed,
        isolated,
        hosted,
        environment: &environment,
    };
    let mut report = None;
    if backend == Backend::Both {
        let common = closure(&graph, &common_roots)?;
        let common_basis = common
            .iter()
            .filter(|n| basis(n))
            .cloned()
            .collect::<Names>();
        let mut common_path = String::new();
        if !common.is_empty() {
            let mut inputs = subset(
                &official_sources,
                &closure(&official_graph, &[common.as_slice(), &certificates].concat())?,
            )?;
            let facades = facades(lean, &strict, &common_basis, &official_path, comparison)?;
            for (name, (normal, sealed)) in facades {
                ensure!(
                    bytes(&official_basis[&name])? == normal.as_bytes(),
                    "{name} does not re-export the compiled strict interface"
                );
                let file = at(&path(COMMON), &name, "lean");
                if !file.is_file() || bytes(&file)? != sealed.as_bytes() {
                    write_atomic(&file, sealed.as_bytes())?;
                }
                let fp = source_fingerprint(&file)?;
                ensure!(
                    fp.digest == <[u8; 32]>::from(Sha256::digest(sealed.as_bytes())),
                    "generated interface changed before compilation"
                );
                hashes.insert(file.clone(), fp);
                inputs.insert(name, file);
            }
            common_path = stage.compile(false, true, &inputs, &dir.join("common"), None)?;
        }
        comparison_native::build(false, Some(&environment))?;
        verify(&stage.snapshots)?;
        if !common.is_empty() {
            let consumers = clients(&common);
            compare.compare(&common_path, &consumers, &common_basis, None)?;
            println!(
                "Common computational interface checked: {} basis modules, {} downstream modules",
                common_basis.len(),
                consumers.len()
            );
        }
        let mut rows = compare.compare(
            &official_path,
            &downstream,
            &ports,
            Some(&dir.join("official-axioms.json")),
        )?;
        let mut reported = Map::new();
        let mut consumers = downstream.clone();
        for n in &modules {
            if let Some(chain) = plan.skipped.get(n) {
                reported.insert(n.clone(), chain);
                consumers.push(n.clone());
            }
        }
        for row in plan.declarations {
            if reported.contains_key(
                row["module"]
                    .as_str()
                    .context("missing declaration module")?,
            ) {
                rows.push(row);
            }
        }
        report = Some(
            json!({"backend":"mathlib","consumerModules":consumers,"declarations":rows,"mathlibOnly":reported}),
        );
    }
    verify(&stage.snapshots)?;
    for (p, fp) in hashes {
        ensure!(
            source_fingerprint(&p)? == fp,
            "source changed during the backend check: {}",
            p.display()
        );
    }
    if let Some(dest) = destination {
        if !only.is_empty() && backend == Backend::Both {
            let keep: Set = closure(&official_graph, &[modules, certificates].concat())?
                .into_iter()
                .collect();
            for n in official_sources.keys().filter(|n| !keep.contains(*n)) {
                for ext in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] {
                    let p = at(&official, n, ext);
                    if p.is_file() {
                        fs::remove_file(p)?;
                    }
                }
            }
        }
        publish(
            if backend == Backend::Strict {
                &strict
            } else {
                &official
            },
            &dest,
        )?;
    }
    if let Some(data) = report {
        let report = path(".lake/build/omega-checks").join(if limited {
            "selected-official-axioms.json"
        } else {
            "official-axioms.json"
        });
        write_atomic(&report, format!("{data}\n").as_bytes())?;
        println!(
            "Official declaration axiom dependencies: {}",
            report.display()
        );
        println!(
            "Dual compilation and exported declarations checked: {} modules",
            downstream.len()
        );
    } else {
        println!(
            "{backend:?} backend compiled {} downstream modules (single backend)",
            downstream.len()
        );
    }
    Ok(())
}
