#[cfg(not(verus_keep_ghost))]
use anyhow::{Context, Result, bail, ensure};
#[cfg(not(verus_keep_ghost))]
use clap::{Parser, Subcommand};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap as Map, BTreeSet as Set},
    fs,
    path::{Path, PathBuf},
};
#[cfg(not(verus_keep_ghost))]
use tempfile::Builder;

#[macro_use]
mod command;
#[cfg(not(verus_keep_ghost))]
use command::{Call, helper, lake};
mod build;
mod cache;
mod consumers;
mod coverage;
mod native;
mod policy;
mod report;
#[cfg(any(test, verus_keep_ghost))]
mod tests;

#[cfg(not(verus_keep_ghost))]
const HERE: &str = "src/OmegaChecks/InitPort";
#[cfg(not(verus_keep_ghost))]
const STRICT: &str = "strict/OmegaChecks/InitPort";
#[cfg(not(verus_keep_ghost))]
const DEFAULT_SEED: &str = ".lake/build/omega-strict/lib/lean";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6a28c237b3d57a13d7e5f9810e5b46a9c1195b12896907d3624768dfa9f527dd Resolve a repository-relative Lean helper path
fn here(name: &str) -> PathBuf {
    Path::new(HERE).join(name)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b398f7b50afcdf57d979ba0df7d92844e6053419266c38a9973d293cc12ca332 Map dotted Lean module names to OS-native artifact paths
fn module(base: &Path, name: &str, ext: &str) -> PathBuf {
    base.join(name.replace('.', "/")).with_extension(ext)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 72fbd19dcba09605d22fa12a0b0fa734428a779e76486d197a495edf1873648f Read JSONL artifacts with contextual file errors
fn jsonl(path: &Path) -> Result<Vec<Vec<String>>> {
    lines(&fs::read_to_string(path).with_context(|| path.display().to_string())?)
        .with_context(|| path.display().to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5bf5528c177feb240851d70d62907b2765bbea938211faa4016cf73ab16f1f6e Decode JSON string vectors from compiler output
fn lines(text: &str) -> Result<Vec<Vec<String>>> {
    text.lines()
        .map(|line| Ok(serde_json::from_str(line)?))
        .collect()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 69a6200ced8a7cc0c54e300fab2d3e3833ba7fdb3e746804f9e4bedbeb2a93cf Read a JSON file emitted by a Lean helper
fn read_json(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(
        &fs::read(path).with_context(|| path.display().to_string())?,
    )?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a15bc92e8da74ced11373a459af3a05e44438b82980622ca8908cd894dac5008 Serialize a selection or rejection map into compiler inputs
fn write_json(path: &Path, data: impl Into<Value>) -> Result<()> {
    fs::write(path, format!("{}\n", data.into()))?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Parser)]
#[command(about = "Generate and audit Lean Init modules from the repository root")]
struct Cli {
    #[command(subcommand)]
    operation: Operation,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Subcommand)]
enum Operation {
    #[command(hide = true)]
    PrintEnv0,
    /// Generate the selected Init roots or all installed Init modules.
    Build {
        output: PathBuf,
        modules: Vec<String>,
        #[arg(long)]
        seed: Option<PathBuf>,
        #[arg(long)]
        isolated_only: bool,
        #[arg(long)]
        exclude: Vec<String>,
        #[arg(long)]
        require_complete: bool,
        #[arg(short = 'j', default_value = "4")]
        jobs: std::num::NonZeroUsize,
        /// Stage the verified scoped Lean view with this lean-build-cache publisher.
        #[arg(long, requires = "stage_generated")]
        cache_publisher: Option<PathBuf>,
        /// Write an exact compiled view for later restoration by a trusted reader.
        #[arg(long, requires = "cache_publisher", conflicts_with_all = ["seed", "require_complete"])]
        stage_generated: Option<PathBuf>,
        /// Include the native objects and verify them with the registered native consumer.
        #[arg(long, requires = "stage_generated")]
        native_replay: bool,
    },
    /// Restore a verified scoped Lean consumer view using the prepared strict seed.
    RestoreGenerated {
        output: PathBuf,
        #[arg(required = true)]
        modules: Vec<String>,
        #[arg(long)]
        publisher: PathBuf,
        #[arg(long)]
        bundle: PathBuf,
        #[arg(long)]
        trusted_receipt_sha256: String,
        /// Source of the authorized producer supplied by the publication reader.
        #[arg(long)]
        producer_source: Option<String>,
        #[arg(long)]
        native_replay: bool,
        #[arg(long)]
        isolated_only: bool,
        #[arg(long)]
        exclude: Vec<String>,
    },
    #[command(hide = true)]
    GeneratedRequest {
        #[arg(required = true)]
        modules: Vec<String>,
        #[arg(long)]
        native_replay: bool,
    },
    #[command(hide = true)]
    ValidateGenerated {
        #[arg(long = "root", required = true)]
        modules: Vec<String>,
        #[arg(long)]
        isolated_only: bool,
        #[arg(long)]
        exclude: Vec<String>,
        #[arg(long)]
        native_replay: bool,
        product: PathBuf,
    },
    /// Regenerate the inventory and public type evidence of a generated product.
    Report {
        product: PathBuf,
        #[arg(long)]
        require_complete: bool,
    },
    /// Rebuild OmegaMath against a generated basis.
    Omegamath {
        basis: PathBuf,
        output: PathBuf,
        #[arg(short = 'j', default_value = "4")]
        jobs: std::num::NonZeroUsize,
    },
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ee40c039c74684086f994d2f6a8baf27d0e588d9650189039a8ede5f80cd29f Create private staging directories and publish checked output by filesystem rename
fn staged<T>(output: &Path, generate: impl FnOnce(&Path, &Path) -> Result<T>) -> Result<T> {
    let target = std::path::absolute(output)?;
    ensure!(
        !target.try_exists()?,
        "output directory already exists: {}",
        target.display()
    );
    let parent = target.parent().context("missing output parent")?;
    fs::create_dir_all(parent)?;
    let temp = Builder::new().prefix(".init-port-").tempdir_in(parent)?;
    let product = temp.path().join("product");
    fs::create_dir(&product)?;
    let result = generate(temp.path(), &product)?;
    ensure!(
        !target.try_exists()?,
        "output directory appeared during generation"
    );
    fs::rename(&product, &target)?;
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bce883f6cba75240105b24590faff56915919755205f37aa7ea0e16d39a79239 Select the registered strict Lake configuration and request its foundation library.
fn strict_seed() -> Result<Call> {
    let mut build = lake(true);
    build.arg("-f").arg(omega_audit::isolated()?).args(["build", "OmegaInit"]);
    Ok(build)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5423fc726f5788c7637b14fb05e09fb5478c3af38271437ebd848392cdc63715 Parse command-line options, validate filesystem inputs and coordinate publication
fn main() -> Result<()> {
    match Cli::parse().operation {
        Operation::PrintEnv0 => omega_audit::print_env0(),
        Operation::GeneratedRequest { modules, native_replay } => cache::request(&cache::Scope {
            roots: &modules, exclude: &[], isolated: false, native_replay,
        }),
        Operation::RestoreGenerated {
            output, modules, publisher, bundle, trusted_receipt_sha256, producer_source, isolated_only, exclude,
            native_replay,
        } => cache::restore(
            &publisher, &bundle, &trusted_receipt_sha256, producer_source.as_deref(), &output,
            &cache::Scope { roots: &modules, exclude: &exclude, isolated: isolated_only, native_replay },
        ),
        Operation::ValidateGenerated { modules, isolated_only, exclude, native_replay, product } =>
            cache::validate(&product, &cache::Scope {
                roots: &modules, exclude: &exclude, isolated: isolated_only, native_replay,
            }),
        Operation::Report {
            product,
            require_complete,
        } => report::report(&product.canonicalize()?, require_complete),
        Operation::Omegamath {
            basis,
            output,
            jobs,
        } => {
            let basis = basis.canonicalize()?;
            ensure!(
                basis.join("lib/OmegaInit.olean.private").is_file(),
                "the generated library must include OmegaInit"
            );
            staged(&output, |_, product| {
                build::downstream(&basis, product, jobs.get(), "audit.txt")
            })
        }
        Operation::Build {
            output,
            modules,
            seed,
            isolated_only,
            exclude,
            require_complete,
            jobs,
            cache_publisher,
            stage_generated,
            native_replay,
        } => {
            let full = modules.is_empty();
            ensure!(
                !require_complete || full,
                "--require-complete must scan the entire pinned Init"
            );
            ensure!(
                modules
                    .iter()
                    .all(|n| n == "Init" || n.starts_with("Init.")),
                "module roots must belong to Init"
            );
            let requested_cache = cache_publisher.as_deref().zip(stage_generated.as_deref());
            if requested_cache.is_some() {
                (cache::Scope { roots: &modules, exclude: &exclude, isolated: isolated_only, native_replay }).check()?;
            }
            let identity = staged(&output, |stage, product| {
                if seed.is_none() {
                    strict_seed()?.run()?;
                }
                let installed = seed.as_deref().unwrap_or(Path::new(DEFAULT_SEED));
                ensure!(
                    installed.join("OmegaInit.olean.private").is_file(),
                    "compiled strict OmegaInit seed missing at {}",
                    installed.display()
                );
                build::snapshot_seed(
                    installed,
                    stage,
                    seed.is_none().then(|| Path::new("strict")),
                    Path::new(DEFAULT_SEED),
                )?;
                let identity = requested_cache.and_then(|_| {
                    cache::identity(
                        &cache::Scope { roots: &modules, exclude: &exclude, isolated: isolated_only, native_replay },
                        stage,
                    ).map_err(|error| eprintln!("InitPort cache identity unavailable: {error:#}")).ok()
                });
                let roots = if full { build::all_modules()? } else { modules };
                let exclude_empty = exclude.is_empty();
                build::generate(stage, product, &roots, exclude)?;
                let mut reported = false;
                if full {
                    report::report(product, require_complete)?;
                    build::downstream(product, product, jobs.get(), "omegamath-audit.txt")?;
                    reported = true;
                }
                let hosted = build::check_views(
                    stage,
                    product,
                    &if full { "OmegaMath".to_string() } else { format!("Omega{}", roots[0]) },
                    if isolated_only { build::Views::Isolated } else { build::Views::BuildHosted },
                    exclude_empty,
                    seed.is_none(),
                )?;
                ensure!(
                    publish(full, reported, isolated_only, hosted),
                    "incomplete product"
                );
                Ok(identity)
            })?;
            if let Some(((publisher, bundle), identity)) = requested_cache.zip(identity) {
                let publish_bundle = || -> Result<()> {
                    let output = std::path::absolute(&output)?;
                    let parent = output.parent().context("missing generated output parent")?;
                    let scratch = Builder::new().prefix(".init-cache-copy-").tempdir_in(parent)?;
                    cache::stage(publisher, bundle, scratch.path(), &output, &identity)
                };
                if let Err(error) = publish_bundle() {
                    eprintln!("InitPort product built; cache stage unavailable: {error:#}");
                }
            }
            Ok(())
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn publish(full: bool, report: bool, isolated: bool, hosted: bool) -> (ok: bool)
    ensures ok == ((!full || report) && (isolated || hosted)),
{
    (!full || report) && (isolated || hosted)
}
}
