use anyhow::{Context, Result, bail, ensure};
use clap::{Parser, Subcommand};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap as Map, BTreeSet as Set},
    fs,
    path::{Path, PathBuf},
};
use tempfile::Builder;

#[macro_use]
mod command;
use command::{Call, helper, lake};
mod build;
mod consumers;
mod coverage;
mod native;
mod policy;
mod report;
#[cfg(test)]
mod tests;

const HERE: &str = "src/OmegaChecks/InitPort";
const STRICT: &str = "strict/OmegaChecks/InitPort";
const DEFAULT_SEED: &str = ".lake/build/omega-strict/lib/lean";

// verus-boundary be5ec273420b95fa18f7522e93166960b1bfe4a2afbbfd9171160870d7313ab9 Resolve a repository-relative Lean helper path
fn here(name: &str) -> PathBuf {
    Path::new(HERE).join(name)
}
// verus-boundary 7dd84e8da952ac9b25f5eb90afb547df796543a4264b01f733c49f93488b06e9 Map dotted Lean module names to OS-native artifact paths
fn module(base: &Path, name: &str, ext: &str) -> PathBuf {
    base.join(name.replace('.', "/")).with_extension(ext)
}
// verus-boundary 9465cdcb53213154b733c288c96bad0eaf1a8d74298dd7554e10c344e4f33c67 Read JSONL artifacts with contextual file errors
fn jsonl(path: &Path) -> Result<Vec<Vec<String>>> {
    lines(&fs::read_to_string(path).with_context(|| path.display().to_string())?)
        .with_context(|| path.display().to_string())
}
// verus-boundary 6233b342eede096f6bfa1ef8dd3d4b542e318c7801bcd3c475e1bc17403691ff Decode JSON string vectors from compiler output
fn lines(text: &str) -> Result<Vec<Vec<String>>> {
    text.lines()
        .map(|line| Ok(serde_json::from_str(line)?))
        .collect()
}
// verus-boundary a83d60fa07c4baabc09eeb4afc1d15e343cb58a0af626ff1f6d5700266a1da7f Read a JSON file emitted by a Lean helper
fn read_json(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(
        &fs::read(path).with_context(|| path.display().to_string())?,
    )?)
}
// verus-boundary 1262629869f7dfe37ea698d67ffb8900ed22d596635b091e545eace5ee6fc3a8 Serialize a selection or rejection map into compiler inputs
fn write_json(path: &Path, data: impl Into<Value>) -> Result<()> {
    fs::write(path, format!("{}\n", data.into()))?;
    Ok(())
}

#[derive(Parser)]
#[command(about = "Generate and audit Lean Init modules from the repository root")]
struct Cli {
    #[command(subcommand)]
    operation: Operation,
}

#[derive(Subcommand)]
enum Operation {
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

// verus-boundary f1af467ad7439530257a61814f1c2d45c90ce49c7d5d588fbbede9f1a60cdf1f Create private staging directories and publish checked output by filesystem rename
fn staged(output: &Path, generate: impl FnOnce(&Path, &Path) -> Result<()>) -> Result<()> {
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
    generate(temp.path(), &product)?;
    ensure!(
        !target.try_exists()?,
        "output directory appeared during generation"
    );
    fs::rename(&product, &target)?;
    Ok(())
}

// verus-boundary 1b9d3cd8a8786091878505a21c9471dc3b7fa1185f085dac519ec964b05263b6 Parse command-line options, validate filesystem inputs and coordinate publication
fn main() -> Result<()> {
    match Cli::parse().operation {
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
            let installed = seed.as_deref().unwrap_or(Path::new(DEFAULT_SEED));
            ensure!(
                installed.join("OmegaInit.olean.private").is_file(),
                "compiled strict OmegaInit seed missing at {}",
                installed.display()
            );
            staged(&output, |stage, product| {
                build::snapshot_seed(
                    installed,
                    stage,
                    seed.is_none().then(|| Path::new("strict")),
                    Path::new(DEFAULT_SEED),
                )?;
                let roots = if full { build::all_modules()? } else { modules };
                let exclude_empty = exclude.is_empty();
                build::generate(stage, product, &roots, exclude)?;
                let mut reported = false;
                if full {
                    report::report(product, require_complete)?;
                    build::downstream(product, product, jobs.get(), "omegamath-audit.txt")?;
                    reported = true;
                }
                let mut hosted = false;
                if !isolated_only {
                    build::hosted(
                        product,
                        if full {
                            "OmegaMath".to_string()
                        } else {
                            format!("Omega{}", roots[0])
                        },
                        exclude_empty,
                    )?;
                    hosted = true;
                }
                ensure!(
                    policy::publish(full, reported, isolated_only, hosted),
                    "incomplete product"
                );
                Ok(())
            })
        }
    }
}
