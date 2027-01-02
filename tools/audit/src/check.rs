#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn run_full(full: bool, incremental: bool, has_scope: bool, changed: bool) -> (run: bool)
    ensures run == (full || incremental || (!has_scope && !changed)),
{
    full || incremental || (!has_scope && !changed)
}

fn root_cache_variable(target: &str) -> (variable: Option<&'static str>)
    ensures variable == if target@ == "omegaAudit"@ { Some("OMEGA_ROOT_AUDITOR_CACHE") }
        else if target@ == "omegaBackendPlan"@ { Some("OMEGA_ROOT_PLANNER_CACHE") } else { None },
{
    if target == "omegaAudit" {
        Some("OMEGA_ROOT_AUDITOR_CACHE")
    } else if target == "omegaBackendPlan" {
        Some("OMEGA_ROOT_PLANNER_CACHE")
    } else {
        None
    }
}

pub fn generated_view(standalone: bool, imports_omega_init: bool, uses_host: bool) -> (view: Option<bool>)
    ensures
        (view is None) == (!standalone || !imports_omega_init),
        (view == Some(true)) == (standalone && imports_omega_init && uses_host),
        (view == Some(false)) == (standalone && imports_omega_init && !uses_host),
{
    if standalone && imports_omega_init { Some(uses_host) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use clap::{Args, Parser, Subcommand, ValueEnum};
#[cfg(not(verus_keep_ghost))]
use lake::{AUDIT, BUILD, MATHLIB, RECORDS};
#[cfg(not(verus_keep_ghost))]
use portable::Backend;
#[cfg(not(verus_keep_ghost))]
use scope::{Scope, closure, terminal};
#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[cfg(not(verus_keep_ghost))]
#[derive(Parser)]
#[command(name = "omega-audit")]
pub(crate) struct Cli {
    #[command(subcommand)]
    mode: Mode,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Subcommand)]
enum Mode {
    #[command(hide = true)]
    PrintEnv0,
    #[command(hide = true)]
    StrictCacheReplay { request: PathBuf, stage: PathBuf },
    /// Execute verification or resolve its affected targets.
    Check(Check),
    /// Compile consumers against the strict or pinned reference foundations.
    Portable {
        #[arg(long,conflicts_with_all=["backend","output","modules"])]
        regenerate_facades: bool,
        #[arg(long, value_enum)]
        backend: Option<Backend>,
        #[arg(long)]
        output: Option<PathBuf>,
        modules: Vec<String>,
    },
    /// Dispatch Lake with an isolated or hosted overlay.
    #[command(disable_help_flag = true)]
    StrictLake {
        #[arg(allow_hyphen_values = true, trailing_var_arg = true)]
        args: Vec<String>,
    },
    /// Stage or restore explicit compiler facets for the pinned comparison profile.
    ComparisonCache {
        operation: CacheFacetOperation,
        #[arg(long)]
        publisher: PathBuf,
        #[arg(long)]
        scratch: Option<PathBuf>,
        #[arg(long)]
        bundle: Option<PathBuf>,
        #[arg(long)]
        key: Option<String>,
        #[arg(required = true)]
        facets: Vec<String>,
    },
    /// Accept a verified comparison artifact inside an isolated generated-product replay.
    #[command(hide = true)]
    AcceptComparisonCache {
        publisher: PathBuf,
        config: PathBuf,
        scratch: PathBuf,
        #[arg(long, required = true, action = clap::ArgAction::Append)]
        facet: Vec<String>,
        bundle: PathBuf,
    },
    /// Read or record the exact audit result requested by the Lean driver.
    Cache {
        operation: Operation,
        manifest: PathBuf,
    },
}

#[cfg(not(verus_keep_ghost))]
#[derive(ValueEnum, Clone, Copy)]
enum Operation {
    Lookup,
    Store,
}

#[cfg(not(verus_keep_ghost))]
#[derive(ValueEnum, Clone, Copy)]
enum CacheFacetOperation {
    Request,
    Stage,
    Restore,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Args)]
struct Check {
    #[arg(long, group = "mode")]
    full: bool,
    #[arg(long, group = "mode")]
    incremental: bool,
    #[arg(long,num_args=0..,value_name="MODULE",group="mode")]
    library: Option<Vec<String>>,
    #[arg(long,group="mode",requires_all=["changed","cache_targets"],conflicts_with="scope")]
    write_scope: Option<PathBuf>,
    #[arg(long, env = "CI_CHANGED_PATHS_FILE")]
    changed: Option<PathBuf>,
    #[arg(long, env = "OMEGA_SCOPE_FILE")]
    scope: Option<PathBuf>,
    #[arg(long)]
    cache_targets: Option<PathBuf>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5005afd6449b33651520fedbcb8d4ab59e57154d0768444b8dc9aff23ab670ab Parse CLI inputs and route to the selected audit, filesystem or Lake operation.
pub fn entry() -> Result<u8> {
    match Cli::parse().mode {
        Mode::PrintEnv0 => print_env0()?,
        Mode::StrictCacheReplay { request, stage } => strict_cache::replay(&request, &stage)?,
        Mode::Check(args) => check(args)?,
        Mode::Portable {
            regenerate_facades,
            backend,
            output,
            modules,
        } => {
            if regenerate_facades {
                portable::regenerate()?
            } else {
                portable::check(
                    &modules,
                    backend.unwrap_or(Backend::Mathlib),
                    output.as_deref(),
                    None,
                )?
            }
        }
        Mode::StrictLake { args } => lake::strict_lake(args)?,
        Mode::ComparisonCache { operation, publisher, scratch, bundle, key, facets } => {
            let mode = match operation {
                CacheFacetOperation::Request => {
                    ensure!(scratch.is_none() && bundle.is_none() && key.is_none(), "unexpected comparison request option");
                    println!("{}", lake::comparison_request(&publisher, &facets)?);
                    return Ok(0);
                }
                CacheFacetOperation::Stage => "stage",
                CacheFacetOperation::Restore => "restore",
            };
            lake::comparison_cache(mode, &publisher,
                scratch.as_deref().context("missing comparison scratch path")?,
                bundle.as_deref().context("missing comparison bundle path")?,
                &facets,
                key.as_deref().context("missing comparison cache key")?)?;
        }
        Mode::AcceptComparisonCache { publisher, config, scratch, facet, bundle } =>
            lake::comparison_facets("restore", &publisher, &config, &scratch, &bundle, &facet)?,
        Mode::Cache {
            operation,
            manifest,
        } => {
            let cache = PathBuf::from(
                std::env::var_os("OMEGA_AUDIT_CACHE").context("missing OMEGA_AUDIT_CACHE")?,
            );
            return Ok(u8::from(!cache::operate(
                checkout(),
                &cache,
                &manifest,
                matches!(operation, Operation::Store),
            )?));
        }
    }
    Ok(0)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a0220b768c91c87da4e2137fd56c7571c410964da88883f55cb6bfe1dc18cc4e Read CI inputs and publish scope, cache roots and Actions outputs or run affected Lake builds.
fn check(args: Check) -> Result<()> {
    if let Some(file) = args.write_scope {
        let scope = scope::discover(&args.changed.unwrap())?;
        let targets = scope.cache_targets();
        let cache = args.cache_targets.unwrap();
        fs::write(file, format!("{}\n", serde_json::to_string(&scope)?))?;
        fs::write(
            &cache,
            targets.iter().map(|n| format!("{n}\n")).collect::<String>(),
        )?;
        if let Some(out) = std::env::var_os("GITHUB_OUTPUT") {
            let mut f = fs::OpenOptions::new().create(true).append(true).open(out)?;
            if !targets.is_empty() {
                writeln!(f, "targets-file={}", cache.display())?
            }
            if let Some(report) = scope.report() {
                writeln!(f, "report-file={report}")?
            }
        }
        println!(
            "Omega scope: {} cache roots, {} consumer targets, {} common targets",
            targets.len(),
            scope.consumers.len(),
            scope.common.len()
        );
    } else if let Some(names) = args.library {
        root_native("omegaAudit")?;
        ContextData::load()?.library(&names, false)?;
    } else if run_full(
        args.full,
        args.incremental,
        args.scope.is_some(),
        args.changed.is_some(),
    ) {
        full(args.incremental)?;
    } else {
        let scope: Scope = if let Some(file) = args.scope {
            json(file)?
        } else {
            scope::discover(&args.changed.unwrap())?
        };
        if !scope.shared.is_empty() {
            println!("Shared Omega inputs changed: {}", scope.shared.join(" "));
            return full(false);
        }
        if scope.cache_targets().is_empty() {
            println!("No affected Omega modules");
            return Ok(());
        }
        println!(
            "Affected Omega library and witness targets: {}",
            scope.library.join(" ")
        );
        if !scope.library.is_empty() {
            root_native("omegaAudit")?;
            ContextData::load()?.library(&scope.library, false)?;
        }
        if scope.importer_affected() {
            probes::ordinary()?
        }
        if !scope.basis.is_empty() || scope.product {
            product()?
        }
        if scope.report().is_some() {
            portable::check(&scope.consumers, Backend::Both, None, Some(&scope))?
        }
        if scope.basis.iter().any(|n| n == scope::FIB) {
            probes::fibonacci()?
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 20fd82e844f713a6cec26125c4025f74d73d3143304507b94e922814e15721b9 Bind the selected native target to the private cache already accepted by the CI reader.
pub fn root_native_environment(target: &str) -> Option<Environment> {
    let variable = root_cache_variable(target)?;
    let dir = std::env::var_os(variable).filter(|value| !value.is_empty())?;
    let mut env = process::clean();
    strict_cache::cache_environment(&mut env, Path::new(&dir));
    Some(env)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a00834a5a6cd7b8ee76cd6290b939d6c049c2e26ce4b6c2068b440a32f3687e Build the requested native target in the root workspace with its accepted cache if present.
fn root_native(target: &str) -> Result<()> {
    run(&argv!["lake", "build", target], root_native_environment(target).as_ref())
}

#[cfg(not(verus_keep_ghost))]
pub struct ContextData {
    pub env: Environment,
    pub graph: Graph,
}
#[cfg(not(verus_keep_ghost))]
impl ContextData {
    // verus-boundary 2d2cc9d1a8e6c01c15a885ca4cae2f6f15746dd7de7b638340d0315417b54262 Query the isolated Lake environment and import graph.
    fn load() -> Result<Self> {
        let env = environment(&mathlib(&argv!["-f", lake::isolated()?]))?;
        let (_, graph) = import_graph(&env["LEAN"], &[scope::STRICT, scope::LIBRARY].concat())?;
        Ok(Self { env, graph })
    }

    // verus-boundary e6812a26c007c78467dd51f0f7574000615c070d0d7072b5139dd6bd70ffbb76 Build strict targets and their records, compare the records with the observed closure and on request replay that closure without them.
    pub fn library(&self, names: &[String], whole: bool) -> Result<()> {
        let g = &self.graph;
        for n in names {
            ensure!(
                g.contains_key(n)
                    && (foundation(n) || matches!(root(n), "OmegaBuild" | "OmegaChecks")),
                "unknown Omega module {n}"
            );
        }
        let mut selected: Set = names.iter().cloned().collect();
        let mut generated = Map::new();
        for n in &selected {
            let imports = &g[n];
            if let Some(hosted) = generated_view(
                n.starts_with("OmegaChecks.InitPort.consumers."),
                imports.iter().any(|d| root(d) == "OmegaInit"),
                imports.iter().any(|d| matches!(root(d), "Init" | "Lean")),
            ) {
                generated.insert(n.clone(), hosted);
            }
        }
        if !generated.is_empty() {
            let temp = tempfile::tempdir()?;
            let port = temp.path().join("port");
            let roots = generated
                .keys()
                .flat_map(|n| &g[n])
                .filter(|d| root(d) == "OmegaInit")
                .map(|d| d[5..].to_owned())
                .collect();
            probes::generate_scoped(&port, roots)?;
            for (name, hosted) in generated {
                let view = port.join(if hosted { "hosted" } else { "lib" });
                for dep in g[&name].iter().filter(|d| root(d) == "OmegaInit") {
                    ensure!(
                        at(&view, dep, "olean").is_file(),
                        "{name}: missing {dep} in {}",
                        view.display()
                    );
                }
                let mut env = self.env.clone();
                env.insert("LEAN_PATH".into(), text(view));
                run(
                    &argv![&env["LEAN"], at(&path("src"), &name, "lean")],
                    Some(&env),
                )?;
                selected.remove(&name);
            }
            if selected.is_empty() {
                return Ok(());
            }
        }
        let support: Set = selected
            .iter()
            .filter(|n| root(n) == "OmegaBuild")
            .cloned()
            .collect();
        if !support.is_empty() {
            run(
                &[args!["lake"], lake::build_args(&terminal(g, &support))].concat(),
                None,
            )?;
            selected.retain(|n| !support.contains(n));
            if selected.is_empty() {
                return Ok(());
            }
        }
        let mut modules: Names = if selected.is_empty() || selected.contains("OmegaChecks.Audit") {
            g.keys().filter(|n| foundation(n)).cloned().collect()
        } else {
            closure(g, &selected.iter().cloned().collect::<Names>())?
                .into_iter()
                .filter(|n| foundation(n))
                .collect()
        };
        let mut targets = selected.clone();
        targets.extend(modules.iter().cloned());
        if selected.is_empty() {
            targets.extend(
                g.keys()
                    .filter(|n| {
                        root(n) == "OmegaChecks"
                            && !matches!(n.split('.').nth(1), Some("InitPort" | "InitInventory"))
                    })
                    .cloned(),
            );
        }
        let roots = targets.iter().cloned().collect::<Names>();
        let skipped = library_mathlib_only(g, &roots)?;
        if !skipped.is_empty() {
            modules.retain(|n| !skipped.contains(n));
            targets.extend(
                closure(g, &roots)?
                    .into_iter()
                    .filter(|n| root(n) != "OmegaBuild"),
            );
            targets.retain(|n| !skipped.contains(n));
        }
        if !targets.is_empty() {
            lake::build(g, &terminal(g, &targets))?
        }
        let roots = terminal(g, &modules.iter().cloned().collect());
        if !roots.is_empty() {
            comparison_native::build(false, None)?;
            run(
                &mathlib(&argv![
                    "build",
                    format!("+{}", scope::CERT),
                    "+OmegaChecks.InitCompiler.ProofRules"
                ]),
                None,
            )?;
            let foundations = modules.iter().filter(|n| basis(n)).cloned().collect();
            let records = path(RECORDS);
            let (file, packages) = lake::check_targets()?;
            lake::build_records(
                (&file, &packages),
                &records.join("foundations.txt"),
                g,
                &roots,
                &foundations,
            )?;
            let interfaces = records.join("interfaces.json");
            let lib = path(BUILD).join("lib/lean");
            let mut checks = vec![args![path(AUDIT), "--library", &lib, records, interfaces]];
            if whole {
                checks.push(args![path(AUDIT), "--exact-roots", lib])
            }
            let env = audit_environment()?;
            for mut cmd in checks {
                cmd.extend_from_slice(&roots);
                cmd.push("--".into());
                cmd.extend_from_slice(&modules);
                run(&cmd, Some(&env))?;
            }
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 06c6ce4ff2a0b5681e6ca58b1d4b901f706c47bbf6f6a7301a5baa9709db0af1 Construct the mixed product search path from Lake and compile the correspondence witness.
fn product() -> Result<()> {
    let witness = path(scope::WITNESS);
    let env = environment(&argv!["lake"])?;
    let lean = &env["LEAN"];
    let inputs = Sources::from([("ProductCorrespondence".into(), witness.clone())]);
    let imports = &scope::parse_graph(lean, &inputs)?["ProductCorrespondence"];
    let mut products = Names::new();
    let mut reference = Names::new();
    for n in imports {
        if foundation(n) {
            products.push(n.clone())
        } else if root(n) == "Mathlib" {
            reference.push(format!("@mathlib/+{n}:olean"))
        } else {
            ensure!(
                matches!(n.as_str(), "Init" | "Lean"),
                "unexpected product correspondence import: {n}"
            );
        }
    }
    ensure!(
        !products.is_empty() && !reference.is_empty(),
        "missing product or reference imports"
    );
    let mut clean = clean();
    run(
        &[args!["lake"], lake::build_args(&products)].concat(),
        Some(&clean),
    )?;
    run(
        &mathlib(&[args!["build"], reference].concat()),
        Some(&clean),
    )?;
    let runtime =
        path(output(&argv![lean, "--print-libdir"], Some(&clean), None)?.trim()).canonicalize()?;
    let product_lib = path(".lake/build/lib/lean");
    let product_path: BTreeSet<_> = std::env::split_paths(&env["LEAN_PATH"]).map(path).collect();
    let reference_path: Vec<_> = std::env::split_paths(&audit_environment()?["LEAN_PATH"])
        .map(path)
        .collect();
    let packages = portable::reference_packages()?;
    let mut expected = packages.clone();
    expected.extend([path(MATHLIB).join(".lake/build/lib/lean"), runtime.clone()]);
    ensure!(
        product_path == BTreeSet::from([product_lib.clone(), runtime.clone()])
            && reference_path.iter().cloned().collect::<BTreeSet<_>>() == expected,
        "unexpected product or reference Lean paths: {product_path:?}, {reference_path:?}"
    );
    let mut search = vec![product_lib];
    search.extend(reference_path.into_iter().filter(|p| packages.contains(p)));
    search.push(runtime);
    clean.insert("LEAN_PATH".into(), text(std::env::join_paths(search)?));
    run(&argv![lean, "-j1", witness], Some(&clean))?;
    println!(
        "Product mathematical correspondence verified: {}",
        scope::WITNESS
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 593646d9b9c1a243df1be677042971254dc6c336265b931192b5d772b1d1016b Discard earlier records, run the backend probes and compare both Lake manifests before and after compilation.
pub(crate) fn full(incremental: bool) -> Result<()> {
    let initial = ["lake-manifest.json", "checks/mathlib/lake-manifest.json"]
        .map(|p| Ok((p, bytes(path(p))?)))
        .into_iter()
        .collect::<Result<Vec<_>>>()?;
    // Every module is replayed again. Records of earlier runs must not take part.
    match fs::remove_dir_all(path(RECORDS)) {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => return Err(error.into()),
        _ => {}
    }
    let ctx = ContextData::load()?;
    let fixture = path("checks/mathlib/fixtures/backend-plan");
    root_native("omegaBackendPlan")?;
    let mut env = environment(&argv!["lake"])?;
    let temp = tempfile::tempdir()?;
    run(
        &argv![
            &env["LEAN"],
            "-o",
            temp.path().join("PlannerFixture.olean"),
            fixture.join("PlannerFixture.lean")
        ],
        Some(&env),
    )?;
    env.insert(
        "LEAN_PATH".into(),
        format!("{}:{}", temp.path().display(), env["LEAN_PATH"]),
    );
    run(&argv![&env["LEAN"], fixture.join("Check.lean")], Some(&env))?;
    probes::ordinary()?;
    product()?;
    probes::audits(&ctx)?;
    probes::generated(&ctx.env)?;
    portable::check(&[], Backend::Both, None, None)?;
    probes::fibonacci()?;
    if incremental {
        probes::incremental(&ctx)?
    }
    for (file, original) in initial {
        ensure!(
            bytes(path(file))? == original,
            "Lake manifest changed: {file}"
        );
        println!("{file} SHA-256: {}", sha(original));
    }
    Ok(())
}
