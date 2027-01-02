#[cfg(not(verus_keep_ghost))]
pub enum Views {
    Isolated,
    BuildHosted,
    RestoreHosted,
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use omega_audit::{Graph, audit_environment, source_fingerprint};
#[cfg(not(verus_keep_ghost))]
use rayon::prelude::*;
#[cfg(not(verus_keep_ghost))]
use walkdir::WalkDir;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 36a8913a3ae002c962e6777633988748e8e28099f09e3ff78fc98c4214ef596e Enumerate compiler artifacts with walkdir and OS paths
pub fn files(root: &Path, ext: &str) -> Result<Vec<PathBuf>> {
    let mut result = Vec::new();
    if root.exists() {
        for path in WalkDir::new(root) {
            let path = path?.into_path();
            if path.is_file() && path.extension().is_some_and(|e| e == ext) {
                result.push(path);
            }
        }
    }
    result.sort();
    Ok(result)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 03adf166f5180f82878a1f9c0324db76482b43f40619cf9bd3214b8d91d55153 Read lean --print-prefix and enumerate the installed olean files
pub fn all_modules() -> Result<Vec<String>> {
    let prefix = cmd!("lean", "--print-prefix").checked()?;
    let lib = Path::new(prefix.trim()).join("lib/lean");
    let mut names = vec!["Init".into()];
    for file in files(&lib.join("Init"), "olean")? {
        names.push(
            file.strip_prefix(&lib)?
                .with_extension("")
                .to_string_lossy()
                .replace('/', "."),
        );
    }
    names.sort();
    Ok(names)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 325f182591d8792af06e1dc2a5d23cc565f1e1a8e574d0a738a5b7eafdb9f7f0 Copy and compare strict seed and native artifacts on disk
pub fn snapshot_seed(
    installed: &Path,
    stage: &Path,
    sources: Option<&Path>,
    default: &Path,
) -> Result<()> {
    let base = sources.unwrap_or(installed);
    let mut modules = vec![PathBuf::from("OmegaInit.olean")];
    for path in files(
        &base.join("OmegaInit"),
        if sources.is_some() { "lean" } else { "olean" },
    )? {
        modules.push(path.strip_prefix(base)?.with_extension("olean"));
    }
    for module in modules {
        if !installed.join(&module).is_file() {
            continue;
        }
        let parts = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];
        let mut copied = Vec::new();
        for part in parts {
            let rel = module.with_extension(part);
            let src = installed.join(&rel);
            if !src.is_file() {
                continue;
            }
            let dest = stage.join("seed").join(&rel);
            fs::create_dir_all(dest.parent().unwrap())?;
            fs::copy(&src, &dest)?;
            copied.push((src, dest));
        }
        let name = module.with_extension("c");
        let mut source = installed.join("../../ir").join(&name);
        let local = source.is_file();
        let mut equal = true;
        if !local {
            source = default.join("../../ir").join(&name);
            if !source.is_file() {
                continue;
            }
            for (path, dest) in &mut copied {
                *path = default.join(dest.strip_prefix(stage.join("seed"))?);
                if !path.is_file() || fs::read(path)? != fs::read(dest)? {
                    equal = false;
                    break;
                }
            }
        }
        if !reuse_native(local, copied.len() == parts.len(), equal) {
            continue;
        }
        let dest = stage.join("seed-native").join(&name);
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::copy(&source, &dest)?;
        copied.push((source, dest));
        for (path, dest) in copied {
            ensure!(
                fs::read(path)? == fs::read(dest)?,
                "seed changed while collecting {}",
                module.display()
            );
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 625b91e15326d9d4791b9969c247bef176d805d645b28c5918deaafb25c43223 Traverse the Lean module map with external BTreeSet storage and verified traversal_step
pub fn reachable(graph: &Graph, roots: &[&str]) -> Set<String> {
    let mut seen = Set::new();
    let mut pending = roots.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    while let Some(n) = pending.pop() {
        if traversal_step(seen.insert(n.clone()), graph.contains_key(&n)) {
            pending.extend(graph[&n].iter().cloned())
        }
    }
    seen
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4ffc4dde1827bc12e19ad19e435dad3fab972b2150e52ca87ac5d1518ce9fdd6 Materialize Lean import layers using BTreeMap and validate_schedule
pub(crate) fn layers(graph: &Graph) -> Result<Vec<Vec<String>>> {
    let mut remaining = graph.clone();
    for deps in graph.values() {
        for dep in deps {
            remaining.entry(dep.clone()).or_default();
        }
    }
    let mut result = vec![];
    while !remaining.is_empty() {
        let ready = remaining
            .iter()
            .filter(|(_, deps)| deps.is_empty())
            .map(|(n, _)| n.clone())
            .collect::<Set<_>>();
        ensure!(
            validate_schedule(remaining.len(), ready.len()),
            "cyclic module imports through {:?}",
            remaining.keys().next()
        );
        remaining.retain(|n, deps| {
            deps.retain(|dep| !ready.contains(dep));
            !ready.contains(n)
        });
        result.push(ready.into_iter().collect());
    }
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary baa16f2273aff50ee7dba72987226c61d267bd0329ff46b86f8fda832a853d95 Read candidate-edges JSONL and resolve imported owner names via priority and accept_edge
pub fn cyclic_declarations(edges: &Path) -> Result<(Map<String, String>, Vec<String>)> {
    let mut graph = Graph::new();
    let mut imports = Graph::new();
    let mut candidates: Map<(String, String), Set<String>> = Map::new();
    for row in jsonl(edges)? {
        ensure!(row.len() >= 3, "invalid candidate edges: {row:?}");
        let owner = &row[0];
        let deps: Set<String> = serde_json::from_str(&row[2])?;
        if row[1].is_empty() {
            graph.insert(owner.clone(), deps);
            imports.insert(
                owner.clone(),
                serde_json::from_str(row.get(3).context("missing physical imports")?)?,
            );
        } else {
            for dep in deps {
                candidates
                    .entry((owner.clone(), dep))
                    .or_default()
                    .insert(row[1].clone());
            }
        }
    }
    layers(&graph)?;
    let mut ancestors = Graph::new();
    for owner in layers(&imports)?.into_iter().flatten() {
        let mut parents = Set::new();
        for dep in imports.get(&owner).into_iter().flatten() {
            parents.insert(dep.clone());
            parents.extend(ancestors[dep].iter().cloned());
        }
        ancestors.insert(owner, parents);
    }
    let mut sorted = Vec::new();
    for ((owner, dep), names) in candidates {
        let reverse = ancestors
            .get(&dep)
            .context("unknown dependency")?
            .contains(&owner);
        let indirect = !ancestors
            .get(&owner)
            .context("unknown owner")?
            .contains(&dep);
        sorted.push((
            priority(reverse, indirect),
            std::cmp::Reverse(names.len()),
            owner,
            dep,
            names,
        ));
    }
    sorted.sort();
    let mut rejected = Map::new();
    for (_, _, owner, dep, names) in sorted {
        if accept_edge(reachable(&graph, &[&dep]).contains(&owner)) {
            graph.get_mut(&owner).context("no module")?.insert(dep);
        } else {
            for name in names {
                rejected.insert(
                    name,
                    format!("cyclic module dependency from {owner} to {dep}"),
                );
            }
        }
    }
    Ok((rejected, layers(&graph)?.into_iter().flatten().collect()))
}

#[cfg(not(verus_keep_ghost))]
pub type Inventory = Map<(String, String), (String, String)>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 701a6df9044685e7e827e1b8a86779d429ae4956aa79824b9f1c4e174f19395a Deserialize the kernel inventory stream by module and declaration
pub fn inventory(product: &Path) -> Result<Inventory> {
    let mut inv = Map::new();
    for row in jsonl(&product.join("inventory.jsonl"))? {
        let [owner, name, _, status, dep]: [String; 5] = row
            .try_into()
            .map_err(|_| anyhow::anyhow!("invalid inventory row"))?;
        inv.insert((owner, name), (status, dep));
    }
    Ok(inv)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5bb5e461bde1a1ab48ffceaa9895c9005d757e035e16f5b46ca4a6a11b59d30b Look up string keys from the compiler inventory for eligible_interface
pub fn has(inv: &Inventory, owner: &str, names: &str) -> bool {
    names.split_whitespace().all(|n| {
        let status = inv.get(&(owner.into(), n.into())).map(|(s, _)| s.as_str());
        eligible_interface(
            status.is_some(),
            status == Some("added"),
            status == Some("existing"),
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 26b4227b5600f426fb5b5fc48ea977dae75ca8010dcab872f5aa2c970d9fa6f0 Decode the modules.json adjacency list produced by Modules.lean
pub(crate) fn graph(product: &Path) -> Result<Graph> {
    let rows: Vec<(String, Set<String>)> =
        serde_json::from_value(read_json(&product.join("modules.json"))?)?;
    Ok(rows.into_iter().collect())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c117dfd29dd990de10c80fa1552d30ea29c092412237f9c2c3e888ae7d0140fd Reports the measured duration and actual result of the existing InitPort operation.
fn measure<T>(phase: &str, operation: impl FnOnce() -> Result<T>) -> Result<T> {
    use std::io::{self, Write};

    let _ = writeln!(io::stderr(), "InitPort {phase} started");
    let start = std::time::Instant::now();
    let result = operation();
    let status = if result.is_ok() { "completed" } else { "failed" };
    let _ = writeln!(
        io::stderr(),
        "InitPort {phase} {status} in {:.2}s",
        start.elapsed().as_secs_f64()
    );
    result
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 01eb5ef934a40b85e4ddd40638a25adf2abd3d284207475b8c9b2e88a1dd4637 Drive Lake, compare emitted rejections and archive kernel audit output
pub fn generate(
    stage: &Path,
    product: &Path,
    roots: &[String],
    excluded: Vec<String>,
) -> Result<()> {
    let transfer = stage.join("transfer");
    let artifact = product.join("lib");
    let seed = stage.join("seed");
    let mut omitted: Map<String, String> = excluded
        .into_iter()
        .map(|n| (n, "explicit exclusion".into()))
        .collect();
    let mut rejected = fs::File::create(product.join("interface-rejections.jsonl"))?;
    command::root_auditor(&[
        "+OmegaChecks.InitPort.Kernel",
        "+OmegaChecks.InitPort.GeneratedNative",
        "+OmegaChecks.InitPort.MacroMethodsNative",
    ])
    .run()?;
    lake(true)
        .args([
            "build",
            "+OmegaChecks.Interface.Equations",
            "+OmegaChecks.InitPort.Select",
            "+OmegaChecks.InitPort.DuplicateSites",
        ])
        .run()?;
    let env = audit_environment()?;
    let run_reference = |program: &str| {
        let mut call = cmd!(&env["LEAN"], "--run", here(&format!("{program}.lean")));
        call.command.envs(&env);
        call
    };
    measure("quotient seed preparation", || {
        helper(false, "Kernel").arg("--prepare-quot").arg(&seed).run()
    })?;
    let order = stage.join("candidate-order.json");
    let edges = stage.join("candidate-edges.jsonl");
    let distribute = || -> Result<Graph> {
        let mut modules = helper(false, "Modules");
        if order.is_file() {
            modules.arg("--order").arg(&order);
        }
        measure("module distribution", || {
            modules.arg(&transfer).arg(&seed).arg(&artifact).args(roots).run()
        })?;
        graph(product)
    };
    loop {
        let exclusions = stage.join("exclusions.json");
        write_json(&exclusions, json!(omitted.iter().collect::<Vec<_>>()))?;
        measure("kernel translation", || {
            helper(false, "Kernel")
                .arg(&seed)
                .arg(&transfer)
                .arg(product.join("inventory.jsonl"))
                .arg(exclusions)
                .args(roots)
                .env("LEAN_ABORT_ON_PANIC", "1")
                .run()
        })?;
        let mut modules = distribute()?;
        if !order.is_file() && layers(&modules).is_err() {
            write_json(&order, json!(cyclic_declarations(&edges)?.1))?;
            modules = distribute()?;
        }
        let new = if layers(&modules).is_err() {
            cyclic_declarations(&edges)?.0
        } else {
            let results = stage.join("selection.jsonl");
            measure("interface selection", || {
                run_reference("Select")
                    .arg(&artifact)
                    .arg(&seed)
                    .arg(&transfer)
                    .arg(&results)
                    .args(modules.keys())
                    .run()
            })?;
            let selected = pairs(&results)?;
            if selected.is_empty() {
                break;
            }
            selected
        };
        ensure!(
            may_retry(
                new.len(),
                new.keys().filter(|k| !omitted.contains_key(*k)).count()
            ),
            "no progress resolving {} rejected declarations",
            new.len()
        );
        use std::io::Write;
        for (name, reason) in new {
            if !omitted.contains_key(&name) {
                writeln!(rejected, "{}", json!([name, reason]))?;
            }
            omitted.insert(name, reason);
        }
        rejected.flush()?;
    }
    measure("duplicate theorem verification", || {
        run_reference("DuplicateSites").arg(product).run()
    })?;
    let graph = graph(product)?;
    let ordered = layers(&graph)?.into_iter().flatten().collect::<Vec<_>>();
    measure("axiom dependency verification", || {
        helper(false, "ExportAxioms").arg(&artifact).args(graph.keys()).run()
    })?;
    let inv = inventory(product)?;
    measure("native build and probes", || {
        native::compile(stage, product, &graph, &ordered, &inv)
    })?;
    let mut audit = cmd!(".lake/build/bin/omegaAudit", "--exact-roots", &artifact);
    audit.command.envs(env);
    measure("independent kernel replay", || {
        audit.args(graph.keys()).arg("--").args(ordered).log(&product.join("audit.txt"))
    })?;
    let count = |status: &str| inv.values().filter(|(s, _)| s == status).count();
    println!(
        "{} translated declarations; {} source seed declarations",
        count("added"),
        count("existing")
    );
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3bd19098af60816dd094e6813d04eb95028b7b2606930da294637750ad5f8315 Read two-column JSONL rejection records
pub fn pairs(path: &Path) -> Result<Map<String, String>> {
    let mut result = Map::new();
    for row in jsonl(path)? {
        let [name, reason]: [String; 2] = row
            .try_into()
            .map_err(|_| anyhow::anyhow!("invalid rejection row"))?;
        result.insert(name, reason);
    }
    Ok(result)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8be3a90724668e7252f1ffc6f9b781d5a5428e1d4a4095ac25634df36f189b7f Translate nested Lake TOML values to Lean command-line arguments
fn options(value: &toml::Value, prefix: &str, args: &mut Vec<String>) {
    if let Some(table) = value.as_table() {
        for (k, v) in table {
            options(v, &format!("{prefix}{k}."), args)
        }
    } else {
        args.push(format!(
            "-D{}={}",
            prefix.trim_end_matches('.'),
            value
                .as_str()
                .map(str::to_owned)
                .unwrap_or_else(|| value.to_string())
        ));
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cc070670cf21cbdd519d4957b7c4f11d4ebd6016587397c17c382bf5e81eca7c Schedule Lean compiler workers, compare fingerprints and run the downstream audit
pub fn downstream(basis: &Path, product: &Path, jobs: usize, log: &str) -> Result<()> {
    let output = product.join("lib");
    fs::create_dir_all(&output)?;
    let lean = cmd!("lake", "env", "printenv", "LEAN")
        .checked()?
        .trim()
        .to_owned();
    let (sources, mut graph) = omega_audit::import_graph(
        &lean,
        &[
            "strict/OmegaInit.lean",
            "strict/OmegaInit/*.lean",
            "strict/OmegaMathlib.lean",
            "strict/OmegaMathlib/*.lean",
            "src/OmegaMath.lean",
            "src/OmegaMath/*.lean",
        ],
    )?;
    let foundation = self::graph(basis)?;
    graph.extend(foundation.clone());
    let mut clients = sources
        .keys()
        .filter(|n| matches!(n.split('.').next(), Some("OmegaMath" | "OmegaMathlib")))
        .cloned()
        .collect::<Vec<_>>();
    ensure!(
        ["OmegaMath", "OmegaMathlib"]
            .iter()
            .all(|s| clients.iter().any(|n| n == s)),
        "missing tracked OmegaMath or OmegaMathlib library sources"
    );
    let official = omega_audit::library_mathlib_only(&graph, &clients)?;
    clients.retain(|n| !official.contains(n));
    let imported = clients
        .iter()
        .flat_map(|n| graph[n].iter())
        .collect::<Set<_>>();
    let roots = clients
        .iter()
        .filter(|n| !imported.contains(n))
        .cloned()
        .collect::<Vec<_>>();
    let modules = omega_audit::closure(&graph, &roots)?;
    let opts: toml::Value = toml::from_str(&fs::read_to_string("lakefile.toml")?)?;
    let mut args = vec![];
    options(
        opts.get("leanOptions").context("missing leanOptions")?,
        "",
        &mut args,
    );
    let lib = basis.join("lib");
    let mut paths = vec![&output, &lib];
    paths.dedup();
    let paths = std::env::join_paths(paths)?;
    let mut work = Graph::new();
    let mut before = Map::new();
    let all = clients.iter().cloned().collect::<Set<_>>();
    for name in &clients {
        work.insert(
            name.clone(),
            graph[name].intersection(&all).cloned().collect(),
        );
        before.insert(name, source_fingerprint(&sources[name])?);
    }
    let pool = rayon::ThreadPoolBuilder::new().num_threads(jobs).build()?;
    for layer in layers(&work)? {
        pool.install(|| {
            layer.par_iter().try_for_each(|n| -> Result<()> {
                let project = if n.split('.').next() == Some("OmegaMathlib") {
                    "strict"
                } else {
                    "src"
                };
                let dest = module(&output, n, "olean");
                fs::create_dir_all(dest.parent().unwrap())?;
                cmd!(&lean, "-j1")
                    .args(&args)
                    .arg("-R")
                    .arg(project)
                    .arg("-o")
                    .arg(dest)
                    .arg(&sources[n])
                    .env("LEAN_PATH", &paths)
                    .run()
            })
        })?;
    }
    for (n, original) in before {
        ensure!(
            original == source_fingerprint(&sources[n])?,
            "consumer sources changed during compilation"
        );
    }
    cmd!(&lean, "--stdin")
        .env("LEAN_PATH", &paths)
        .input(include_str!("Consumer.lean"))
        .run()?;
    helper(false, "RootImports")
        .arg(&output)
        .arg(&lib)
        .args(foundation.keys())
        .run()?;
    command::root_auditor(&[]).run()?;
    let mut audit = cmd!(".lake/build/bin/omegaAudit", "--exact-roots", &paths);
    audit.command.envs(audit_environment()?);
    audit
        .args(roots)
        .arg("--")
        .args(modules)
        .log(&product.join(log))?;
    println!(
        "Rebuilt {} OmegaMath and OmegaMathlib modules against {}",
        clients.len(),
        lib.display()
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 17d4430759c55aa9090d683cba219f0ad20c64bca96aba017b4b244bd2ca6212 Run the same strict and optional Hosted clients for compiled and restored library files.
pub fn check_views(
    stage: &Path, product: &Path, root: &str, views: Views, exclude_empty: bool,
    default_seed: bool,
) -> Result<bool> {
    let inventory = inventory(product)?;
    let consumers = here("consumers");
    let lib = product.join("lib");
    clients(stage, &lib, &consumers, &inventory, false, default_seed)?;
    let view = product.join("hosted");
    match views {
        Views::Isolated => return Ok(false),
        Views::BuildHosted => omega_audit::make_view(&lib, &view)?,
        Views::RestoreHosted => omega_audit::restore_view(&lib, &view)?,
    }
    omega_audit::link_other_roots(&lib, &view)?;
    hosted_clients(&view, &inventory, root, exclude_empty)?;
    clients(stage, &view, &consumers, &inventory, true, default_seed)?;
    Ok(true)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f04590dad0a964a6038650448c1cbd1d21ec0e8df9a89f05c027f778bf6bf832 Run the existing Hosted Lean clients against the prepared projection.
fn hosted_clients(view: &Path, inv: &Inventory, consumer: &str, exclude_empty: bool) -> Result<()> {
    let mut probe = format!("import {consumer}\n");
    if has(inv, "Init.Data.Nat.Bitwise.Basic", "Nat.xor") {
        probe.push_str("import OmegaInit.Data.Nat.Bitwise.Basic\nexample : Omega.Nat.xor 3 5 = 6 := rfl\nexample : Omega.Nat.xor 170141183460469241176420269455174533121 2722258935367507717151729825193436119053 = 2892400118827976939438684163170029797388 := rfl\n");
    }
    if matches!(consumer, "OmegaMath" | "OmegaInit.Prelude") {
        probe.push_str("example {p q : Prop} (h : Omega.And p q) : p := Omega.And.left h\n");
    }
    cmd!("lean", "--stdin")
        .input(probe)
        .env("LEAN_PATH", view)
        .run()?;
    if consumer == "OmegaMath" {
        for root in ["OmegaInit", "OmegaMath"] {
            let source = format!(
                "module\nimport {root}\nexample (p : Prop) [Decidable p] : p ∨ ¬p := by\n  if h : p then exact Or.inl h else exact Or.inr h\n"
            );
            cmd!("lean", "--stdin")
                .input(source)
                .env("LEAN_PATH", view)
                .run()?;
        }
    }
    let exists = |module: &str| view.join(format!("OmegaInit/{module}.olean")).is_file();
    for (client, run) in [
        ("Quotient", true),
        ("Coercion", exists("Coe")),
        (
            "FinBasic",
            has(
                inv,
                "Init.Data.Fin.Basic",
                "Fin.elim0 Fin.coeToNat Fin.instOfNat",
            ),
        ),
        ("SetoidQuotient", exists("Core")),
        ("ThunkExt", exists("Ext")),
        ("Erased", exists("Data/Erased")),
        ("ListScan", exists("Data/List/Scan/Basic")),
    ] {
        if run {
            cmd!("lean", here(&format!("consumers/{client}Consumer.lean")))
                .env("LEAN_PATH", view)
                .run()?;
        }
    }
    if exclude_empty
        && [
            "Data/Array/Lemmas",
            "Data/List/Monadic",
            "Data/Vector/Lemmas",
            "Internal/Order/Lemmas",
        ]
        .into_iter()
        .all(exists)
    {
        let source = fs::read_to_string(here("consumers/ListSearchConsumer.lean"))?
            .replace("import Init.", "import OmegaInit.")
            .replace("_root_.", "Omega.");
        cmd!("lean", "--stdin")
            .input(source)
            .env("LEAN_PATH", view)
            .run()?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn accept_edge(reaches_owner: bool) -> (accepted: bool)
    ensures accepted == !reaches_owner,
{
    !reaches_owner
}

pub fn may_retry(rejected: usize, unseen: usize) -> (retry: bool)
    ensures retry == (rejected > 0 && unseen > 0 && unseen <= rejected),
{
    0 < unseen && unseen <= rejected
}

pub fn reuse_native(local_source: bool, complete_snapshot: bool, matches_cache: bool) -> (reuse: bool)
    ensures reuse == (local_source || (complete_snapshot && matches_cache)),
{
    local_source || (complete_snapshot && matches_cache)
}

pub fn eligible_interface(record_found: bool, added: bool, existing: bool) -> (ok: bool)
    ensures ok == (record_found && (added || existing)),
{
    record_found && (added || existing)
}

pub fn priority(reverse: bool, indirect: bool) -> (rank: u8)
    ensures
        (rank == 0) == (!reverse && !indirect),
        (rank == 1) == (!reverse && indirect),
        (rank == 2) == (reverse && !indirect),
        (rank == 3) == (reverse && indirect),
{
    if reverse { if indirect { 3 } else { 2 } } else if indirect { 1 } else { 0 }
}

pub fn traversal_step(new: bool, known: bool) -> (expand: bool)
    ensures expand == (new && known),
{
    new && known
}

pub fn validate_schedule(remaining: usize, ready: usize) -> (acyclic_step: bool)
    ensures acyclic_step == (remaining == 0 || ready > 0),
{
    remaining == 0 || ready > 0
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ecbd31eb1f73ae7cb5fc060409b7fc23ed39f2ca6b80b857199a5c5404209179 Resolve the live inventory and run Lean clients with a single generated search path.
pub fn clients(
    stage: &Path,
    view: &Path,
    consumers: &Path,
    inv: &Inventory,
    hosted: bool,
    default_seed: bool,
) -> Result<()> {
    let lean = |client: &str| {
        let mut cmd = Call::new("lean");
        cmd.env("LEAN_PATH", view);
        if !client.is_empty() {
            cmd.arg(consumers.join(format!("{client}.lean")));
        }
        cmd
    };
    let exists = |owner: &str| module(view, owner, "olean").is_file();
    if has(
        inv,
        "Init.Data.BitVec.Basic",
        "BitVec.unexpandBitVecOfNat BitVec.unexpandBitVecOfNatLt",
    ) {
        let output = lean("BitVecLiterals").checked()?;
        let ty = if hosted { "Omega.BitVec" } else { "BitVec" };
        ensure!(
            output
                .lines()
                .eq([format!("7#3 : {ty} 3"), format!("0#'⋯ : {ty} 1")]),
            "unexpected BitVecLiterals display in {}: {output}",
            view.display()
        );
    }
    if has(
        inv,
        "Init.Data.Array.Perm",
        "Array.Perm Array.Perm.refl Array.Perm.symm Array.instTransPerm Array.«term_~_»",
    ) {
        let output = lean("ArrayPermutation").checked()?;
        ensure!(
            output.lines().eq(["xs ~ ys : Prop", "xs.Perm ys : Prop"]),
            "unexpected ArrayPermutation display in {}: {output}",
            view.display()
        );
        let rejected=lean("").arg("--stdin").input("module\nprelude\nimport OmegaInit.Data.Array.Perm\nexample {α : Type u} (xs : Omega.Array α) : xs ~ xs := Omega.Array.Perm.refl xs\n").output()?;
        let diagnostic =
            String::from_utf8_lossy(&[rejected.stdout, rejected.stderr].concat()).into_owned();
        ensure!(
            scope_rejected(
                rejected.status.code().is_some_and(|s| s != 0),
                diagnostic.contains("error: expected token"),
                diagnostic.contains("error: unexpected token '~'")
            ),
            "array permutation notation must require its scope: {diagnostic}"
        );
    }
    if !hosted
        && has(
            inv,
            "Init.Core",
            "Quotient.mk decidable_of_decidable_of_iff",
        )
    {
        lean("")
            .arg(Path::new(STRICT).join("StrictQuotientFibers.lean"))
            .run()?;
    }
    if take_client(
        hosted,
        has(inv, "Init.Data.Iterators.Combinators.Take", "Std.Iter.take"),
        has(
            inv,
            "Init.Data.Iterators.Combinators.Monadic.Take",
            "Std.Iterators.Types.Take.instIterator",
        ),
    ) {
        lean("")
            .arg("-c")
            .arg(stage.join("iterator-take-client.c"))
            .arg(consumers.join("IteratorTakeConsumer.lean"))
            .run()?;
    }
    if hosted && exists("OmegaInit.Prelude") {
        let a = "174224571863520493293247799005065324265545";
        let b = (1u128 << 66) + 3;
        let q = (1u128 << 71) - 96;
        lean("").arg("--stdin").input(format!("module\npublic import OmegaInit.Prelude\npublic example : Omega.Nat.div 12 0 = 0 := rfl\npublic example : Omega.Nat.div {a} {b} = {q} := rfl\n")).run()?;
    }
    for (client, selected) in [
        (
            "Meta",
            !hosted
                && has(
                    inv,
                    "Init.Meta",
                    "Lean.Parser.Tactic.simpAutoUnfold Lean.Parser.Tactic.simpAllAutoUnfold Lean.Parser.Tactic.dsimpAutoUnfold",
                ),
        ),
        (
            "ExtraTactics",
            has(
                inv,
                "Init.TacticsExtra",
                "Lean.Parser.Tactic.tacticIterate____ Lean.Parser.Tactic.tacticRw_mod_cast___",
            ),
        ),
        (
            "ListNotation",
            has(inv, "Init.Data.List.Notation", "«term[_]» «term%[_|_]»")
                && has(inv, "Init.NotationExtra", "tacticFunext___")
                && has(inv, "Init.Data.List.Basic", "List.isEmpty"),
        ),
        (
            "IndexAndControl",
            has(
                inv,
                "Init.GetElem",
                "«term__[_]» «term__[_]'_» «term__[_]_?» «term__[_]_!»",
            ) && has(
                inv,
                "Init.Control.Basic",
                "«term_<&>_» «term_<||>_» «term_<&&>_» «term_>=>_» «term_<=<_» «term_=<<_» andM orM",
            ) && has(inv, "Init.Data.Fin.Basic", "Fin.val_lt_of_le"),
        ),
        (
            "PolymorphicRangeSyntax",
            has(
                inv,
                "Init.Data.Range.Polymorphic.PRange",
                "Std.«term*...*» Std.«term_...=_» Std.«term_<...<_»",
            ),
        ),
        (
            "SubarraySyntax",
            has(
                inv,
                "Init.Data.Array.Subarray",
                "Array.toSubarray Array.«term__[_:_]» Array.«term__[_:]» Array.«term__[:_]»",
            ),
        ),
        (
            "LegacyRange",
            has(
                inv,
                "Init.Data.Range.Basic",
                "Std.Legacy.Range Std.Legacy.Range.«term[:_]» Std.Legacy.Range.«term[_:_]» Std.Legacy.Range.«term[:_:_]» Std.Legacy.Range.«term[_:_:_]»",
            ),
        ),
        (
            "ListIntProd",
            has(
                inv,
                "Init.Data.List.Int.Prod",
                "List.prod_replicate_int List.prod_append_int List.prod_reverse_int",
            ),
        ),
        (
            "WordRings",
            has(
                inv,
                "Init.GrindInstances.Ring.BitVec",
                "Lean.Grind.instCommRingBitVec",
            ) && has(
                inv,
                "Init.GrindInstances.Ring.SInt",
                "Lean.Grind.instCommRingISize",
            ) && has(
                inv,
                "Init.GrindInstances.Ring.UInt",
                "Lean.Grind.instCommRingUSize",
            ),
        ),
        (
            "GrindRingDefaults",
            has(
                inv,
                "Init.Grind.Ring.Basic",
                "Lean.Grind.CommSemiring Lean.Grind.Ring",
            ) && has(inv, "Init.Data.Nat.Basic", "Nat.mul_comm Nat.mul_add"),
        ),
        (
            "NatBitwiseConsumer",
            has(
                inv,
                "Init.Data.Nat.Bitwise.Lemmas",
                "Nat.bitwise_div_two_pow Nat.bitwise_mod_two_pow Nat.bitwise_mul_two_pow Nat.shiftLeft_bitwise_distrib Nat.shiftRight_bitwise_distrib",
            ),
        ),
        (
            "ListLexConsumer",
            has(inv, "Init.Data.List.Basic", "List.lex") && exists("OmegaInit.Data.List.Lex"),
        ),
        (
            "StringCharTraversal",
            has(
                inv,
                "Init.Data.String.Lemmas.Iterate",
                "String.Slice.forIn_eq_forIn_chars String.forIn_eq_forIn_chars",
            ),
        ),
        (
            "StringPatternMatchers",
            has(
                inv,
                "Init.Data.String.Slice",
                "String.Slice.Pos.skip? String.Slice.Pos.revSkip?",
            ) && has(
                inv,
                "Init.Data.String.Pattern.Char",
                "String.Slice.Pattern.Char.instForwardPatternChar String.Slice.Pattern.Char.instBackwardPatternChar",
            ) && has(
                inv,
                "Init.Data.String.Pattern.String",
                "String.Slice.Pattern.ForwardSliceSearcher.instForwardPattern_1 String.Slice.Pattern.BackwardSliceSearcher.instBackwardPattern_1",
            ),
        ),
        (
            "StringSearchTraversal",
            has(
                inv,
                "Init.Data.String.Lemmas.Pattern.Char",
                "String.Slice.find?_char_eq_find?_beq String.Slice.revFind?_char_eq_revFind?_beq",
            ),
        ),
        (
            "OrderFactoriesConsumer",
            has(
                inv,
                "Init.Data.Order.Factories",
                "Std.IsPreorder.of_le Std.IsPartialOrder.of_le Std.IsLinearPreorder.of_le Std.IsLinearOrder.of_le Std.LawfulOrderMin.of_le_min_iff Std.LawfulOrderMin.of_min_le Std.LawfulOrderMax.of_max_le_iff Std.LawfulOrderMax.of_le_max LE.ofLT",
            ),
        ),
        (
            "NatLcmSimpConsumer",
            hosted
                && has(
                    inv,
                    "Init.Data.Nat.Lcm",
                    "Nat.lcm_zero_right Nat.gcd_mul_lcm",
                ),
        ),
        (
            "NatSqrtDefEqConsumer",
            hosted && has(inv, "Init.Data.Nat.Sqrt.Lemmas", "Nat.sqrt.eq_1"),
        ),
        (
            "ListMembership",
            hosted
                && has(
                    inv,
                    "Init.Data.List.Basic",
                    "List.elem List.contains List.insert",
                ),
        ),
        (
            "GrindExt",
            hosted && default_seed && exists("OmegaInit.Grind.Ext"),
        ),
        (
            "ListCountTactics",
            hosted && default_seed && exists("OmegaInit.Data.List.Nat.Count"),
        ),
    ] {
        if selected {
            lean(client).env("LEAN_ABORT_ON_PANIC", "1").run()?;
        }
    }
    Ok(())
}

verus! {
pub fn take_client(hosted: bool, take: bool, iterator: bool) -> (selected: bool)
    ensures selected == (hosted && take && iterator),
{
    hosted && take && iterator
}

pub fn scope_rejected(failed: bool, expected_token: bool, unexpected_tilde: bool) -> (ok: bool)
    ensures ok == (failed && (expected_token || unexpected_tilde)),
{
    failed && (expected_token || unexpected_tilde)
}
}
