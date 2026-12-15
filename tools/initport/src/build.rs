use super::*;
use omega_audit::{Graph, audit_environment, source_fingerprint};
use rayon::prelude::*;
use walkdir::WalkDir;

// verus-boundary 283e027cfd7d386a064d0c340f169f1d5039045cb16e449390df93f033f392a2 Enumerate compiler artifacts with walkdir and OS paths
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
// verus-boundary 427d6846a349097cfb2152c85e2263ae40180e48c631c325ecdb9a7a08217c85 Read lean --print-prefix and enumerate the installed olean files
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

// verus-boundary 8bd48494e7b53117be1017a9af1a30543030937dc6bea46fa8042fbc33a29a5f Copy and compare strict seed and native artifacts on disk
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
        if !policy::reuse_native(local, copied.len() == parts.len(), equal) {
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

// verus-boundary e0745489cecd1cd6b8203480bd2270fec57c5bcc5196f32cb7953929112330ff Traverse the Lean module map with external BTreeSet storage and verified traversal_step
pub fn reachable(graph: &Graph, roots: &[&str]) -> Set<String> {
    let mut seen = Set::new();
    let mut pending = roots.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    while let Some(n) = pending.pop() {
        if policy::traversal_step(seen.insert(n.clone()), graph.contains_key(&n)) {
            pending.extend(graph[&n].iter().cloned())
        }
    }
    seen
}

// verus-boundary 57dc0947e94f46347ee4842ade0d8a4984c02d507ec28011c76634aafb33989d Materialize Lean import layers using BTreeMap and validate_schedule
fn layers(graph: &Graph) -> Result<Vec<Vec<String>>> {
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
            policy::validate_schedule(remaining.len(), ready.len()),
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

// verus-boundary ae5d449568f0f1a4787ac365dc9ac8964a982f548af300b3509fd918d6f4bb70 Read candidate-edges JSONL and resolve imported owner names via priority and accept_edge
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
            policy::priority(reverse, indirect),
            std::cmp::Reverse(names.len()),
            owner,
            dep,
            names,
        ));
    }
    sorted.sort();
    let mut rejected = Map::new();
    for (_, _, owner, dep, names) in sorted {
        if policy::accept_edge(reachable(&graph, &[&dep]).contains(&owner)) {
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

pub type Inventory = Map<(String, String), (String, String)>;
// verus-boundary ac52b981d5360409e4fa7922b4d9256b0e73c6ed24e5f022967bdb4a24e7ec9e Deserialize the kernel inventory stream by module and declaration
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
// verus-boundary 11c92456276c0bf9f0e1a0026f9b6680a04e61e17f7a90156a3cdb2060cb4b07 Look up string keys from the compiler inventory for eligible_interface
pub fn has(inv: &Inventory, owner: &str, names: &str) -> bool {
    names.split_whitespace().all(|n| {
        let status = inv.get(&(owner.into(), n.into())).map(|(s, _)| s.as_str());
        policy::eligible_interface(
            status.is_some(),
            status == Some("added"),
            status == Some("existing"),
        )
    })
}
// verus-boundary 0c4ff5c9c3bdfb898b0c428d2060f5931315ac5acccf17da38a699baa2e86071 Decode the modules.json adjacency list produced by Modules.lean
fn graph(product: &Path) -> Result<Graph> {
    let rows: Vec<(String, Set<String>)> =
        serde_json::from_value(read_json(&product.join("modules.json"))?)?;
    Ok(rows.into_iter().collect())
}
// verus-boundary 4d9b03ba2c33effb39e354a790fbf1ad83055271bcb34311915af1c3cafa23ee Drive Lake, compare emitted rejections and archive kernel audit output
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
    cmd!(
        "lake",
        "build",
        "omegaAudit",
        "+OmegaChecks.InitPort.Kernel",
        "+OmegaChecks.InitPort.GeneratedNative",
        "+OmegaChecks.InitPort.MacroMethodsNative"
    )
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
    helper(false, "Kernel")
        .arg("--prepare-quot")
        .arg(&seed)
        .run()?;
    let order = stage.join("candidate-order.json");
    let edges = stage.join("candidate-edges.jsonl");
    let distribute = || -> Result<Graph> {
        let mut modules = helper(false, "Modules");
        if order.is_file() {
            modules.arg("--order").arg(&order);
        }
        modules
            .arg(&transfer)
            .arg(&seed)
            .arg(&artifact)
            .args(roots)
            .run()?;
        graph(product)
    };
    loop {
        let exclusions = stage.join("exclusions.json");
        write_json(&exclusions, json!(omitted.iter().collect::<Vec<_>>()))?;
        helper(false, "Kernel")
            .arg(&seed)
            .arg(&transfer)
            .arg(product.join("inventory.jsonl"))
            .arg(exclusions)
            .args(roots)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .run()?;
        let mut modules = distribute()?;
        if !order.is_file() && layers(&modules).is_err() {
            write_json(&order, json!(cyclic_declarations(&edges)?.1))?;
            modules = distribute()?;
        }
        let new = if layers(&modules).is_err() {
            cyclic_declarations(&edges)?.0
        } else {
            let results = stage.join("selection.jsonl");
            run_reference("Select")
                .arg(&artifact)
                .arg(&seed)
                .arg(&transfer)
                .arg(&results)
                .args(modules.keys())
                .run()?;
            let selected = pairs(&results)?;
            if selected.is_empty() {
                break;
            }
            selected
        };
        ensure!(
            policy::may_retry(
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
    run_reference("DuplicateSites").arg(product).run()?;
    let graph = graph(product)?;
    let ordered = layers(&graph)?.into_iter().flatten().collect::<Vec<_>>();
    helper(false, "ExportAxioms")
        .arg(&artifact)
        .args(graph.keys())
        .run()?;
    let inv = inventory(product)?;
    native::compile(stage, product, &graph, &ordered, &inv)?;
    let mut audit = cmd!(".lake/build/bin/omegaAudit", "--exact-roots", &artifact);
    audit.command.envs(env);
    audit
        .args(graph.keys())
        .arg("--")
        .args(ordered)
        .log(&product.join("audit.txt"))?;
    let count = |status: &str| inv.values().filter(|(s, _)| s == status).count();
    println!(
        "{} translated declarations; {} source seed declarations",
        count("added"),
        count("existing")
    );
    Ok(())
}
// verus-boundary 35778de7545de1dca9a5318633fdac7eb48a9fa27533a4cdff6852f2549180d4 Read two-column JSONL rejection records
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
// verus-boundary 6257360dc9a2369e526a94c5c9214c1c07d197a6d00bedeabdba0233ab0a24a0 Translate nested Lake TOML values to Lean command-line arguments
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
// verus-boundary fec6b1774766d5fe6be063b53043c0495f68b2c776ede40d1c6de977f32082cb Schedule Lean compiler workers, compare fingerprints and run the downstream audit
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
    cmd!("lake", "build", "omegaAudit").run()?;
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

// verus-boundary 000a62b271ca192862af909322af22364271d0547d836db502fa69d9ab4e69cb Project hosted files and compile downstream Lean clients
pub fn hosted(product: &Path, consumer: String, exclude_empty: bool) -> Result<()> {
    let lib = product.join("lib");
    let view = product.join("hosted");
    omega_audit::make_view(&lib, &view)?;
    omega_audit::link_other_roots(&lib, &view)?;
    let inv = inventory(product)?;
    let mut probe = format!("import {consumer}\n");
    if has(&inv, "Init.Data.Nat.Bitwise.Basic", "Nat.xor") {
        probe.push_str("import OmegaInit.Data.Nat.Bitwise.Basic\nexample : Omega.Nat.xor 3 5 = 6 := rfl\nexample : Omega.Nat.xor 170141183460469241176420269455174533121 2722258935367507717151729825193436119053 = 2892400118827976939438684163170029797388 := rfl\n");
    }
    if matches!(consumer.as_str(), "OmegaMath" | "OmegaInit.Prelude") {
        probe.push_str("example {p q : Prop} (h : Omega.And p q) : p := Omega.And.left h\n");
    }
    cmd!("lean", "--stdin")
        .input(probe)
        .env("LEAN_PATH", &view)
        .run()?;
    let exists = |module: &str| view.join(format!("OmegaInit/{module}.olean")).is_file();
    for (client, run) in [
        ("Quotient", true),
        ("Coercion", exists("Coe")),
        (
            "FinBasic",
            has(
                &inv,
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
                .env("LEAN_PATH", &view)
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
            .env("LEAN_PATH", &view)
            .run()?;
    }
    Ok(())
}
