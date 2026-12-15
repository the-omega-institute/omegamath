use super::*;
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;

pub const STRICT: &[&str] = &[
    "strict/OmegaInit.lean",
    "strict/OmegaInit/*.lean",
    "strict/OmegaMathlib.lean",
    "strict/OmegaMathlib/*.lean",
];
pub const LIBRARY: &[&str] = &[
    "src/OmegaMath.lean",
    "src/OmegaMath/*.lean",
    "src/OmegaChecks.lean",
    "src/OmegaChecks/*.lean",
    "src/OmegaBuild.lean",
    "src/OmegaBuild/*.lean",
];
pub const OFFICIAL: &[&str] = &[
    "src/OmegaInit.lean",
    "src/OmegaInit/*.lean",
    "checks/mathlib/src/OmegaMathlib.lean",
    "checks/mathlib/src/OmegaMathlib/*.lean",
];
const PRODUCT: &[&str] = &["src/OmegaMathlib.lean", "src/OmegaMathlib/*.lean"];
pub const WITNESS: &str = "checks/mathlib/ProductCorrespondence.lean";
pub const FIB: &str = "OmegaMathlib.Data.Nat.Fib.Basic";
pub const CERT: &str = "OmegaChecks.Interface.Equations";
pub const IMPORTER: [&str; 2] = ["OmegaMath", "OmegaChecks.Portable.Common"];
const AUDIT: &str = "OmegaChecks.Audit";
const CHECKS: [&str; 6] = [
    AUDIT,
    CERT,
    "OmegaChecks.Portable.Exports",
    "OmegaChecks.Portable.ArtifactHashes",
    "OmegaBuild.Commands",
    "OmegaBuild.Plan",
];
pub const RULES: [&str; 7] = [
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "checks/mathlib/lakefile.toml",
    "checks/mathlib/lake-manifest.json",
    "tools/audit/Cargo.toml",
    "tools/audit/Cargo.lock",
];

// verus-boundary 45b1b09296a9875756a4f4aa440a237a395ede7d8f393546a06f898087dcf577 Read tracked and unignored source files via Git and request Lean dependency metadata.
pub fn import_graph(lean: &str, patterns: &[&str]) -> Result<(Sources, Graph)> {
    let mut command = args!["git", "ls-files", "-co", "--exclude-standard", "-z", "--"];
    command.extend(patterns.iter().map(|s| s.to_string()));
    let mut sources = Sources::new();
    for file in output(&command, None, None)?.split_terminator('\0') {
        if path(file).is_file() {
            let name = file
                .trim_start_matches("checks/mathlib/")
                .trim_start_matches("src/")
                .trim_start_matches("strict/")
                .trim_end_matches(".lean")
                .replace('/', ".");
            sources.insert(name, path(file));
        }
    }
    let graph = parse_graph(lean, &sources)?;
    Ok((sources, graph))
}

// verus-boundary 204d164478d7366686e586c918a2b2ce874d7feb734ce8af6fd62990425e2bbb Decode Lean dependency JSON with one row per source in request order.
pub fn parse_graph(lean: &str, sources: &Sources) -> Result<Graph> {
    if sources.is_empty() {
        return Ok(Graph::new());
    }
    let stdin = sources
        .values()
        .map(|p| format!("{}\n", p.display()))
        .collect::<String>();
    let raw = output(&argv![lean, "--deps-json", "--stdin"], None, Some(&stdin))?;
    let data: serde_json::Value = serde_json::from_str(&raw)?;
    let rows = data["imports"].as_array().context("missing imports")?;
    ensure!(
        rows.len() == sources.len(),
        "Lean import row count mismatch"
    );
    sources
        .keys()
        .zip(rows)
        .map(|(name, row)| {
            ensure!(
                row["errors"].as_array().is_some_and(Vec::is_empty),
                "{name}: {}",
                row["errors"]
            );
            let deps = row["result"]["imports"]
                .as_array()
                .context("missing module imports")?;
            Ok((
                name.clone(),
                deps.iter()
                    .map(|d| Ok(d["module"].as_str().context("missing module")?.to_owned()))
                    .collect::<Result<_>>()?,
            ))
        })
        .collect()
}

// verus-boundary 295e3d1549e3cc0c333ca7e4bb686ac95eb01a41fa828e511e39bd06410ca425 Convert named Lean import edges into a dependency-ordered module list and diagnose cycles.
pub fn closure(graph: &Graph, roots: &[String]) -> Result<Names> {
    let mut pending = roots.to_vec();
    let mut seen = Set::new();
    while let Some(name) = pending.pop() {
        if seen.insert(name.clone()) {
            pending.extend(
                graph
                    .get(&name)
                    .with_context(|| format!("unknown Omega module {name}"))?
                    .iter()
                    .filter(|n| graph.contains_key(*n))
                    .cloned(),
            );
        }
    }
    let mut incoming = Map::new();
    let mut reverse = Graph::new();
    let mut ready = VecDeque::new();
    for name in &seen {
        let deps = &graph[name];
        let count = deps.intersection(&seen).count();
        incoming.insert(name.clone(), count);
        if count == 0 {
            ready.push_back(name.clone())
        }
        for dep in deps.intersection(&seen) {
            reverse.entry(dep.clone()).or_default().insert(name.clone());
        }
    }
    let mut result = Names::new();
    while let Some(name) = ready.pop_front() {
        for dep in reverse.get(&name).into_iter().flatten() {
            let count = incoming.get_mut(dep).unwrap();
            *count = policy::ready_after_import(*count).context("invalid import count")?;
            if *count == 0 {
                ready.push_back(dep.clone())
            }
        }
        result.push(name);
    }
    ensure!(result.len() == seen.len(), "cyclic module graph");
    Ok(result)
}

// verus-boundary 12fa2e6bf3e13ab1e5801b14abdcfa3de42ebafe1fc4960a19d3e443e481541c Convert the Lean import map to minimal explicit Lake build targets by set difference.
pub fn terminal(graph: &Graph, names: &Set) -> Names {
    let imported: Set = names
        .iter()
        .flat_map(|n| graph[n].iter().cloned())
        .collect();
    names.difference(&imported).cloned().collect()
}

// verus-boundary 1f9a3cfd4b7fb479ea17f71300e55eeca79e047e3ddc4d01e8ccd92a88c75615 Traverse compiler imports and collect the verified client selection into a sorted set.
pub fn consumers(graph: &Graph) -> Result<Set> {
    let mut touched = Set::new();
    for n in closure(graph, &graph.keys().cloned().collect::<Names>())? {
        if policy::forward_selection(
            foundation(&n),
            n == "OmegaBuild.Commands",
            !graph[&n].is_disjoint(&touched),
        ) {
            touched.insert(n);
        }
    }
    Ok(graph
        .keys()
        .filter(|n| {
            policy::include_client(
                touched.contains(*n),
                basis(n),
                root(n) == "OmegaBuild",
                root(n) == "OmegaChecks",
                n.starts_with("OmegaChecks.Portable."),
            )
        })
        .cloned()
        .collect())
}

// verus-boundary 2ee21f33967cc98f5bc82bfd0ca1e399123b93062201d24255d6ffe3582db19c Resolve external Lean dependencies and record selected hosted roots.
pub fn hosts(graph: &Graph, roots: &[String], mixed_only: bool) -> Result<Set> {
    let (mut omega, mut host, mut selected) = (Set::new(), Set::new(), Set::new());
    for n in closure(graph, roots)? {
        let deps = &graph[&n];
        if root(&n) == "OmegaInit" || !deps.is_disjoint(&omega) {
            omega.insert(n.clone());
        }
        if !deps.is_disjoint(&host) || deps.iter().any(|d| !graph.contains_key(d)) {
            host.insert(n.clone());
        }
        if policy::hosted(
            host.contains(&n),
            omega.contains(&n),
            mixed_only,
            foundation(&n),
        ) {
            selected.insert(n);
        }
    }
    Ok(selected)
}

// verus-boundary 180e07e233877b630c2cd97b9e67e629f3f81c16c62ed0e15c67f13bb32397e9 Parse tracked Lean source paths into module identifiers.
pub fn module_path(file: &str) -> Option<String> {
    let file = file.strip_suffix(".lean")?;
    let (base, name) = file.split_once('/')?;
    let n = name.trim_start_matches("mathlib/src/").replace('/', ".");
    match base {
        "src" if foundation(&n) || matches!(root(&n), "OmegaChecks" | "OmegaBuild") => Some(n),
        "strict" if basis(&n) => Some(n),
        "checks" if name.starts_with("mathlib/src/") && root(&n) == "OmegaMathlib" => Some(n),
        _ => None,
    }
}

#[derive(Debug, Serialize, Deserialize, Default)]
pub struct Scope {
    pub shared: Names,
    pub library: Names,
    pub basis: Names,
    pub consumers: Names,
    pub common: Names,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub product: bool,
}

impl Scope {
    // verus-boundary 1c8421aef49153ccd314c5bfe65fa36dc2cfc8799f1a7500bef1fc1f7a1dec5a Inspect the scope manifest library array for a verified importer input.
    pub fn importer_affected(&self) -> bool {
        self.library.iter().any(|n| policy::importer_input(n))
    }
    // verus-boundary eb9ee07d3ce1f66fae81a7045bdfaf60b22ddd71ce93e2841c18b9cee5983905 Assemble and sort the module list required by the CI cache API.
    pub fn cache_targets(&self) -> Set {
        let mut roots: Set = self
            .library
            .iter()
            .chain(&self.basis)
            .chain(&self.consumers)
            .chain(&self.common)
            .cloned()
            .collect();
        if self.importer_affected() {
            roots.extend(IMPORTER.map(String::from));
        }
        if self.product {
            roots.insert("OmegaMathlib".into());
        }
        if !roots.is_empty() {
            roots.extend([AUDIT.to_string(), CERT.to_string()]);
        }
        roots
    }
    // verus-boundary 3c210228f02fa33a6b3e159d926c44d8ce165e533dd44a007ebcc1834bc0e3bd Translate the verified report kind into a CI artifact path.
    pub fn report(&self) -> Option<&'static str> {
        match policy::report_kind(
            !self.shared.is_empty(),
            !self.basis.is_empty(),
            !self.consumers.is_empty(),
        ) {
            2 => Some(".lake/build/omega-checks/official-axioms.json"),
            1 => Some(".lake/build/omega-checks/selected-official-axioms.json"),
            _ => None,
        }
    }
}

// verus-boundary 1ac5a10ffcdd2b2847a2aa2f15b1f4cecd89d35bb16c0959906cdafec1fc6a82 Merge the three compiler import maps and serialize affected modules into the CI scope.
pub fn plan(
    g: &Graph,
    official: &Graph,
    product: &Graph,
    changed: Set,
    missing: Set,
    mut shared: Set,
) -> Result<Scope> {
    let mut reverse = Graph::new();
    for (n, deps) in g.iter().chain(official).chain(product) {
        for d in deps {
            reverse.entry(d.clone()).or_default().insert(n.clone());
        }
    }
    for n in &missing {
        ensure!(
            !policy::required_missing(
                reverse.contains_key(n),
                CHECKS.contains(&n.as_str()) || IMPORTER.contains(&n.as_str()) || n == FIB
            ),
            "missing changed Omega input still required by an import or check: {n}"
        );
    }
    let strict: Set = g.keys().filter(|n| basis(n)).cloned().collect();
    let other: Set = official.keys().cloned().collect();
    ensure!(
        strict == other,
        "standard and strict module trees differ: {:?}",
        strict.symmetric_difference(&other)
    );
    let checks = CHECKS
        .iter()
        .filter(|n| g.contains_key(**n))
        .map(|n| n.to_string())
        .collect::<Names>();
    shared.extend(
        closure(g, &checks)?
            .into_iter()
            .filter(|n| changed.contains(n)),
    );
    let mut affected = if shared.is_empty() {
        changed
    } else {
        g.keys().cloned().collect()
    };
    let mut queue: Names = affected.iter().cloned().collect();
    while let Some(n) = queue.pop() {
        for importer in reverse.get(&n).into_iter().flatten() {
            if affected.insert(importer.clone()) {
                queue.push(importer.clone());
            }
        }
    }
    affected.retain(|n| g.contains_key(n));
    let clients = consumers(g)?;
    Ok(Scope {
        shared: shared.into_iter().collect(),
        library: affected
            .iter()
            .filter(|n| foundation(n) || root(n) == "OmegaChecks")
            .cloned()
            .collect(),
        basis: strict.intersection(&affected).cloned().collect(),
        consumers: clients.intersection(&affected).cloned().collect(),
        common: affected
            .iter()
            .filter(|n| {
                strict.contains(*n)
                    || clients.contains(*n) && n.starts_with("OmegaChecks.Portable.")
            })
            .cloned()
            .collect(),
        product: false,
    })
}

// verus-boundary fb8ef14480108849655e2cc172f7597374e53de26d1207921cfa8d6c37838d4c Read the NUL-delimited CI change manifest and obtain the three import graphs.
pub fn discover(changed: &Path) -> Result<Scope> {
    let raw = fs::read_to_string(changed)?;
    ensure!(
        raw.is_empty() || raw.ends_with('\0'),
        "invalid NUL-separated changed paths: {}",
        changed.display()
    );
    let (mut names, mut missing, mut shared) = (Set::new(), Set::new(), Set::new());
    let mut product = false;
    for file in raw.split_terminator('\0') {
        if let Some(name) = module_path(file) {
            if !path(file).is_file() {
                missing.insert(name.clone());
            }
            names.insert(name);
        }
        if RULES.contains(&file)
            || file == "src/OmegaChecks/InitCompiler.lean"
            || [
                "src/OmegaChecks/InitCompiler/",
                "src/OmegaChecks/InitPort/",
                "strict/OmegaChecks/InitPort/",
                "tools/audit/",
                "tools/initport/",
            ]
            .iter()
            .any(|prefix| file.starts_with(prefix))
        {
            shared.insert(file.to_owned());
        }
        product |= file == WITNESS;
    }
    if names.is_empty() && shared.is_empty() && !product {
        return Ok(Scope::default());
    }
    let (_, g) = import_graph("lean", &[STRICT, LIBRARY].concat())?;
    let (_, official) = import_graph("lean", OFFICIAL)?;
    let (_, prod) = import_graph("lean", PRODUCT)?;
    let mut scope = plan(&g, &official, &prod, names, missing, shared)?;
    scope.product = product;
    Ok(scope)
}
