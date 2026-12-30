#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn importer_input(name: &str) -> (yes: bool)
    ensures yes == (name@ == "OmegaMath"@ || name@ == "OmegaChecks.Portable.Common"@),
{
    name == "OmegaMath" || name == "OmegaChecks.Portable.Common"
}

pub fn forward_selection(is_root: bool, command: bool, dependent: bool) -> (selected: bool)
    ensures selected == (is_root || command || dependent),
{
    is_root || command || dependent
}

pub fn ready_after_import(remaining: usize) -> (new_count: Option<usize>)
    ensures
        remaining == 0 ==> new_count is None,
        remaining > 0 ==> new_count == Some((remaining - 1) as usize),
{
    if remaining == 0 { None } else { Some(remaining - 1) }
}

pub fn required_missing(imported: bool, checked: bool) -> (reject: bool)
    ensures reject == (imported || checked),
{
    imported || checked
}

pub fn include_client(touched: bool, basis: bool, build: bool, check: bool, portable: bool) -> (include: bool)
    ensures include == (touched && !basis && !build && (!check || portable)),
{
    touched && !basis && !build && (!check || portable)
}

pub fn hosted(host: bool, has_omega: bool, mixed_only: bool, foundation: bool) -> (selected: bool)
    ensures selected == (!foundation && host && (!mixed_only || has_omega)),
{
    host && (!mixed_only || has_omega) && !foundation
}

pub fn initport_guide(path: &str) -> (is_guide: bool)
    ensures is_guide == (path@ == "src/OmegaChecks/InitPort/README.md"@
        || path@ == "src/OmegaChecks/InitPort/README.zh-CN.md"@),
{
    path == "src/OmegaChecks/InitPort/README.md"
        || path == "src/OmegaChecks/InitPort/README.zh-CN.md"
}

pub fn report_kind(shared: bool, ports: bool, consumers: bool) -> (kind: u8)
    ensures (kind == 2) == shared,
            (kind == 1) == (!shared && (ports || consumers)),
            (kind == 0) == (!shared && !ports && !consumers),
            kind <= 2,
{
    if shared { 2 } else if ports || consumers { 1 } else { 0 }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::collections::VecDeque;

#[cfg(not(verus_keep_ghost))]
pub const STRICT: &[&str] = &[
    "strict/OmegaInit.lean",
    "strict/OmegaInit/*.lean",
    "strict/OmegaMathlib.lean",
    "strict/OmegaMathlib/*.lean",
];
#[cfg(not(verus_keep_ghost))]
pub const LIBRARY: &[&str] = &[
    "src/OmegaMath.lean",
    "src/OmegaMath/*.lean",
    "src/OmegaChecks.lean",
    "src/OmegaChecks/*.lean",
    "src/OmegaBuild.lean",
    "src/OmegaBuild/*.lean",
];
#[cfg(not(verus_keep_ghost))]
pub const OFFICIAL: &[&str] = &[
    "src/OmegaInit.lean",
    "src/OmegaInit/*.lean",
    "checks/mathlib/src/OmegaMathlib.lean",
    "checks/mathlib/src/OmegaMathlib/*.lean",
];
#[cfg(not(verus_keep_ghost))]
const PRODUCT: &[&str] = &["src/OmegaMathlib.lean", "src/OmegaMathlib/*.lean"];
#[cfg(not(verus_keep_ghost))]
pub const WITNESS: &str = "checks/mathlib/ProductCorrespondence.lean";
#[cfg(not(verus_keep_ghost))]
pub const FIB: &str = "OmegaMathlib.Data.Nat.Fib.Basic";
#[cfg(not(verus_keep_ghost))]
pub const CERT: &str = "OmegaChecks.Interface.Equations";
#[cfg(not(verus_keep_ghost))]
pub const IMPORTER: [&str; 2] = ["OmegaMath", "OmegaChecks.Portable.Common"];
#[cfg(not(verus_keep_ghost))]
const AUDIT: &str = "OmegaChecks.Audit";
#[cfg(not(verus_keep_ghost))]
const CHECKS: [&str; 6] = [
    AUDIT,
    CERT,
    "OmegaChecks.Portable.Exports",
    "OmegaChecks.Portable.ArtifactHashes",
    "OmegaBuild.Commands",
    "OmegaBuild.Plan",
];
#[cfg(not(verus_keep_ghost))]
pub const RULES: [&str; 7] = [
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "checks/mathlib/lakefile.toml",
    "checks/mathlib/lake-manifest.json",
    "tools/audit/Cargo.toml",
    "tools/audit/Cargo.lock",
];

#[cfg(not(verus_keep_ghost))]
// verus-boundary 12db5835d144402ebc963b76dc619f75ae5e702acc1dc808753c72c9f1e4e8f2 Read tracked and unignored source files via Git and request Lean dependency metadata.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary ab0caee2be2b7f99a02138c1c396365c6a8b443c269b8be87c50bbce63119977 Decode Lean dependency JSON with one row per source in request order.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6d52dd883ad840903c05614bf26803fc0caee35dcd2709c2c2efc1af74a1b80 Convert named Lean import edges into a dependency-ordered module list and diagnose cycles.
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
            *count = ready_after_import(*count).context("invalid import count")?;
            if *count == 0 {
                ready.push_back(dep.clone())
            }
        }
        result.push(name);
    }
    ensure!(result.len() == seen.len(), "cyclic module graph");
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e6191ea9729079cb411466803251bbe650f17d9dfaf620188a1fd09cf38143fd Convert the Lean import map to minimal explicit Lake build targets by set difference.
pub fn terminal(graph: &Graph, names: &Set) -> Names {
    let imported: Set = names
        .iter()
        .flat_map(|n| graph[n].iter().cloned())
        .collect();
    names.difference(&imported).cloned().collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 38607ab0ec4cb1a212e9c2c2987775dc772495f21bf57dd1dd757be958de87d0 Traverse compiler imports and collect the verified client selection into a sorted set.
pub fn consumers(graph: &Graph) -> Result<Set> {
    let mut touched = Set::new();
    for n in closure(graph, &graph.keys().cloned().collect::<Names>())? {
        if forward_selection(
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
            include_client(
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2aa769f484361bec0f97342c0a6a479b3081cb6359adbc675eaf9128acc4dc82 Resolve external Lean dependencies and record selected hosted roots.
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
        if hosted(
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6a500699fe0b99dc2a8072def5f935b606fbc4ff6af437f9840e71ced261684a Parse tracked Lean source paths into module identifiers.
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

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
impl Scope {
    // verus-boundary b53e30d1b3d8b66c7484583aa6f182ea52532c501c9fd18caf84a5b9456346ee Inspect the scope manifest library array for a verified importer input.
    pub fn importer_affected(&self) -> bool {
        self.library.iter().any(|n| importer_input(n))
    }
    // verus-boundary e3f71757b37e4f7ce236291d9ab7a05c32216e32816b9dab99d3e92e564e2c36 Assemble and sort the module list required by the CI cache API.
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
    // verus-boundary 2bdf56ed4cfd7d0a694addd0b603c402593c161eedb9536f1ae840d9952efd1c Translate the verified report kind into a CI artifact path.
    pub fn report(&self) -> Option<&'static str> {
        match report_kind(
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8be3b78e1d67e4debf442070449f8c244a9d8566e87f026070ba6956a4fc0e9 Merge the three compiler import maps and serialize affected modules into the CI scope.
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
            !required_missing(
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary e5788590b93fd0b9c51fd4efb77e2af9979d38506bc46880d5b89113cb4101b6 Read the NUL-delimited CI change manifest and obtain the three import graphs.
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
        if initport_guide(file) {
            continue;
        }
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
