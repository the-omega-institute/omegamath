use super::*;
use scope::{closure, terminal};
use serde::Deserialize;
use toml::Value;

pub const BUILD: &str = ".lake/build/omega-strict";
pub const COMMON: &str = ".lake/omega-common-src";
pub const MATHLIB: &str = "checks/mathlib";
pub const AUDIT: &str = "checks/mathlib/.lake/build/bin/omegaAudit";

// verus-boundary a146067c2f7958486be05daca6fe1fc2ca63b69625306186da02c9d940be196c Hash toolchain headers and build the byte-array object using leanc.
fn seed() -> Result<PathBuf> {
    let source = path("src/OmegaChecks/InitPort/byte_seed.c");
    let prefix = PathBuf::from(output(&argv!["lean", "--print-prefix"], None, None)?.trim());
    let mut hash = Sha256::new();
    hash.update(text(&prefix));
    for p in [
        &source,
        &source.with_file_name("strict_byte_array.h"),
        &source.with_file_name("strict_nat.h"),
        &prefix.join("include/lean/lean.h"),
        &path("lean-toolchain"),
    ] {
        hash.update(bytes(p)?);
    }
    let dir = path(BUILD).join("native");
    fs::create_dir_all(&dir)?;
    let object = dir.join(format!("byte_seed-{:x}.o", hash.finalize()));
    if !object.is_file() {
        let temp = tempfile::tempdir_in(dir)?;
        let staged = temp.path().join("byte_seed.o");
        run(
            &argv![
                "leanc",
                "-fPIC",
                "-DLEAN_EXPORTING",
                "-c",
                source,
                "-o",
                &staged
            ],
            None,
        )?;
        fs::rename(staged, &object)?;
    }
    Ok(object)
}

// verus-boundary c786195e4f4246f755d94369c0e07a1bb552717f052b54625b7d1c484fd714ed Read and parse Lake TOML files.
pub fn config(file: &Path) -> Result<Value> {
    Ok(toml::from_str(&fs::read_to_string(file)?)?)
}
// verus-boundary 360705446547ee48fb9f0488c45504a762f44a6c04efc2ad12650879438f4047 Decode a required string from a Lake target table.
fn field<'a>(v: &'a Value, key: &str) -> Result<&'a str> {
    v.get(key)
        .and_then(Value::as_str)
        .with_context(|| format!("missing {key}"))
}
// verus-boundary 62be5e4f56b2aa963a154972641d2756bab31934538a357106dfe29718d9976a Decode the default target list in the Lake TOML format.
fn list(v: &Value, key: &str) -> Result<Names> {
    Ok(v.get(key)
        .context("missing Lake list")?
        .clone()
        .try_into()?)
}

// verus-boundary 68b4a4dbdc7fb150ea2c8f4f7b88fd170d96871dd2207185a59a32ae8c25181c Transform the pinned Lake descriptor and resolve absolute source directories.
pub fn overlay(source: Option<&Path>, build: &Path) -> Result<Value> {
    let reference = path(MATHLIB);
    let mut v = config(&reference.join("lakefile.toml"))?;
    let table = v.as_table_mut().context("expected package table")?;
    table.insert(
        "name".into(),
        config(&path("lakefile.toml"))?["name"].clone(),
    );
    table.insert("buildDir".into(), Value::String(text(build)));
    table.insert("preferReleaseBuild".into(), false.into());
    let strict = source == Some(path("strict").as_path());
    if strict {
        let mut links = table.remove("moreLinkArgs").unwrap_or(Value::Array(vec![]));
        links
            .as_array_mut()
            .context("moreLinkArgs")?
            .push(text(seed()?).into());
        table.insert("moreLinkArgs".into(), links);
    }
    let mut roots = Set::new();
    for key in ["lean_lib", "lean_exe"] {
        for item in table
            .get_mut(key)
            .and_then(Value::as_array_mut)
            .context("expected targets")?
        {
            let n = field(item, "name")?.to_string();
            let original = reference.join(field(item, "srcDir")?).canonicalize()?;
            let mut dir = original.clone();
            if key == "lean_lib" && matches!(n.as_str(), "OmegaInit" | "OmegaMathlib") {
                roots.insert(n.clone());
                if let Some(s) = source {
                    dir = s.to_path_buf()
                }
            }
            let target = item.as_table_mut().context("invalid target")?;
            target.insert("srcDir".into(), text(dir).into());
            if strict && n == "OmegaInit" {
                target.insert(
                    "needs".into(),
                    Value::try_from([
                        "OmegaChecks.InitCompiler:shared",
                        "+OmegaChecks.InitPort.Alternatives:olean",
                    ])?,
                );
                target.insert(
                    "plugins".into(),
                    Value::try_from(["OmegaChecks.InitCompiler:shared"])?,
                );
            }
        }
    }
    ensure!(roots.len() == 2, "missing strict foundation library");
    Ok(v)
}

// verus-boundary 98b78d0df3e3bafa7fd5687b1f90b17fd471110d743bbcbb8635594628d57378 Round-trip the generated Lake TOML and atomically replace the descriptor.
fn save(label: &str, config: &Value) -> Result<PathBuf> {
    let file = path(format!(".lake/omega-{label}.toml"));
    let source = toml::to_string(config)?;
    ensure!(
        toml::from_str::<Value>(&source)? == *config,
        "unexpected {label} Lake configuration"
    );
    if fs::read_to_string(&file).ok().as_ref() != Some(&source) {
        write_atomic(&file, source.as_bytes())?;
    }
    Ok(file)
}

// verus-boundary ee36fa65edee40224a9548f386cbea036983653e9e357cfdae3796d330394ae5 Write the strict kernel Lake descriptor.
pub fn isolated() -> Result<PathBuf> {
    save("isolated", &overlay(Some(&path("strict")), &path(BUILD))?)
}
// verus-boundary 70aa3999a9a91fa1f9a1f7fbb99e04f839cf793d9406728df925ce75ec6e7753 Bind the hosted filesystem projection to the strict descriptor.
pub fn strict() -> Result<PathBuf> {
    let mut config = overlay(Some(&path("strict")), &path(BUILD))?;
    let view = hosted::cached_view(&path(BUILD).join("lib/lean"))?;
    config
        .as_table_mut()
        .unwrap()
        .insert("leanLibDir".into(), text(view).into());
    save("strict", &config)
}

// verus-boundary 30ef2c7c811864e1002ed1e60acd543a0c0852b9968e02edb00a66ae78362693 Encode the external prebuilt foundation and its trace key in Lake TOML.
fn hosted_config(mut config: Value, key: &str) -> Result<PathBuf> {
    config["lean_lib"]
        .as_array_mut()
        .context("invalid libraries")?
        .retain(|lib| {
            !matches!(
                lib["name"].as_str(),
                Some("OmegaInit" | "OmegaMathlib" | "OmegaMath")
            )
        });
    config.as_table_mut().unwrap().insert(
        "moreLeanArgs".into(),
        Value::try_from([format!("-Dweak.omegaHostedBasis={key}")])?,
    );
    save(
        &format!("hosted-{}", sha(toml::to_string(&config)?)),
        &config,
    )
}

// verus-boundary c3fe0b34f3cbb1661f2ade97a64ef48833b18782f98e7b347c495b34a6caefbb Resolve the overlay, Lake command line and artifact directory for a backend.
pub fn layout(
    is_strict: bool,
    common: bool,
    hosted: Option<(&Path, &str)>,
) -> Result<(Names, PathBuf)> {
    let (file, lib) = if let Some((view, key)) = hosted {
        let mut config = overlay(
            Some(&path("strict")),
            &view.parent().unwrap().join("witness-build"),
        )?;
        config
            .as_table_mut()
            .unwrap()
            .insert("leanLibDir".into(), text(view).into());
        (hosted_config(config, key)?, view.to_path_buf())
    } else if common {
        let build = path(".lake/build/omega-common");
        (
            save("common", &overlay(Some(&path(COMMON)), &build)?)?,
            build.join("lib/lean"),
        )
    } else if is_strict {
        (isolated()?, path(BUILD).join("lib/lean"))
    } else {
        let build = path(MATHLIB).join(".lake/build");
        (
            save("reference", &overlay(None, &build)?)?,
            build.join("lib/lean"),
        )
    };
    Ok((mathlib(&argv!["-f", file]), lib))
}

#[derive(Deserialize, Default, Debug)]
pub struct Plan {
    #[serde(rename = "mathlibOnly")]
    pub skipped: Map<String, Names>,
    pub declarations: Vec<serde_json::Value>,
}

// verus-boundary 01aa5d9c1f9d7844d482d089214bcc9ca96785b2bf3a77759cf42d49f3fbece0 Run the official Lean planner and deserialize its module chains and declarations.
pub fn backend_plan(search: &str, names: &[String], env: Option<&Environment>) -> Result<Plan> {
    if names.is_empty() {
        return Ok(Plan::default());
    }
    let cwd = path(MATHLIB);
    let build = mathlib(&argv!["build", "omegaBackendPlan"]);
    checked(&build, invoke(&cwd, &build, env, None, false)?)?;
    let mut command = args![cwd.join(".lake/build/bin/omegaBackendPlan"), search];
    command.extend_from_slice(names);
    let raw = checked(&command, invoke(&cwd, &command, env, None, true)?)?;
    let plan: Plan = serde_json::from_str(&raw)?;
    for (name, chain) in &plan.skipped {
        if !policy::skip_allowed(
            names.contains(name),
            chain.first() == Some(name),
            basis(name),
        ) {
            ensure!(
                !basis(name),
                "strict foundation cannot opt out of verification: {name}"
            );
            bail!("invalid backend restriction for {name}: {chain:?}");
        }
        println!(
            "Strict build skipped: {} (compile_only_with_mathlib)",
            chain.join(" -> ")
        );
    }
    Ok(plan)
}

// verus-boundary 9c3dd0c2d63c22cff6fb80987f882ed8cb1bb77ab97ca5f27685347dff27b281 Build marker-reachable targets and read restrictions from exact official artifacts.
pub fn library_mathlib_only(graph: &Graph, targets: &[String]) -> Result<Set> {
    let mut reachable = Set::from(["OmegaBuild.Commands".into()]);
    let mut candidates = Names::new();
    for n in closure(graph, targets)? {
        if !graph[&n].is_disjoint(&reachable) {
            reachable.insert(n.clone());
            if root(&n) != "OmegaBuild" {
                candidates.push(n)
            }
        }
    }
    if candidates.is_empty() {
        return Ok(Set::new());
    }
    let roots = terminal(graph, &candidates.iter().cloned().collect());
    run(&mathlib(&build_args(&roots)), None)?;
    Ok(
        backend_plan(&audit_environment()?["LEAN_PATH"], &candidates, None)?
            .skipped
            .into_keys()
            .collect(),
    )
}

// verus-boundary e0b5079f10594817c4c3c4b0480812ec93c0bb17fa9083d6204832cf7aecb486 Encode exact module names in Lake target syntax.
pub fn build_args(names: &[String]) -> Names {
    let mut args = args!["build"];
    args.extend(names.iter().map(|n| format!("+{n}")));
    args
}

// verus-boundary 677f036ae4aeb6b939091fc5d6d259868f6d343a9859950e07082e2f4ccb10fa Pass explicit module targets to the Lake profile scheduler.
pub fn build(graph: &Graph, names: &[String]) -> Result<()> {
    let targets = names
        .iter()
        .map(|n| (format!("+{n}"), Set::from([n.clone()])))
        .collect::<Map<_, _>>();
    profiles(graph, &targets, &[], None)
}

// verus-boundary aed058b6ad545367bd102c8761c4c06f3381cdce7a7e1720428752395a912eb1 Invoke Lake and propagate normal or signalled exit status.
fn profile(file: &Path, args: &[String]) -> Result<()> {
    let mut command = mathlib(&argv!["-f", file, "build"]);
    command.extend_from_slice(args);
    println!("Running {}", command.join(" "));
    run(&command, None)
}

// verus-boundary 8a9876c951998fb0f52cf6af9cb64c943e0db18d7e5c781e8d86a0de99d4a233 Schedule isolated and hosted Lake processes against fingerprinted projections.
fn profiles(
    g: &Graph,
    selections: &Map<String, Set>,
    options: &[String],
    original: Option<&[String]>,
) -> Result<()> {
    let requested: Set = selections
        .values()
        .flatten()
        .filter(|n| g.contains_key(*n))
        .cloned()
        .collect();
    let mixed = scope::hosts(g, &requested.iter().cloned().collect::<Names>(), true)?;
    let file = isolated()?;
    let mut independent = options.to_vec();
    let mut witnesses = options.to_vec();
    for (target, names) in selections {
        if names.is_disjoint(&mixed) {
            independent.push(target.clone())
        } else {
            witnesses.push(target.clone())
        }
    }
    if requested.is_disjoint(&mixed) {
        return profile(&file, original.unwrap_or(&independent));
    }
    let roots = requested.intersection(&mixed).cloned().collect::<Names>();
    let required = closure(g, &roots)?
        .into_iter()
        .filter(|n| foundation(n))
        .collect();
    independent.extend(terminal(g, &required).iter().map(|n| format!("+{n}")));
    if independent.len() > options.len() {
        profile(&file, &independent)?
    }
    let base = path(BUILD).join("lib/lean");
    let key = hosted::fingerprint(&base, &hosted::foundation_files(&base)?)?;
    profile(&hosted_config(config(&strict()?)?, &key)?, &witnesses)
}

// verus-boundary 53baad06a0b216aa006127c29ade5cc83e96125dca377ffe7515698b7d400958 Parse and forward Lake command-line options with the selected descriptor.
pub fn strict_lake(args: Names) -> Result<()> {
    if let Some(index) = args.iter().position(|arg| arg == "build")
        && !args
            .iter()
            .any(|arg| matches!(arg.as_str(), "-h" | "--help"))
        && args[..index].iter().all(|arg| arg.starts_with('-'))
    {
        strict_build([&args[..index], &args[index + 1..]].concat())?;
        strict()?;
        return Ok(());
    }
    let file = if args.contains(&"env".into()) {
        strict()?
    } else {
        isolated()?
    };
    let mut a = mathlib(&argv!["-f", file]);
    a.extend(args);
    run(&a, None)
}

// verus-boundary 2eb68ee687991c1badfa11bb3e5a38ac5d1719aee0f7ec0ba295c17d32969139 Query Lake facets and module owners before scheduling eligible roots.
fn strict_build(args: Names) -> Result<()> {
    let file = isolated()?;
    let cfg = config(&file)?;
    let package = field(&cfg, "name")?;
    let mut selected = Map::new();
    let mut options = Names::new();
    let rooted = |arg: &str| {
        if arg.split(':').next().unwrap().ends_with(".lean") {
            text(path(arg))
        } else {
            arg.to_owned()
        }
    };
    let mut remaining = args.iter();
    while let Some(arg) = remaining.next() {
        if arg.starts_with('-') {
            options.push(arg.clone());
            if matches!(arg.as_str(), "-o" | "--package" | "-K") {
                let Some(v) = remaining.next() else {
                    return profile(&file, &args);
                };
                options.push(v.clone())
            }
        } else {
            selected.insert(rooted(arg), Set::new());
        }
    }
    let shorthand = args![
        "@",
        "@/",
        package,
        format!("@{package}"),
        format!("@{package}/")
    ];
    let mut default = selected.is_empty();
    selected.retain(|name, _| {
        if shorthand.contains(name) {
            default = true;
            false
        } else {
            true
        }
    });
    if default {
        for n in list(&cfg, "defaultTargets")? {
            selected.insert(n, Set::new());
        }
    }
    for (target, names) in &mut selected {
        let base = target.split(':').next().unwrap();
        let name = base.rsplit('/').next().unwrap();
        if cfg["lean_lib"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["name"].as_str() == Some(name))
        {
            *names = serde_json::from_str(&output(
                &mathlib(&argv![
                    "-f",
                    &file,
                    "--json",
                    "query",
                    format!("{base}:modules")
                ]),
                None,
                None,
            )?)?;
        } else if let Some(exe) = cfg["lean_exe"]
            .as_array()
            .unwrap()
            .iter()
            .find(|t| t["name"].as_str() == Some(name))
        {
            names.insert(field(exe, "root")?.to_string());
        } else {
            let cmd = mathlib(&argv!["-f", &file, "query", format!("{base}:lean")]);
            let q = invoke(checkout(), &cmd, None, None, true)?;
            if q.status.success()
                && let Ok(source) = path(String::from_utf8(q.stdout)?.trim()).canonicalize()
                && let Ok(file) = source.strip_prefix(checkout())
                && let Some(n) = scope::module_path(&text(file))
            {
                names.insert(n);
            }
        }
    }
    let (_, g) = import_graph("lean", &[scope::STRICT, scope::LIBRARY].concat())?;
    let all = selected
        .values()
        .flatten()
        .filter(|n| g.contains_key(*n))
        .cloned()
        .collect::<Names>();
    let skipped = library_mathlib_only(&g, &all)?;
    if skipped.is_empty() {
        let original = args.iter().map(|a| rooted(a)).collect::<Names>();
        return profiles(&g, &selected, &options, Some(&original));
    }
    let mut eligible = Set::new();
    let mut facets = Names::new();
    let mut chosen = Map::new();
    for (target, names) in selected {
        if names.is_disjoint(&skipped) {
            chosen.insert(target, names);
            continue;
        }
        if target.contains(':') {
            facets.push(target)
        }
        let local = names
            .into_iter()
            .filter(|n| g.contains_key(n))
            .collect::<Names>();
        eligible.extend(
            closure(&g, &local)?
                .into_iter()
                .filter(|n| policy::strict_target(root(n) == "OmegaBuild", skipped.contains(n))),
        );
    }
    if !facets.is_empty() {
        let reference = config(&path(MATHLIB).join("lakefile.toml"))?;
        let prefix = format!("@{package}/");
        let alias = format!("@{}/", field(&reference, "name")?);
        let mut cmd = mathlib(&argv!["--no-build", "build"]);
        cmd.extend(facets.iter().map(|f| {
            if f.starts_with(&prefix) {
                f.replacen(&prefix, &alias, 1)
            } else {
                f.clone()
            }
        }));
        let result = invoke(checkout(), &cmd, None, None, true)?;
        if !policy::valid_facet(result.status.code().unwrap_or(-1)) {
            checked(&cmd, result)?;
        }
    }
    for n in terminal(&g, &eligible) {
        chosen.insert(format!("+{n}"), Set::from([n]));
    }
    if !chosen.is_empty() {
        profiles(&g, &chosen, &options, None)?
    }
    Ok(())
}
