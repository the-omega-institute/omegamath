#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
pub fn strict_target(is_build: bool, skipped: bool) -> (eligible: bool)
    ensures eligible == (!is_build && !skipped),
{
    !is_build && !skipped
}

pub fn valid_facet(status: i32) -> (valid: bool)
    ensures valid == (status == 0 || status == 3),
{
    status == 0 || status == 3
}

pub fn skip_allowed(known: bool, starts_at_owner: bool, is_basis: bool) -> (allowed: bool)
    ensures allowed == (known && starts_at_owner && !is_basis),
{
    known && starts_at_owner && !is_basis
}

pub fn retain_plugin_path(macos: bool, outer_library: bool) -> (keep: bool)
    ensures keep == !(macos && outer_library),
{
    !macos || !outer_library
}

fn comparison_olean(facet: &str) -> (matches: bool)
    ensures matches == {
        let bytes = facet.spec_bytes();
        bytes.len() > 7
            && bytes[0] == b'+'
            && bytes[bytes.len() - 6] == b':'
            && bytes[bytes.len() - 5] == b'o'
            && bytes[bytes.len() - 4] == b'l'
            && bytes[bytes.len() - 3] == b'e'
            && bytes[bytes.len() - 2] == b'a'
            && bytes[bytes.len() - 1] == b'n'
    },
{
    let bytes = facet.as_bytes();
    if bytes.len() <= 7 || bytes[0] != b'+' {
        return false;
    }
    let start = bytes.len() - 6;
    bytes[start] == b':'
        && bytes[start + 1] == b'o'
        && bytes[start + 2] == b'l'
        && bytes[start + 3] == b'e'
        && bytes[start + 4] == b'a'
        && bytes[start + 5] == b'n'
}

pub fn admit_strict_product(explicit: bool, all_known_modules: bool, covers_selection: bool) -> (admitted: bool)
    ensures admitted == (!explicit && all_known_modules && covers_selection),
{
    !explicit && all_known_modules && covers_selection
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use scope::{closure, terminal};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use toml::Value;

#[cfg(not(verus_keep_ghost))]
pub const BUILD: &str = ".lake/build/omega-strict";
#[cfg(not(verus_keep_ghost))]
pub const RECORDS: &str = ".lake/build/omega-strict/records";
#[cfg(not(verus_keep_ghost))]
pub const COMMON: &str = ".lake/omega-common-src";
#[cfg(not(verus_keep_ghost))]
pub const MATHLIB: &str = "checks/mathlib";
#[cfg(not(verus_keep_ghost))]
pub const AUDIT: &str = "checks/mathlib/.lake/build/bin/omegaAudit";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9d6bf3c950fd3f6c9a6127a10476c563dfb9571b7c91d2f0ff9116865a8dbac9 Hash toolchain headers and build the foundation runtime object using leanc.
fn seed() -> Result<PathBuf> {
    let source = path("src/OmegaChecks/InitPort/foundation_runtime.c");
    let prefix = PathBuf::from(output(&argv!["lean", "--print-prefix"], None, None)?.trim());
    let mut hash = Sha256::new();
    hash.update(text(&prefix));
    for name in [
        "foundation_runtime.c",
        "literal_runtime.c",
        "string_bootstrap_runtime.c",
        "string_defs_runtime.c",
        "task_runtime.c",
        "promise_runtime.c",
        "reference_runtime.c",
        "random_runtime.h",
        "share_common_runtime.c",
        "share_common_word.h",
        "task_io_runtime.c",
        "base_io_runtime.c",
        "path_io_runtime.c",
        "path_io_errors.h",
        "stream_io.h",
        "profile_io.h",
        "est_out_elim.h",
        "strict_state.h",
        "byte_seed.c",
        "strict_string.h",
        "strict_byte_array.h",
        "strict_float_array.h",
        "float_bits.h",
        "strict_nat.h",
        "strict_array_set.h",
        "syntax_position.h",
        "strict_name.h",
        "array_map_runtime.h",
        "sep_array.h",
    ] {
        hash.update(bytes(source.with_file_name(name))?);
    }
    hash.update(bytes(prefix.join("include/lean/lean.h"))?);
    hash.update(bytes(path("lean-toolchain"))?);
    let dir = path(BUILD).join("native");
    fs::create_dir_all(&dir)?;
    let object = dir.join(format!("foundation-runtime-{:x}.o", hash.finalize()));
    if !object.is_file() {
        let temp = tempfile::tempdir_in(dir)?;
        let staged = temp.path().join("foundation-runtime.o");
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7e8f7a69d4dafea6b183e93ea7983f695f78833694402f728049795ee5306b6b Read and parse Lake TOML files.
pub fn config(file: &Path) -> Result<Value> {
    Ok(toml::from_str(&fs::read_to_string(file)?)?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b3e599134511274477fae662d104f2449b05199324e8b47394b94b300fc3a00 Decode a required string from a Lake target table.
fn field<'a>(v: &'a Value, key: &str) -> Result<&'a str> {
    v.get(key)
        .and_then(Value::as_str)
        .with_context(|| format!("missing {key}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8b4ac8ae841c71b159c487c341acb751b6bbb3b3a2a8b99514838d4cf0ba0c05 Decode the default target list in the Lake TOML format.
fn list(v: &Value, key: &str) -> Result<Names> {
    Ok(v.get(key)
        .context("missing Lake list")?
        .clone()
        .try_into()?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 094f471153935bc862e7c923d036327d93d626b595b80f801328deb4d86667fc Transform the pinned Lake descriptor and resolve absolute source directories.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 914074d83c76a68f9b633471a734bbbc3107e762b1320a30388d2e2ef294b4d4 Round-trip the generated Lake TOML and atomically replace the descriptor.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 470fc04eef361179b83bbbdf8921c133bf200c7e0c9569003b8ff61121fb535e Write the strict kernel Lake descriptor.
pub fn isolated() -> Result<PathBuf> {
    save("isolated", &overlay(Some(&path("strict")), &path(BUILD))?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 094c6811a4e0439468b778b6d974a76de968b17dec8be845e3274fc9c886f032 Bind the hosted filesystem projection to the strict descriptor.
pub fn strict() -> Result<PathBuf> {
    let mut config = overlay(Some(&path("strict")), &path(BUILD))?;
    let view = hosted::cached_view(&path(BUILD).join("lib/lean"))?;
    config
        .as_table_mut()
        .unwrap()
        .insert("leanLibDir".into(), text(view).into());
    save("strict", &config)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c654809aaf7308be925e3b92e643c867668b759f9300e2bca9b0c85ed0eb1076 Encode the external prebuilt foundation and its trace key in Lake TOML.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary e65ab85cf666ee9b39b3a65e581701c6d7a63f722707a0a1b443abb8482b5027 Write the pinned comparison overlay at the path consumed by the audit and the compiler cache.
fn reference() -> Result<PathBuf> {
    save("reference", &overlay(None, &path(MATHLIB).join(".lake/build"))?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bed976cc3ca17fe033019b130d75854e8e5979857339357b344fe0670dffff32 Normalize only the build and source directories that Omega writes into the resolved comparison descriptor.
pub(crate) fn reference_input(file: &Path, root: &Path) -> Result<Value> {
    normalize_overlay(config(file)?, root)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary be38da294c224b23ff49ae057802054782cf6443d687a27b6453f98bc31e5d04 Normalize the shared overlay directories against the owning checkout.
pub(crate) fn normalize_overlay(mut input: Value, root: &Path) -> Result<Value> {
    let real_root = root.canonicalize()?;
    let relative = |location: &Value| -> Result<Value> {
        let location = location.as_str().context("invalid comparison directory")?;
        let location = Path::new(location);
        Ok(text(location.strip_prefix(root).or_else(|_| location.strip_prefix(&real_root))?).into())
    };
    input["buildDir"] = relative(&input["buildDir"])?;
    for kind in ["lean_lib", "lean_exe"] {
        for definition in input[kind].as_array_mut().context("invalid comparison targets")? {
            definition["srcDir"] = relative(&definition["srcDir"])?;
        }
    }
    Ok(input)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7da23933bda3f6ad9d4f6841a8fad137beef6f76a804a5858f50f0ef64a33992 Pair ordered explicit selectors with the publisher's transitive keys and the effective compilation inputs.
pub(crate) fn comparison_request(publisher: &Path, facets: &Names) -> Result<serde_json::Value> {
    ensure!(publisher.is_absolute(), "comparison cache requires an absolute publisher");
    let file = reference()?;
    let config = reference_input(&file, checkout())?;
    let mut args = args![publisher, "compiler-source-keys"];
    let mut modules = Names::new();
    for facet in facets {
        ensure!(comparison_olean(facet), "comparison cache requires explicit +Module:olean targets");
        let module = &facet[1..facet.len() - 6];
        modules.push(module.to_owned());
        args.push(module.to_owned());
    }
    let data = checked(&args, invoke(&path(MATHLIB), &args, Some(&clean()), None, true)?)?;
    let data: serde_json::Value = serde_json::from_str(&data)?;
    let mut targets = Vec::new();
    for (facet, module) in facets.iter().zip(modules) {
        let key = data["targets"][module]["key"].as_str().context("missing comparison module key")?;
        targets.push(serde_json::json!([facet, key]));
    }
    let lock = bytes(path(MATHLIB).join("lake-manifest.json"))?;
    let input = serde_json::json!({
        "workspace": "comparison",
        "configuration": config,
        "manifest_sha256": sha(lock),
        "environment": data["environment"],
        "targets": targets,
    });
    Ok(serde_json::json!({"key":sha(serde_json::to_vec(&input)?),"inputs":input}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 462b1e9283e229ca373a7f0eee10892cf0826d8a36096c74857c80b19658d043 Recheck the effective comparison inputs before and after the verified facet invocation.
pub(crate) fn comparison_cache(
    mode: &str,
    publisher: &Path,
    scratch: &Path,
    bundle: &Path,
    facets: &Names,
    key: &str,
) -> Result<()> {
    ensure!(comparison_request(publisher, facets)?["key"] == key, "comparison cache request no longer matches");
    comparison_facets(mode, publisher, &reference()?, scratch, bundle, facets)?;
    ensure!(comparison_request(publisher, facets)?["key"] == key, "comparison cache inputs changed during operation");
    println!("{}", serde_json::json!({
        "workspace": "comparison",
        "operation": mode,
        "key": key,
        "verified_facets": facets,
    }));
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e3dc806f88748726eb6a6e5c89488af57899a3e1ef064310bcd769007c5c51bd Pass the comparison configuration, ordered selectors and absolute locations to the pinned facet runner.
pub(crate) fn comparison_facets(
    mode: &str, publisher: &Path, config_file: &Path, scratch: &Path, bundle: &Path, facets: &Names,
) -> Result<()> {
    observed_facets(mode, publisher, config_file, scratch, bundle, facets, &clean())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bd5f46b2070c6295ca4221a6c5af7d024cd5224426cc80c665ecff0ced16e0b8 Run the pinned facet command with the caller's declared Lake process environment.
pub(crate) fn observed_facets(
    mode: &str, publisher: &Path, config_file: &Path, scratch: &Path, bundle: &Path,
    facets: &Names, environment: &Environment,
) -> Result<()> {
    for p in [publisher, config_file, scratch, bundle] {
        ensure!(p.is_absolute(), "comparison cache requires absolute paths");
        p.to_str().context("comparison cache path is not UTF-8")?;
    }
    let config = config(config_file)?;
    let package = field(&config, "name")?;
    let mut flags = args![
        publisher, "compiler-artifact-facets", "--file", config_file,
        mode, package, scratch, bundle
    ];
    flags.extend(facets.iter().cloned());
    let mut local = environment.clone();
    local.remove("GH_TOKEN");
    local.remove("OMEGA_COMPILER_PRODUCT_TOKEN");
    let result = invoke(&path(MATHLIB), &flags, Some(&local), None, true)?;
    let diagnostics = result.status.success().then(|| String::from_utf8_lossy(&result.stderr).into_owned());
    let output = checked(&flags, result)?;
    eprint!("{output}{}", diagnostics.unwrap_or_default());
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e3d5aa168791590bf3be7842be3681ab19ae4530c367d5b96177e7590acb9458 Resolve the shared overlay, Lake command line and artifact directory for a backend.
pub fn layout(
    is_strict: bool,
    common: bool,
    hosted: Option<(&Path, &str, bool)>,
) -> Result<(Names, PathBuf)> {
    let (file, lib) = if let Some((view, key, cache)) = hosted {
        let mut config = overlay(
            Some(&path("strict")),
            &view.parent().unwrap().join("witness-build"),
        )?;
        let package = config.as_table_mut().unwrap();
        package.insert("leanLibDir".into(), text(view).into());
        if cache {
            package.insert("enableArtifactCache".into(), true.into());
            package.insert("restoreAllArtifacts".into(), true.into());
        }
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
        (reference()?, build.join("lib/lean"))
    };
    Ok((mathlib(&argv!["-f", file]), lib))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Default, Debug)]
pub struct Plan {
    #[serde(rename = "mathlibOnly")]
    pub skipped: Map<String, Names>,
    pub declarations: Vec<serde_json::Value>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 00e540af0f7e987b4167d62b11a2ee217d33ce79ced257d68de825fe90c3d338 Run the official Lean planner and deserialize its module chains and declarations.
pub fn backend_plan(search: &str, names: &[String], env: Option<&Environment>) -> Result<Plan> {
    if names.is_empty() {
        return Ok(Plan::default());
    }
    let cwd = path(MATHLIB);
    comparison_native::build(true, env)?;
    let mut command = args![cwd.join(".lake/build/bin/omegaBackendPlan"), search];
    command.extend_from_slice(names);
    let raw = checked(&command, invoke(&cwd, &command, env, None, true)?)?;
    let plan: Plan = serde_json::from_str(&raw)?;
    for (name, chain) in &plan.skipped {
        if !skip_allowed(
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7d4ea7243e06e0bae019e28a345565558631d94bdcf51ee69169fbc584eded6f Build marker-reachable targets and read restrictions from exact official artifacts.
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
    comparison_native::build_modules(&roots)?;
    Ok(
        backend_plan(&audit_environment()?["LEAN_PATH"], &candidates, None)?
            .skipped
            .into_keys()
            .collect(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3fd0ae1335dcd9a1dad4fb0b5f0aaec825fe97ca11d8e38bd018ee4f213519cd Encode exact module names in Lake target syntax.
pub fn build_args(names: &[String]) -> Names {
    let mut args = args!["build"];
    args.extend(names.iter().map(|n| format!("+{n}")));
    args
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1344375f7d563c5318cffeb5857dff67298cca899a88c52a29a1e948f1ec04b Pass explicit module targets to the Lake profile scheduler.
pub fn build(graph: &Graph, names: &[String]) -> Result<()> {
    let targets = names
        .iter()
        .map(|n| (format!("+{n}"), Set::from([n.clone()])))
        .collect::<Map<_, _>>();
    profiles(graph, &targets, &[], None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2dc579353c153e313bbbc9caa42179040b725c67147169d4d0677ce9350342de Invoke Lake and propagate normal or signalled exit status.
fn profile(file: &Path, args: &[String]) -> Result<()> {
    profile_with_cache(file, args, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e88b9b814df54993aeafb74b215ffec507dead99e7d3b671462bd98fbf73ea3 Invoke the selected Lake build with an optional private artifact store.
pub(crate) fn profile_with_cache(file: &Path, args: &[String], cache: Option<&Path>) -> Result<()> {
    let mut command = mathlib(&argv!["-f", file]);
    if cache.is_some() {
        command.push("--no-cache".into());
    }
    command.push("build".into());
    command.extend_from_slice(args);
    println!("Running {}", command.join(" "));
    let mut env = std::env::vars().collect::<Environment>();
    if let Some(cache) = cache {
        strict_cache::cache_environment(&mut env, cache);
    }
    if let Some(paths) = env.get_mut("DYLD_LIBRARY_PATH") {
        let outer = path(".lake/build/lib");
        let outer = outer.canonicalize().unwrap_or(outer);
        let retained = std::env::split_paths(paths).filter(|p| {
            retain_plugin_path(
                cfg!(target_os = "macos"),
                p.canonicalize().as_ref().unwrap_or(p) == &outer,
            )
        });
        *paths = text(std::env::join_paths(retained)?);
    }
    run(&command, Some(&env))
}

// The projection loads every compiled foundation module together. Outputs from an
// earlier revision must therefore be brought up to date with the requested closure.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 03702b7d6edaef5b15687a73eb0ac7b556455a949dda52f333c224aa53ee3c22 Select the foundation modules that a projection has to find up to date.
pub(crate) fn projected(g: &Graph, roots: &[String], compiled: &[String]) -> Result<Names> {
    let modules = closure(g, roots)?
        .into_iter()
        .chain(compiled.iter().filter(|n| g.contains_key(*n)).cloned())
        .filter(|n| foundation(n))
        .collect();
    Ok(terminal(g, &modules))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e5938a8fbf6eea476f2d10552614fc0059c0ae66a0a878ea67145697cc93c8b2 Schedule isolated and hosted Lake processes against fingerprinted projections.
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
        return strict_cache::profile(
            g,
            &file,
            original.unwrap_or(&independent),
            original.is_some(),
        );
    }
    let roots = requested.intersection(&mixed).cloned().collect::<Names>();
    let base = path(BUILD).join("lib/lean");
    let compiled = hosted::compiled_modules(&base)?;
    independent.extend(
        projected(g, &roots, &compiled)?
            .iter()
            .map(|n| format!("+{n}")),
    );
    if independent.len() > options.len() {
        strict_cache::profile(g, &file, &independent, original.is_some())?
    }
    let key = hosted::fingerprint(&base, &hosted::foundation_files(&base)?)?;
    profile(&hosted_config(config(&strict()?)?, &key)?, &witnesses)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96ffe68d86d56195a395be914b60f03d4932d8149b0ee6d3a020ff2954cd0d2b Write the strict descriptor with the local package of check targets and an override that supplies its entry outside the locked manifest.
pub(crate) fn check_targets() -> Result<(PathBuf, String)> {
    let package = path("tools/audit/targets");
    let mut config = config(&isolated()?)?;
    config["require"]
        .as_array_mut()
        .context("invalid Lake requirements")?
        .push(toml::toml! { name = "omegaTargets" path = (text(&package)) }.into());
    let file = save("records", &config)?;
    let overrides = file.with_extension("json");
    let entry = serde_json::json!({"schemaVersion": "1.1.0", "packages": [
        {"type": "path", "name": "omegaTargets", "inherited": false, "dir": package}]});
    write_atomic(&overrides, &serde_json::to_vec(&entry)?)?;
    Ok((file, format!("--packages={}", overrides.display())))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d61a61af149c11c6f07f3ef8c7c9ff355bbccd8c1612cc5212afff96bb3e90e0 Ask Lake for the record of every root and its imports and for the interface comparison of the listed foundation modules.
pub(crate) fn build_records(
    (file, packages): (&Path, &str),
    list: &Path,
    graph: &Graph,
    roots: &[String],
    foundations: &Set,
) -> Result<()> {
    let listed: Set = fs::read_to_string(list)
        .unwrap_or_default()
        .lines()
        .map(str::to_owned)
        .collect();
    let interfaces = "omegaTargets/interfaces";
    // A current comparison of more modules covers this selection.
    let covered = list.is_file()
        && (listed == *foundations
            || listed.is_superset(foundations)
                && listed.iter().all(|name| graph.contains_key(name))
                && invoke(
                    checkout(),
                    &mathlib(&argv![
                        "-f",
                        file,
                        packages,
                        "--no-build",
                        "build",
                        interfaces
                    ]),
                    None,
                    None,
                    true,
                )?
                .status
                .success());
    if !covered {
        let names: String = foundations.iter().map(|name| format!("{name}\n")).collect();
        write_atomic(list, names.as_bytes())?;
    }
    let mut args = args![packages];
    args.extend(roots.iter().map(|name| format!("+{name}:replay")));
    args.push(interfaces.into());
    profile(file, &args)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6e233226ea4c8ee51500d51e28e1a0ce9e83d8125d3af8d7a8d6b8f2231759aa Resolve the measured exact facet from the actual isolated module closure.
pub(crate) fn strict_product_targets(
    graph: &Graph,
    targets: &[String],
    explicit: bool,
) -> Result<Names> {
    let roots: Names = targets
        .iter()
        .filter_map(|target| target.strip_prefix('+'))
        .filter(|target| graph.contains_key(*target))
        .map(str::to_owned)
        .collect();
    let all_known_modules = roots.len() == targets.len();
    if !admit_strict_product(explicit, all_known_modules, true) {
        return Ok(vec![]);
    }
    let closure = closure(graph, &roots)?;
    if admit_strict_product(
        explicit,
        all_known_modules,
        closure.iter().any(|name| name == "OmegaInit.Prelude"),
    ) {
        Ok(args!["+OmegaInit.Prelude:olean"])
    } else {
        Ok(vec![])
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f50b307c523b9daa33c73431c64e75f5b7cd7e587db31cca99a31cddf79b659 Resolve the ordered module facets of a scheduled isolated build that needs more than Prelude alone.
pub(crate) fn strict_isolated_targets(
    graph: &Graph, targets: &[String], explicit: bool,
) -> Names {
    let facets: Option<Names> = targets.iter().map(|target| {
        let name = target.strip_prefix('+').filter(|name| graph.contains_key(*name))?;
        Some(format!("+{name}:olean"))
    }).collect();
    if admit_strict_product(explicit, facets.is_some(), targets != ["+OmegaInit.Prelude"]) {
        facets.unwrap_or_default()
    } else {
        Names::new()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1dd056d2a7a8127b739322cc1fec2c2005ff6ce2d8b1dc2a2588a03653d9caf Parse and forward Lake command-line options with the selected descriptor.
pub fn strict_lake(args: Names) -> Result<()> {
    if let Some(index) = args.iter().position(|arg| arg == "build").filter(|&index| {
        !args
            .iter()
            .any(|arg| matches!(arg.as_str(), "-h" | "--help"))
            && args[..index].iter().all(|arg| arg.starts_with('-'))
    }) {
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary c1934f97c41d291de6e8bca1a85f4a9e5258d49c171d44b415aaa1744ee3e9ac Query Lake facets and module owners before scheduling eligible roots.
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
            if q.status.success() {
                let source = path(String::from_utf8(q.stdout)?.trim())
                    .canonicalize()
                    .ok();
                let file = source
                    .as_ref()
                    .and_then(|p| p.strip_prefix(checkout()).ok());
                if let Some(n) = file.and_then(|f| scope::module_path(&text(f))) {
                    names.insert(n);
                }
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
                .filter(|n| strict_target(root(n) == "OmegaBuild", skipped.contains(n))),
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
        if !valid_facet(result.status.code().unwrap_or(-1)) {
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
