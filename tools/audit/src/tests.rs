#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub fn audit_decisions() {
    let ordinary = super::check::run_full(false, false, false, false);
    let scoped = super::check::run_full(false, false, true, false);
    let changed = super::check::run_full(false, false, false, true);
    let incremental = super::check::run_full(false, true, true, true);
    let reported = super::cli::failure_code(Some(137));
    let unknown = super::cli::failure_code(None);
    assert(ordinary && !scoped && !changed && incremental);
    assert(reported == 137 && unknown == 1);
}
}

#[cfg(test)]
use super::*;
#[cfg(test)]
use scope::*;
#[cfg(test)]
use serde_json::json;

// Tests that write below the checkout put a temporary one in its place.
#[cfg(test)]
thread_local! {pub(crate) static CHECKOUT:std::cell::Cell<Option<&'static Path>>=const{std::cell::Cell::new(None)};}

#[cfg(test)]
fn names(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}
#[cfg(test)]
fn graph(items: &[(&str, &[&str])]) -> Graph {
    items
        .iter()
        .map(|(n, deps)| (n.to_string(), names(deps).into_iter().collect()))
        .collect()
}

#[test]
fn stable_closure_and_cycles() {
    let mut g = graph(&[("A", &["D", "C", "B"]), ("D", &[]), ("C", &[]), ("B", &[])]);
    assert_eq!(closure(&g, &names(&["A"])).unwrap(), ["B", "C", "D", "A"]);
    g.get_mut("B").unwrap().insert("A".into());
    assert!(closure(&g, &names(&["A"])).is_err());
    assert!(closure(&g, &names(&["E"])).is_err());
}

#[test]
fn affected_consumers_on_all_three_paths() {
    let g = graph(&[
        ("OmegaInit.Core", &[]),
        ("OmegaMathlib.Fib", &[]),
        ("OmegaMath.Direct", &["OmegaMathlib.Fib"]),
        ("OmegaMath.Downstream", &["OmegaMath.Direct"]),
        ("OmegaMath.Independent", &[]),
        ("OmegaChecks.Portable.Common", &["OmegaMathlib.Fib"]),
    ]);
    let official = graph(&[
        ("OmegaInit.Core", &[]),
        ("OmegaMathlib.Fib", &["Mathlib.Fib"]),
    ]);
    let edge = graph(&[("OmegaMathlib.Fib", &["OmegaInit.Core"])]);
    let empty = Graph::new();
    for (a, b) in [
        (&official, &edge),
        (
            &graph(&[
                ("OmegaInit.Core", &[]),
                ("OmegaMathlib.Fib", &["OmegaInit.Core"]),
            ]),
            &empty,
        ),
    ] {
        let result = plan(
            &g,
            a,
            b,
            Set::from(["OmegaInit.Core".into()]),
            Set::new(),
            Set::new(),
        )
        .unwrap();
        assert_eq!(
            result.consumers,
            [
                "OmegaChecks.Portable.Common",
                "OmegaMath.Direct",
                "OmegaMath.Downstream"
            ]
        );
        assert_eq!(
            result.common,
            [
                "OmegaChecks.Portable.Common",
                "OmegaInit.Core",
                "OmegaMathlib.Fib"
            ]
        );
        assert!(result.importer_affected());
        assert_eq!(result.cache_targets().len(), 8);
        assert_eq!(
            result.report(),
            Some(".lake/build/omega-checks/selected-official-axioms.json")
        );
    }
    let removed = Set::from(["OmegaMath.Direct".into()]);
    assert!(plan(&g, &official, &empty, removed.clone(), removed, Set::new()).is_err());
    assert!(plan(&g, &empty, &empty, Set::new(), Set::new(), Set::new()).is_err());
}
#[test]
fn paths_and_exact_roots() {
    assert_eq!(root("Ω.𐓘"), "Ω");
    assert_eq!(root(""), "");
    assert!(!foundation("OmegaMathX"));
    assert!(basis("OmegaInit.甲"));
    for (p, n) in [
        ("src/OmegaBuild/Commands.lean", Some("OmegaBuild.Commands")),
        ("strict/OmegaMathlib/Data/Nat/Fib/Basic.lean", Some(FIB)),
        (
            "checks/mathlib/src/OmegaMathlib/Data/Nat/Fib/Basic.lean",
            Some(FIB),
        ),
        ("strict/OmegaInit/Core.lean", Some("OmegaInit.Core")),
        ("src/OmegaMath/Client.lean", Some("OmegaMath.Client")),
        ("other/X.lean", None),
        ("src/Unrelated.lean", None),
    ] {
        assert_eq!(module_path(p).as_deref(), n);
    }
}

#[test]
fn scope_of_removed_shared_and_unrelated_files() -> Result<()> {
    let g = graph(&[
        ("OmegaBuild.Commands", &[]),
        ("OmegaMath", &["OmegaBuild.Commands"]),
        ("OmegaMath.Unrelated", &[]),
    ]);
    let empty = Graph::new();
    let run = |changed: &str, deleted: bool| {
        let changed = Set::from([changed.into()]);
        plan(
            &g,
            &empty,
            &empty,
            changed.clone(),
            if deleted { changed } else { Set::new() },
            Set::new(),
        )
    };
    let shared = run("OmegaBuild.Commands", false)?;
    assert_eq!(shared.shared, ["OmegaBuild.Commands"]);
    assert_eq!(shared.library, ["OmegaMath", "OmegaMath.Unrelated"]);
    assert_eq!(
        shared.report(),
        Some(".lake/build/omega-checks/official-axioms.json")
    );
    for required in ["OmegaBuild.Commands", CERT, "OmegaMath", FIB] {
        assert!(run(required, true).is_err())
    }
    let removed = run("OmegaMath.Old", true)?;
    assert_eq!(removed.report(), None);
    assert!(removed.cache_targets().is_empty());
    assert!(!run("OmegaMath.Unrelated", false)?.importer_affected());
    assert!(
        run("OmegaMath", false)?
            .cache_targets()
            .contains(IMPORTER[1])
    );
    let temp = tempfile::tempdir()?;
    let manifest = temp.path().join("files");
    assert!(discover(&manifest).is_err());
    for content in ["", "README.md\0", "other/External.lean\0"] {
        fs::write(&manifest, content)?;
        assert!(discover(&manifest)?.cache_targets().is_empty());
    }
    fs::write(&manifest, "src/OmegaMath/Foo.lean")?;
    assert!(discover(&manifest).is_err());
    Ok(())
}

#[test]
fn mixed_and_isolated_compilation() {
    let g = graph(&[
        ("OmegaInit", &[]),
        ("OmegaMath", &["OmegaInit"]),
        ("OmegaChecks.A", &["OmegaMath"]),
        ("OmegaChecks.B", &["OmegaChecks.A", "Lean"]),
        ("OmegaChecks.C", &["OmegaChecks.B"]),
        ("OmegaChecks.D", &["Init"]),
    ]);
    let roots = names(&["OmegaChecks.C", "OmegaChecks.D"]);
    let all = hosts(&g, &roots, false).unwrap();
    let mixed = hosts(&g, &roots, true).unwrap();
    assert_eq!(
        all.into_iter().collect::<Names>(),
        ["OmegaChecks.B", "OmegaChecks.C", "OmegaChecks.D"]
    );
    assert_eq!(
        mixed.into_iter().collect::<Names>(),
        ["OmegaChecks.B", "OmegaChecks.C"]
    );
}

#[test]
fn cli_modes_and_probe_schema() {
    use clap::Parser;
    for args in [
        args!["omega-audit", "check", "--library"],
        args![
            "omega-audit",
            "check",
            "--library",
            "OmegaInit",
            "OmegaMath"
        ],
        args!["omega-audit", "portable", "--backend", "both", "Foo"],
        args!["omega-audit", "strict-lake", "build", "-K", "arg=value"],
        args!["omega-audit", "cache", "lookup", "manifest"],
    ] {
        check::Cli::try_parse_from(args).unwrap();
    }
    for args in [
        args!["omega-audit", "check", "--library", "--full"],
        args!["omega-audit", "portable", "--regenerate-facades", "Foo"],
        args!["omega-audit", "portable", "--backend", "invalid"],
        args!["omega-audit", "check", "--write-scope", "file"],
    ] {
        assert!(check::Cli::try_parse_from(args).is_err());
    }
    probes::fixtures().unwrap();
}

#[cfg(test)]
fn output_record(
    code: i32,
    stdout: impl Into<Vec<u8>>,
    stderr: impl Into<Vec<u8>>,
) -> std::process::Output {
    use std::os::unix::process::ExitStatusExt;
    std::process::Output {
        status: std::process::ExitStatus::from_raw(code),
        stdout: stdout.into(),
        stderr: stderr.into(),
    }
}
#[cfg(test)]
fn mock(action: process::Mock) {
    process::MOCK.with(|m| m.replace(Some(action)));
}

#[test]
fn comparison_cache_binds_the_reference_inputs_and_propagates_a_miss() -> Result<()> {
    let publisher = Path::new("/pinned/publisher");
    let facets = names(&["+OmegaInit.Prelude:olean", "+OmegaBuild.Commands:olean"]);
    let keys = json!({
        "environment": ["leanprover/lean4:v4.35.0", ["pinned/linux-x64"], ""],
        "targets": {
            "OmegaInit.Prelude": {"key": "a".repeat(64)},
            "OmegaBuild.Commands": {"key": "b".repeat(64)},
        },
    }).to_string();
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let seen = calls.clone();
    mock(Box::new(move |command, stdin| {
        seen.set(seen.get() + 1);
        assert!(stdin.is_none());
        assert_eq!(command.get_program(), publisher);
        assert_eq!(command.get_current_dir(), Some(path(lake::MATHLIB).as_path()));
        let args = command.get_args().map(|arg| arg.to_str().unwrap()).collect::<Vec<_>>();
        if args[0] == "compiler-source-keys" {
            assert_eq!(args[1..], ["OmegaInit.Prelude", "OmegaBuild.Commands"]);
            Ok(output_record(0, keys.as_bytes(), ""))
        } else {
            assert_eq!(args[0..2], ["compiler-artifact-facets", "--file"]);
            assert_eq!(Path::new(args[2]), path(".lake/omega-reference.toml"));
            assert_eq!(args[3..], [
                "restore", "omegamath", "/scratch", "/bundle",
                "+OmegaInit.Prelude:olean", "+OmegaBuild.Commands:olean"
            ]);
            Ok(output_record(3 << 8, "", "no verified replay"))
        }
    }));
    let req = lake::comparison_request(publisher, &facets)?;
    assert_eq!(req["inputs"]["workspace"], "comparison");
    assert_eq!(req["inputs"]["configuration"]["buildDir"], "checks/mathlib/.lake/build");
    assert_eq!(req["inputs"]["configuration"]["lean_lib"][0]["srcDir"], "src");
    assert_eq!(req["inputs"]["targets"], json!([
        ["+OmegaInit.Prelude:olean", "a".repeat(64)],
        ["+OmegaBuild.Commands:olean", "b".repeat(64)],
    ]));
    assert!(lake::comparison_request(publisher, &names(&["OmegaInit.Prelude"])).is_err());
    assert!(lake::comparison_cache("restore", publisher, Path::new("/scratch"), Path::new("/bundle"), &facets, "stale").is_err());
    assert_eq!(calls.get(), 2);
    let err = lake::comparison_cache("restore", publisher, Path::new("/scratch"), Path::new("/bundle"), &facets, req["key"].as_str().unwrap()).unwrap_err();
    assert_eq!(err.downcast_ref::<Failure>().unwrap().0, 3);
    assert_eq!(calls.get(), 4);
    Ok(())
}

#[test]
fn comparison_key_normalizes_only_checkout_owned_directories() -> Result<()> {
    let root = tempfile::tempdir()?;
    let descriptor = |name: &str, extra: Option<&str>| -> Result<toml::Value> {
        let checkout = root.path().join(name);
        fs::create_dir(&checkout)?;
        let file = checkout.join("lakefile.toml");
        let mut config = json!({
            "name":"test",
            "buildDir":checkout.join("checks/mathlib/.lake/build"),
            "moreLeanArgs":[extra.unwrap_or("-Dweak.fixture=true")],
            "lean_lib":[{"name":"A","srcDir":checkout.join("src")}],
            "lean_exe":[{"name":"probe","srcDir":checkout.join("src")}],
        });
        if name == "external" {
            config["lean_lib"][0]["srcDir"] = json!(root.path().join("external-path"));
        }
        fs::write(&file, toml::to_string(&config)?)?;
        lake::reference_input(&file, &checkout)
    };
    let left = descriptor("left", None)?;
    assert_eq!(left, descriptor("right", None)?);
    assert_ne!(left, descriptor("changed", Some("-Dweak.fixture=false"))?);
    assert!(descriptor("external", None).is_err());
    Ok(())
}

#[test]
fn selector_rejects_bad_chains_and_unsupported_roots() {
    let modules = names(&["OmegaMath.Root", "OmegaInit.Prelude"]);
    assert!(
        lake::backend_plan("lib", &[], None)
            .unwrap()
            .skipped
            .is_empty()
    );
    for (name, reason, ok) in [
        ("OmegaMath.Root", "OmegaMath.Root", true),
        ("OmegaMath.Root", "OmegaMath.Other", false),
        ("Other", "Other", false),
        ("OmegaInit.Prelude", "OmegaInit.Prelude", false),
    ] {
        let mut first = true;
        mock(Box::new(move |command, stdin| {
            assert_eq!(
                command.get_current_dir(),
                Some(path(lake::MATHLIB).as_path())
            );
            assert!(stdin.is_none());
            let args = command
                .get_args()
                .map(|arg| arg.to_str().unwrap())
                .collect::<Vec<_>>();
            if first {
                first = false;
                assert_eq!(command.get_program(), "lake");
                assert_eq!(
                    args,
                    [
                        "-d",
                        path(lake::MATHLIB).to_str().unwrap(),
                        "build",
                        "omegaBackendPlan"
                    ]
                );
                Ok(output_record(0, "", ""))
            } else {
                assert_eq!(args, ["lib", "OmegaMath.Root", "OmegaInit.Prelude"]);
                Ok(output_record(
                    0,
                    json!({"mathlibOnly":{(name):[reason]},"declarations":[]}).to_string(),
                    "",
                ))
            }
        }));
        assert_eq!(lake::backend_plan("lib", &modules, None).is_ok(), ok);
    }
}

#[test]
fn fail_closed_on_command_error_or_signal() {
    for (status, code) in [(15, 143), (2 << 8, 2)] {
        mock(Box::new(move |_, _| {
            Ok(output_record(status, "", "missing artifact"))
        }));
        let error = lake::backend_plan("lib", &names(&["Client"]), None).unwrap_err();
        assert_eq!(error.downcast_ref::<Failure>().unwrap().0, code);
        let log = error.to_string();
        assert!(log.contains("missing artifact") && log.contains("omegaBackendPlan"));
    }
    mock(Box::new(|_, _| {
        Err(std::io::Error::from(std::io::ErrorKind::TimedOut).into())
    }));
    assert!(lake::backend_plan("lib", &names(&["Client"]), None).is_err());
}

#[test]
fn compiler_inputs_and_bad_dependency_rows() {
    let files = Sources::from([("Foo".into(), "/project/Foo.lean".into())]);
    for (raw, ok) in [
        (json!({"imports":[]}), false),
        (json!({"imports":[{"errors":["bad import"]}]}), false),
        (
            json!({"imports":[{"errors":[],"result":{"imports":[{"module":"X"}]}}]}),
            true,
        ),
    ] {
        mock(Box::new(move |cmd, input| {
            assert_eq!(cmd.get_program(), "lean");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                ["--deps-json", "--stdin"]
            );
            assert_eq!(input, Some("/project/Foo.lean\n"));
            Ok(output_record(0, raw.to_string(), ""))
        }));
        assert_eq!(parse_graph("lean", &files).is_ok(), ok);
    }
}

#[test]
fn duplicate_declarations_distinguished_by_owner() -> Result<()> {
    let mut rows = Map::new();
    let a = json!({"name":"foo","module":"A","axioms":[]});
    let b = json!({"name":"foo","module":"B","axioms":["choice"]});
    portable::merge(&mut rows, json!({"declarations":[b,a,a]}))?;
    assert_eq!(rows.values().cloned().collect::<Vec<_>>(), [a, b]);
    assert!(
        portable::merge(
            &mut rows,
            json!({"declarations":[{"name":"foo","module":"A","axioms":["choice"]}]})
        )
        .is_err()
    );
    assert!(portable::merge(&mut rows, json!({"declarations":[{"name":"foo"}]})).is_err());
    Ok(())
}

#[cfg(test)]
fn producer(dir: &Path) -> Result<PathBuf> {
    let file = dir.join("manifest");
    for input in RULES.iter().copied().chain([
        "tools/audit/src/check.rs",
        "src/OmegaChecks/Audit.lean",
        "driver",
        "strict",
        "official",
    ]) {
        let path = dir.join(input);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, input)?;
    }
    fs::write(&file,json!({"kind":"official-interface","arguments":["A","B","--basis"],"report":dir.join("report"),"files":[["driver",dir.join("driver")],["strict",dir.join("strict")],["official",dir.join("official")]]}).to_string())?;
    Ok(file)
}
#[cfg(test)]
fn seed(dir: &Path) -> Result<PathBuf> {
    let m = producer(dir)?;
    assert!(!cache::operate(dir, dir, &m, false)?);
    fs::write(dir.join("report"), "official bytes\n")?;
    assert!(cache::operate(dir, dir, &m, true)?);
    Ok(files(&dir.join("produced"))?.pop().unwrap())
}

#[test]
fn cache_keys_include_rules_roots_backend_and_both_trees() -> Result<()> {
    let base = tempfile::tempdir()?;
    let record = seed(base.path())?;
    fs::create_dir(base.path().join("restored"))?;
    fs::copy(
        &record,
        base.path()
            .join("restored")
            .join(record.file_name().unwrap()),
    )?;
    for changed in [
        "driver",
        "strict",
        "official",
        "tools/audit/src/check.rs",
        "src/OmegaChecks/Audit.lean",
        "lean-toolchain",
        "kind",
        "report",
        "arguments",
        "none",
    ] {
        let checkout = tempfile::tempdir()?;
        let root = checkout.path();
        let m = producer(root)?;
        let mut data: serde_json::Value = json(&m)?;
        match changed {
            "kind" => data["kind"] = json!("common-interface"),
            "report" => data["report"] = json!(null),
            "arguments" => data["arguments"] = json!(["B", "A", "--basis"]),
            "none" => data["files"].as_array_mut().unwrap().reverse(),
            _ => fs::write(root.join(changed), "changed")?,
        }
        fs::write(&m, data.to_string())?;
        assert_eq!(
            cache::operate(root, base.path(), &m, false)?,
            changed == "none"
        );
        if changed == "none" {
            assert_eq!(fs::read(root.join("report"))?, b"official bytes\n")
        } else {
            assert!(!root.join("report").exists())
        }
    }
    Ok(())
}

#[test]
fn corrupt_record_cannot_replace_previous_report() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let record = seed(root)?;
    fs::create_dir(root.join("restored"))?;
    let restored = root.join("restored").join(record.file_name().unwrap());
    fs::write(root.join("report"), "previous")?;
    for field in ["schema", "key", "kind", "report", "report_sha256", "extra"] {
        let mut value: serde_json::Value = json(&record)?;
        value[field] = json!("?");
        fs::write(&restored, value.to_string())?;
        assert!(cache::operate(root, root, &root.join("manifest"), false).is_err());
        assert_eq!(fs::read(root.join("report"))?, b"previous");
    }
    Ok(())
}

#[test]
fn no_store_after_input_change_or_without_report() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let m = producer(root)?;
    assert!(!cache::operate(root, root, &m, false)?);
    assert!(cache::operate(root, root, &m, true).is_err());
    fs::write(root.join("report"), "data")?;
    fs::write(root.join("driver"), "different")?;
    assert!(cache::operate(root, root, &m, true).is_err());
    assert!(!root.join("produced").exists());
    Ok(())
}

#[test]
fn publication_only_switches_managed_links() -> Result<()> {
    use std::os::unix::fs::symlink;
    let dir = tempfile::tempdir()?;
    let target = dir.path().join("lib");
    let view = dir.path().join("staged");
    for data in ["first", "first", "second"] {
        fs::create_dir_all(&view)?;
        fs::write(view.join("A.olean"), data)?;
        portable::publish(&view, &target)?;
        assert_eq!(fs::read_to_string(target.join("A.olean"))?, data);
    }
    fs::create_dir_all(&view)?;
    let other = dir.path().join("other");
    symlink("foreign", &other)?;
    assert!(portable::publish(&view, &other).is_err());
    assert_eq!(other.read_link()?, Path::new("foreign"));
    Ok(())
}
#[test]
fn stage_checks_trace_and_source_ownership() -> Result<()> {
    use std::os::unix::fs::symlink;
    for fault in [
        "none",
        "cached",
        "cached wrong trace",
        "substitution",
        "shadow",
        "wrong owner",
        "wrong trace",
        "symlink",
        "extra path",
    ] {
        let temp = tempfile::tempdir()?;
        let dir = temp.path().canonicalize()?;
        let lib = dir.join("upstream");
        let host = dir.join("host");
        let package = dir.join("mathlib");
        let syslib = dir.join("lean");
        let target = dir.join("staged");
        for p in [&lib, &host, &package, &syslib] {
            fs::create_dir(p)?;
        }
        let libs = Sources::from([("".into(), host.clone()), ("OmegaInit".into(), lib.clone())]);
        let mut sources = Sources::new();
        let mut query = String::new();
        for (module, base) in [("Client", &host), ("OmegaInit.Prelude", &lib)] {
            let source = at(&dir, module, "lean");
            let output = at(base, module, "olean");
            fs::create_dir_all(source.parent().unwrap())?;
            fs::create_dir_all(output.parent().unwrap())?;
            fs::write(&source, "module")?;
            fs::write(&output, module)?;
            fs::write(output.with_extension("ir.sig"), "signature")?;
            fs::write(
                output.with_extension("trace"),
                json!({"outputs":{"o":["a1.olean"],"rs":"b2.ir.sig"}}).to_string(),
            )?;
            query.push_str(&format!("{}\n{}\n", source.display(), output.display()));
            sources.insert(module.to_string(), source);
        }
        if fault == "shadow" {
            fs::write(package.join("Client.olean"), "shadow")?;
        }
        if fault == "symlink" {
            let link = dir.join("alias.lean");
            symlink(&sources["Client"], &link)?;
            sources.insert("Client".into(), link);
        }
        let packages = BTreeSet::from([package.clone()]);
        let env = Environment::from([
            ("PATH".into(), "/bin".into()),
            ("LAKE_CACHE_KEY".into(), "fixture-key".into()),
            (
                "LAKE_CACHE_ARTIFACT_ENDPOINT".into(),
                "fixture-endpoint".into(),
            ),
            ("LAKE_CACHE_DIR".into(), "fixture-system-store".into()),
            ("CURL".into(), "fixture-curl".into()),
        ]);
        let cached = matches!(fault, "cached" | "cached wrong trace");
        let cache = dir.join("fixture-local-store");
        let mut stage = portable::Stage {
            lean: "lean",
            packages: &packages,
            environment: &env,
            snapshots: Map::new(),
            hosted_bundle: None,
        };
        let import = if fault == "extra path" { "extra:" } else { "" };
        let search = format!(
            "{import}{}:{}:{}:{}",
            package.display(),
            lib.display(),
            host.display(),
            syslib.display()
        );
        let system = text(&syslib);
        let expected = format!(
            "{}:{}:{}",
            target.display(),
            package.display(),
            syslib.display()
        );
        let expected_cache = text(&cache);
        mock(Box::new(move |cmd, input| {
            let env = cmd
                .get_envs()
                .map(|(name, value)| (name.to_str().unwrap(), value.unwrap().to_str().unwrap()))
                .collect::<Map<_, _>>();
            let mut args = cmd
                .get_args()
                .map(|n| n.to_str().unwrap())
                .collect::<Vec<_>>();
            if cached && args.contains(&"query") {
                assert_eq!(
                    args.drain(..2).collect::<Vec<_>>(),
                    ["--no-cache", "--rehash"]
                );
                assert_eq!(env["LAKE_CACHE_DIR"], expected_cache);
                assert_eq!(env["LAKE_CONFIG"], "/dev/null");
                assert_eq!(env["LAKE_ARTIFACT_CACHE"], "false");
                assert_eq!(env["LAKE_RESTORE_ARTIFACTS"], "false");
                assert_eq!(env["CURL"], "/usr/bin/false");
                assert!(!env.contains_key("LAKE_CACHE_KEY"));
                assert!(!env.contains_key("LAKE_CACHE_ARTIFACT_ENDPOINT"));
            } else {
                assert_eq!(env.len(), 5);
                assert_eq!(env["LAKE_CACHE_DIR"], "fixture-system-store");
                assert_eq!(env["CURL"], "fixture-curl");
            }
            let stdout = match (cmd.get_program().to_str().unwrap(), args.as_slice()) {
                ("lake", ["env", "printenv", "LEAN_PATH"]) => search.clone(),
                ("lean", ["--print-libdir"]) => system.clone(),
                (
                    "lake",
                    [
                        "query",
                        "+Client:lean",
                        "+Client:olean",
                        "+OmegaInit.Prelude:lean",
                        "+OmegaInit.Prelude:olean",
                    ],
                ) => {
                    if fault == "wrong owner" {
                        query.replacen("Client.lean", "Bad.lean", 1)
                    } else {
                        query.clone()
                    }
                }
                ("lean", ["--run", probe]) => {
                    assert!(probe.ends_with("ArtifactHashes.lean"));
                    let files = input.unwrap().lines().map(Path::new).collect::<Vec<_>>();
                    assert_eq!(files.len(), 4);
                    assert!(files.iter().all(|p| p.is_file()));
                    if fault == "substitution" {
                        fs::write(files[0], "substitution")?;
                    }
                    if matches!(fault, "wrong trace" | "cached wrong trace") {
                        "bad".into()
                    } else {
                        "a1\nb2\na1\nb2\n".into()
                    }
                }
                _ => panic!("unexpected command {cmd:?}"),
            };
            Ok(output_record(0, stdout, ""))
        }));
        let result = stage.stage(
            &argv!["lake"],
            &libs,
            &sources,
            &target,
            cached.then_some(&cache),
        );
        if matches!(fault, "none" | "cached") {
            assert_eq!(result?, expected);
            assert_eq!(stage.snapshots[&target], portable::snapshot(&target)?);
            assert_eq!(
                fs::read_to_string(target.join("OmegaInit/Prelude.olean"))?,
                "OmegaInit.Prelude"
            );
        } else if fault == "cached wrong trace" {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("artifact differs from its Lake trace")
            );
            assert!(stage.snapshots.is_empty());
        } else {
            assert!(result.is_err(), "unexpected success for {fault}")
        };
    }
    Ok(())
}

#[test]
fn hosted_basis_covers_frontend_and_private_bytes_after_relocation() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let a = temp.path().join("first");
    let b = temp.path().join("second");
    for view in [&a, &b] {
        fs::create_dir(view)?;
        for file in [
            "Foundation.olean",
            "Foundation.olean.private",
            "Frontend.ir.sig",
        ] {
            fs::write(view.join(file), file)?;
        }
    }
    let key = |view: &Path| portable::hosted_basis("strict", view, &portable::snapshot(view)?);
    let first = key(&a)?;
    assert_eq!(first, key(&b)?);
    for file in ["Foundation.olean.private", "Frontend.ir.sig"] {
        fs::write(b.join(file), "changed")?;
        assert_ne!(first, key(&b)?);
        fs::write(b.join(file), file)?;
        assert_eq!(first, key(&b)?);
    }
    Ok(())
}

#[test]
fn oversized_hosted_store_is_discarded() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let store = temp.path().join("store");
    fs::create_dir(&store)?;
    let entry = fs::File::create(store.join("artifact"))?;
    entry.set_len(128 << 20)?;
    portable::limit_hosted_cache(&store)?;
    assert!(store.is_dir());
    entry.set_len((128 << 20) + 1)?;
    portable::limit_hosted_cache(&store)?;
    assert!(!store.exists());
    Ok(())
}

#[test]
fn planner_restricts_only_marker_reachable_targets() -> Result<()> {
    let g = graph(&[
        ("OmegaBuild.Commands", &[]),
        ("OmegaMath.Marked", &["OmegaBuild.Commands"]),
        ("OmegaMath.Ordinary", &[]),
        ("OmegaMath", &["OmegaMath.Marked", "OmegaMath.Ordinary"]),
    ]);
    assert!(library_mathlib_only(&g, &argv!["OmegaMath.Ordinary"])?.is_empty());
    let mut step = 0;
    mock(Box::new(move |cmd, input| {
        assert!(input.is_none());
        step += 1;
        let args = cmd
            .get_args()
            .map(|n| n.to_str().unwrap())
            .collect::<Vec<_>>();
        let stdout = match step {
            1 => {
                assert_eq!(args[2..], ["build", "+OmegaMath"]);
                ""
            }
            2 => {
                assert_eq!(
                    args[2..],
                    argv!["env", std::env::current_exe()?, "print-env0"]
                );
                "LEAN_PATH=/official=one\nline two\0LEAN=lean\0"
            }
            3 => {
                assert_eq!(args[2..], ["build", "omegaBackendPlan"]);
                ""
            }
            4 => {
                assert_eq!(
                    args,
                    ["/official=one\nline two", "OmegaMath.Marked", "OmegaMath"]
                );
                r#"{"mathlibOnly":{"OmegaMath":["OmegaMath","OmegaMath.Marked"],"OmegaMath.Marked":["OmegaMath.Marked"]},"declarations":[]}"#
            }
            _ => panic!("unexpected step {step}"),
        };
        Ok(output_record(0, stdout, ""))
    }));
    assert_eq!(
        library_mathlib_only(&g, &argv!["OmegaMath"])?,
        Set::from(["OmegaMath".into(), "OmegaMath.Marked".into()])
    );
    Ok(())
}

#[test]
fn reference_and_common_profiles_preserve_fixed_dependencies() -> Result<()> {
    let original = lake::config(&path("checks/mathlib/lakefile.toml"))?;
    let temp = tempfile::tempdir()?;
    for source in [None, Some(temp.path())] {
        let overlay = lake::overlay(source, temp.path())?;
        assert_eq!(overlay["require"], original["require"]);
        assert_eq!(overlay["preferReleaseBuild"].as_bool(), Some(false));
        for target in overlay["lean_lib"].as_array().unwrap() {
            let name = target["name"].as_str().unwrap();
            let dir = Path::new(target["srcDir"].as_str().unwrap());
            assert!(dir.is_absolute());
            if basis(name) && source.is_some() {
                assert_eq!(dir, temp.path());
            } else if name == "OmegaMathlib" {
                assert_eq!(dir, path("checks/mathlib/src"));
            } else {
                assert_eq!(dir, path("src"));
            }
        }
    }
    Ok(())
}

#[test]
fn check_library_builds_official_programs_without_a_strict_probe() -> Result<()> {
    let ctx = check::ContextData {
        env: Environment::new(),
        graph: graph(&[
            ("OmegaBuild.Commands", &[]),
            ("OmegaBuild.Plan", &["OmegaBuild.Commands"]),
        ]),
    };
    mock(Box::new(|cmd, _| {
        assert_eq!(cmd.get_program(), "lake");
        assert_eq!(
            cmd.get_args().collect::<Vec<_>>(),
            ["build", "+OmegaBuild.Plan"]
        );
        Ok(output_record(0, "", ""))
    }));
    ctx.library(&argv!["OmegaBuild.Plan", "OmegaBuild.Commands"], false)?;
    assert!(ctx.library(&argv!["OmegaBuild.Typo"], false).is_err());
    Ok(())
}

/// The sources of this checkout without its build directories.
#[cfg(test)]
struct Checkout {
    _temp: tempfile::TempDir,
}

#[cfg(test)]
impl Checkout {
    fn new() -> Result<Self> {
        let temp = tempfile::tempdir()?;
        for dir in ["", "checks", "checks/mathlib"] {
            fs::create_dir_all(temp.path().join(dir))?;
            for item in fs::read_dir(path(dir))? {
                let item = item?;
                let target = temp.path().join(dir).join(item.file_name());
                if !matches!(
                    item.file_name().to_str(),
                    Some(".lake" | "checks" | "mathlib")
                ) {
                    std::os::unix::fs::symlink(item.path(), target)?
                }
            }
        }
        let root: &'static Path = Box::leak(temp.path().canonicalize()?.into());
        CHECKOUT.set(Some(root));
        Ok(Self { _temp: temp })
    }
}

#[cfg(test)]
impl Drop for Checkout {
    fn drop(&mut self) {
        CHECKOUT.set(None);
    }
}

#[test]
fn full_check_discards_the_records_of_earlier_runs() -> Result<()> {
    let _checkout = Checkout::new()?;
    let records = path(lake::RECORDS);
    for earlier in [true, false] {
        if earlier {
            fs::create_dir_all(records.join("OmegaMath"))?;
            fs::write(records.join("OmegaMath/Topic.json"), "{}")?;
            fs::write(records.join("OmegaMath/Topic.json.trace"), "{}")?;
        }
        let calls = std::rc::Rc::new(std::cell::Cell::new(0));
        let (seen, dir) = (calls.clone(), records.clone());
        mock(Box::new(move |_, _| {
            seen.set(seen.get() + 1);
            assert!(
                !dir.exists(),
                "a command ran before the records were removed"
            );
            Ok(output_record(7 << 8, "", "stop here"))
        }));
        let error = check::full(false).unwrap_err();
        assert!(error.to_string().contains("stop here"), "{error:#}");
        assert_eq!(calls.get(), 1);
        assert!(!records.exists());
    }
    Ok(())
}

#[test]
fn reduction_probes_compile_their_module_when_the_comparison_came_from_a_cache() -> Result<()> {
    let _checkout = Checkout::new()?;
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let seen = calls.clone();
    mock(Box::new(move |cmd, _| {
        seen.set(seen.get() + 1);
        if seen.get() > 1 {
            return Ok(output_record(7 << 8, "", "stop here"));
        }
        let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
        assert!(args[args.len() - 3].ends_with(".lake/omega-common.toml"), "{args:?}");
        assert_eq!(args[args.len() - 2..], ["build", "+OmegaMathlib.Data.Nat.Fib.Basic"]);
        Ok(output_record(0, "", ""))
    }));
    let error = probes::fibonacci().unwrap_err();
    assert!(error.to_string().contains("stop here"), "{error:#}");
    assert_eq!(calls.get(), 2);
    Ok(())
}

#[test]
fn library_check_compares_the_records_and_replays_a_whole_library_without_them() -> Result<()> {
    let _checkout = Checkout::new()?;
    let ctx = check::ContextData {
        env: Environment::new(),
        graph: graph(&[
            ("OmegaInit.Prelude", &[]),
            ("OmegaInit.Core", &["OmegaInit.Prelude"]),
            ("OmegaMath.Topic", &["OmegaInit.Prelude"]),
        ]),
    };
    let toolchain = tempfile::tempdir()?;
    fs::create_dir_all(toolchain.path().join("include/lean"))?;
    fs::write(toolchain.path().join("include/lean/lean.h"), "")?;
    let lib = text(path(lake::BUILD).join("lib/lean"));
    let records = path(lake::RECORDS);
    let audit = text(path(lake::AUDIT));
    let compared = args!["--library", &lib, &records, records.join("interfaces.json")];
    let replayed = args!["--exact-roots", lib];
    let one = argv![
        "OmegaMath.Topic",
        "--",
        "OmegaInit.Prelude",
        "OmegaMath.Topic"
    ];
    let all = argv![
        "OmegaInit.Core",
        "OmegaMath.Topic",
        "--",
        "OmegaInit.Core",
        "OmegaInit.Prelude",
        "OmegaMath.Topic"
    ];
    // `failing` is the checker mode that reports an error.
    for (selection, whole, failing, expected) in [
        (
            argv!["OmegaMath.Topic"].to_vec(),
            false,
            "",
            vec![[&compared[..], &one].concat()],
        ),
        (vec![], false, "", vec![[&compared[..], &all].concat()]),
        (
            vec![],
            true,
            "",
            vec![
                [&compared[..], &all].concat(),
                [&replayed[..], &all].concat(),
            ],
        ),
        (
            vec![],
            true,
            "--library",
            vec![[&compared[..], &all].concat()],
        ),
        (
            vec![],
            true,
            "--exact-roots",
            vec![
                [&compared[..], &all].concat(),
                [&replayed[..], &all].concat(),
            ],
        ),
    ] {
        let calls = std::rc::Rc::new(std::cell::RefCell::new(vec![]));
        let (seen, program) = (calls.clone(), audit.clone());
        let prefix = toolchain.path().to_owned();
        mock(Box::new(move |cmd, _| {
            let args = cmd.get_args().map(text).collect::<Vec<_>>();
            if text(cmd.get_program()) == program {
                seen.borrow_mut().push(args.clone());
                return Ok(output_record(i32::from(args[0] == failing) << 8, "", ""));
            }
            if args.iter().any(|arg| arg.ends_with(":replay")) {
                seen.borrow_mut().push(args);
                return Ok(output_record(0, "", ""));
            }
            let stdout = match args.last().unwrap().as_str() {
                "print-env0" => "LEAN=lean\0LEAN_PATH=/lib\0".into(),
                "--print-prefix" => text(&prefix),
                object if cmd.get_program() == "leanc" => {
                    fs::write(object, "")?;
                    String::new()
                }
                _ => String::new(),
            };
            Ok(output_record(0, stdout, ""))
        }));
        let result = match failing {
            // The full check asks for the whole replay and passes its error on.
            "--exact-roots" => probes::audits(&ctx),
            _ => ctx.library(&selection, whole),
        };
        assert_eq!(result.is_ok(), failing.is_empty(), "{result:?}");
        let mut calls = calls.take();
        let build = calls.remove(0);
        let roots = expected[0][4..].split(|arg| arg == "--").next().unwrap();
        for root in roots {
            assert!(build.contains(&format!("+{root}:replay")), "{build:?}")
        }
        assert!(build.contains(&"omegaTargets/interfaces".to_owned()));
        assert_eq!(calls, expected);
    }
    Ok(())
}

#[test]
fn commands_of_more_than_a_minute_are_named() {
    let command = args![
        "lake", "-d", "dir", "-f", "file", "query", "+A:lean", "+A:olean", "+B:lean"
    ];
    assert_eq!(process::duration(&command, 60), None);
    assert_eq!(
        process::duration(&command, 61).as_deref(),
        Some("Command took 61 s: lake -d dir -f file query +A:lean +A:olean")
    );
}

#[test]
fn interface_comparison_is_reused_only_while_it_covers_the_selection() -> Result<()> {
    let graph = graph(&[
        ("OmegaInit.Prelude", &[]),
        ("OmegaInit.Core", &["OmegaInit.Prelude"]),
        ("OmegaMath.Topic", &["OmegaInit.Prelude"]),
    ]);
    let temp = tempfile::tempdir()?;
    let list = temp.path().join("records/foundations.txt");
    let roots = names(&["OmegaMath.Topic"]);
    let small = "OmegaInit.Prelude\n";
    let large = "OmegaInit.Core\nOmegaInit.Prelude\n";
    // `current` is the status of a dry run, for the cases that ask for one.
    let prelude: &[&str] = &["OmegaInit.Prelude"];
    for (foundations, before, current, after) in [
        (prelude, None, None, small),
        (prelude, Some(small), None, small),
        (prelude, Some(large), Some(0), large),
        (prelude, Some(large), Some(3), small),
        (prelude, Some("OmegaInit.Core\n"), None, small),
        (
            prelude,
            Some("OmegaInit.Gone\nOmegaInit.Prelude\n"),
            None,
            small,
        ),
        // The Lake target reads the list, so a selection without foundation modules writes it too.
        (&[], None, None, ""),
        (&[], Some(""), None, ""),
    ] {
        fs::create_dir_all(list.parent().unwrap())?;
        match before {
            Some(before) => fs::write(&list, before)?,
            None => drop(fs::remove_file(&list)),
        }
        for status in [0, 1] {
            let calls = std::rc::Rc::new(std::cell::RefCell::new(vec![]));
            let seen = calls.clone();
            mock(Box::new(move |cmd, _| {
                assert_eq!(cmd.get_program(), "lake");
                let args = cmd.get_args().skip(2).map(text).collect::<Vec<_>>();
                let dry = args.contains(&"--no-build".to_owned());
                seen.borrow_mut().push(args);
                let code = if dry { current.unwrap() } else { status };
                Ok(output_record(code << 8, "", ""))
            }));
            if let Some(before) = before {
                fs::write(&list, before)?
            }
            let result = lake::build_records(
                (Path::new("records.toml"), "--packages=records.json"),
                &list,
                &graph,
                &roots,
                &names(foundations).into_iter().collect(),
            );
            assert_eq!(result.is_ok(), status == 0);
            assert_eq!(fs::read_to_string(&list)?, after);
            let configuration = ["-f", "records.toml"];
            let interfaces = "omegaTargets/interfaces";
            let mut expected = vec![];
            if current.is_some() {
                let dry = ["--packages=records.json", "--no-build", "build", interfaces];
                expected.push([&configuration[..], &dry].concat());
            }
            let replay = "+OmegaMath.Topic:replay";
            let build = ["build", "--packages=records.json", replay, interfaces];
            expected.push([&configuration[..], &build].concat());
            assert_eq!(*calls.borrow(), expected);
        }
    }
    Ok(())
}

#[test]
fn projected_frontend_keeps_unrelated_compiler_artifacts() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("strict");
    let target = temp.path().join("hosted");
    let frontend = "OmegaChecks/InitCompiler/HostedLexDefault.olean";
    let other = "OmegaChecks/InitCompiler/Other.olean";
    for dir in [&source, &target] {
        fs::create_dir_all(dir.join("OmegaChecks/InitCompiler"))?;
    }
    fs::write(source.join(frontend), "strict")?;
    fs::write(target.join(frontend), "hosted")?;
    fs::write(source.join(other), "other")?;
    link_other_roots(&source, &target)?;
    assert_eq!(bytes(target.join(frontend))?, b"hosted");
    assert_eq!(bytes(target.join(other))?, b"other");
    Ok(())
}

#[test]
fn facade_preserves_meta_imports_and_scoped_notation() -> Result<()> {
    let modules = argv![
        "OmegaInit.Data.Array.Perm",
        "OmegaInit.Data.BitVec.Basic",
        "OmegaInit.Data.String.Iter.Basic",
        "OmegaInit.Data.SInt.Package"
    ];
    let exports = json!({"imports":modules.iter().map(|name|json!([name,[["OmegaInit.Core",true],["OmegaInit.Core",false]]])).collect::<Vec<_>>(),
        "names":[],"seals":[]});
    mock(Box::new(move |cmd, input| {
        assert_eq!(cmd.get_program(), "lake");
        assert_eq!(input, None);
        Ok(output_record(0, exports.to_string(), ""))
    }));
    let generated = portable::facades("lean", Path::new("strict"), &modules, "standard")?;
    let array = &generated[&modules[0]].0;
    assert!(array.contains("public import OmegaInit.Core\npublic meta import OmegaInit.Core\n"));
    assert!(array.contains("attribute [scoped macro Array.«term_~_»]"));
    assert!(
        generated[&modules[1]]
            .0
            .contains("[scoped term_parser] _root_.BitVec.")
    );
    assert!(
        generated[&modules[2]]
            .0
            .contains("export OmegaBuild.Finite.String (_finiteToStringArray _finiteToStringList)")
    );
    assert!(
        generated[&modules[3]]
            .0
            .contains("import all Init.Data.SInt.Package")
    );
    Ok(())
}

#[test]
fn standalone_clients_default_to_their_own_import_view_and_keep_other_targets() -> Result<()> {
    let strict = "OmegaChecks.InitPort.consumers.BitVecLiterals";
    let hosted = "OmegaChecks.InitPort.consumers.IteratorTakeConsumer";
    let ctx = check::ContextData {
        env: Environment::from([
            ("LEAN".into(), "lean".into()),
            ("LEAN_PATH".into(), "stale".into()),
        ]),
        graph: graph(&[
            (strict, &["OmegaInit.Data.BitVec.Basic"]),
            (
                hosted,
                &[
                    "Init",
                    "OmegaInit.Data.Iterators.Combinators.Take",
                    "OmegaInit.Control.Id",
                ],
            ),
            ("OmegaBuild.Plan", &[]),
        ]),
    };
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let seen = calls.clone();
    mock(Box::new(move |cmd, stdin| {
        assert_eq!(stdin, None);
        let args = cmd.get_args().map(text).collect::<Vec<_>>();
        let n = seen.get();
        seen.set(n + 1);
        match n {
            0 => {
                assert_eq!(cmd.get_program(), "cargo");
                assert_eq!(
                    &args[..6],
                    [
                        "run",
                        "--locked",
                        "--manifest-path",
                        "tools/initport/Cargo.toml",
                        "--",
                        "build"
                    ]
                );
                assert_eq!(
                    &args[7..],
                    [
                        "Init.Control.Id",
                        "Init.Data.BitVec.Basic",
                        "Init.Data.Iterators.Combinators.Take"
                    ]
                );
                for owner in &args[7..] {
                    let view = if owner.contains("BitVec") {
                        "lib"
                    } else {
                        "hosted"
                    };
                    let file = at(
                        &Path::new(&args[6]).join(view),
                        &format!("Omega{owner}"),
                        "olean",
                    );
                    fs::create_dir_all(file.parent().unwrap())?;
                    fs::write(file, "module")?;
                }
            }
            1 | 2 => {
                assert_eq!(cmd.get_program(), "lean");
                let env = cmd
                    .get_envs()
                    .find(|(k, _)| *k == "LEAN_PATH")
                    .unwrap()
                    .1
                    .unwrap();
                let (client, view) = if n == 1 {
                    (strict, "lib")
                } else {
                    (hosted, "hosted")
                };
                assert!(Path::new(env).ends_with(view));
                assert_eq!(args, argv![at(&path("src"), client, "lean")]);
            }
            3 => {
                assert_eq!(cmd.get_program(), "lake");
                assert_eq!(args, argv!["build", "+OmegaBuild.Plan"]);
            }
            _ => panic!("unexpected call {cmd:?}"),
        }
        Ok(output_record(0, "", ""))
    }));
    ctx.library(&argv![strict, hosted, "OmegaBuild.Plan"], false)?;
    assert_eq!(calls.get(), 4);
    mock(Box::new(|_, _| Ok(output_record(0, "", ""))));
    assert!(
        ctx.library(&argv![strict], false)
            .unwrap_err()
            .to_string()
            .contains("missing OmegaInit.Data.BitVec.Basic")
    );
    mock(Box::new(|_, _| {
        Ok(output_record(7 << 8, "", "failed generation"))
    }));
    let failure = ctx.library(&argv![hosted], false).unwrap_err();
    assert_eq!(failure.downcast_ref::<Failure>().unwrap().0, 7);
    assert!(failure.to_string().contains("failed generation"));
    mock(Box::new(|_, _| {
        Err(std::io::Error::from(std::io::ErrorKind::TimedOut).into())
    }));
    assert!(format!("{:#}", ctx.library(&argv![hosted], false).unwrap_err()).contains("timed out"));
    Ok(())
}

#[test]
fn strict_product_only_prepares_the_measured_isolated_facet() -> Result<()> {
    let graph = graph(&[
        ("OmegaInit.Prelude", &[]),
        ("OmegaChecks.Pure", &["OmegaInit.Prelude"]),
        ("OmegaChecks.Independent", &[]),
    ]);
    assert_eq!(
        lake::strict_product_targets(&graph, &names(&["+OmegaChecks.Pure"]), false)?,
        names(&["+OmegaInit.Prelude:olean"])
    );
    assert!(lake::strict_product_targets(&graph, &names(&["+OmegaChecks.Pure"]), true)?.is_empty());
    assert!(
        lake::strict_product_targets(&graph, &names(&["+OmegaChecks.Independent"]), false)?
            .is_empty()
    );
    assert!(
        lake::strict_product_targets(&graph, &names(&["--no-build", "+OmegaChecks.Pure"]), false)?
            .is_empty()
    );
    assert!(
        lake::strict_product_targets(&graph, &names(&["+OmegaChecks.Pure:olean"]), false)?
            .is_empty()
    );
    let selected = names(&["+OmegaChecks.Pure", "+OmegaChecks.Independent"]);
    assert_eq!(
        lake::strict_isolated_targets(&graph, &selected, false),
        names(&["+OmegaChecks.Pure:olean", "+OmegaChecks.Independent:olean"])
    );
    assert!(lake::strict_isolated_targets(&graph, &selected, true).is_empty());
    assert!(lake::strict_isolated_targets(
        &graph, &names(&["--no-build", "+OmegaChecks.Pure"]), false,
    ).is_empty());
    assert!(lake::strict_isolated_targets(
        &graph, &names(&["+OmegaInit.Prelude"]), false,
    ).is_empty());
    assert_eq!(
        lake::strict_isolated_targets(&graph, &names(&["+OmegaChecks.Independent"]), false),
        names(&["+OmegaChecks.Independent:olean"])
    );
    Ok(())
}

#[test]
fn a_projection_updates_every_compiled_foundation_module() -> Result<()> {
    let temp = tempfile::tempdir()?;
    for file in [
        "OmegaInit.olean",
        "OmegaInit.olean.private",
        "OmegaMath/Old.olean",
        "OmegaMath/Old.ilean",
        "OmegaMath/Deleted.olean",
        "OmegaChecks/Mixed.olean",
    ] {
        let file = temp.path().join(file);
        fs::create_dir_all(file.parent().unwrap())?;
        fs::write(file, "compiled")?;
    }
    let compiled = hosted::compiled_modules(temp.path())?;
    assert_eq!(
        compiled,
        names(&["OmegaInit", "OmegaMath.Deleted", "OmegaMath.Old"])
    );
    let graph = graph(&[
        ("OmegaInit", &[]),
        ("OmegaMath.Used", &["OmegaInit"]),
        ("OmegaMath.Old", &["OmegaInit"]),
        ("OmegaMath.Uncompiled", &["OmegaInit"]),
        ("OmegaChecks.Mixed", &["OmegaMath.Used"]),
    ]);
    let roots = names(&["OmegaChecks.Mixed"]);
    assert_eq!(
        lake::projected(&graph, &roots, &[])?,
        names(&["OmegaMath.Used"])
    );
    assert_eq!(
        lake::projected(&graph, &roots, &compiled)?,
        names(&["OmegaMath.Old", "OmegaMath.Used"])
    );
    Ok(())
}
