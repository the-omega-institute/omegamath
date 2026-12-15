#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn accept_probe(success: bool, expected_success: bool, matched: bool) -> (accept: bool)
    ensures accept == ((success == expected_success) && matched),
{
    success == expected_success && matched
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use check::ContextData;
#[cfg(not(verus_keep_ghost))]
use lake::{AUDIT, BUILD};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::symlink;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub(crate) struct Fixtures {
    #[serde(rename = "FIB_ITERATOR")]
    iterator: String,
    quot: String,
    rejections: Vec<(String, String, String)>,
    exports: Vec<(String, String, bool, String)>,
    examples: Vec<(String, String, Option<String>)>,
    named: String,
    visibility: String,
    surface: Vec<(String, Names, String, Option<String>)>,
    registration: String,
    syntax: String,
    classes: Vec<(String, bool)>,
    extensions: Vec<(String, String, String)>,
    pred: String,
    names: Vec<(String, String, Option<String>)>,
    prime: String,
    fib: String,
    fib_iterator: String,
    ordinary: String,
    hosted: String,
    quotient: String,
    addition: String,
    reverse: String,
    coprime: String,
    official_import: String,
    strict_import: String,
    large_arithmetic: String,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 357bccd72943f9bbea485556a9bbfb14ff12756995e458627c11a1ca2eb3da9b Deserialize the original Lean probe data and expected rejection diagnostics.
pub(crate) fn fixtures() -> Result<Fixtures> {
    Ok(serde_json::from_str(include_str!("probes.json"))?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 816881a05cd61b3a52b622ecf81e4be86d7d26d78ae4285b52e28aad3a59a0c9 Collect both child streams and compare command status with the expected diagnostic.
fn expect(
    cmd: &[String],
    env: &Environment,
    stdin: Option<&str>,
    success: bool,
    marker: &str,
) -> Result<String> {
    let result = invoke(checkout(), cmd, Some(env), stdin, true)?;
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    ensure!(
        result.status.code().is_some()
            && accept_probe(
                result.status.success(),
                success,
                log.to_lowercase().contains(&marker.to_lowercase())
            ),
        "unexpected {cmd:?} status {} for {stdin:?}, expected success={success}, marker {marker:?}: {log}",
        result.status
    );
    Ok(log)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a3daeab85ed92dbddf3cfccfa877c0b7c95354a1280e9e43a188184f38af1112 Run a Lean source probe over stdin.
fn check(env: &Environment, source: &str, error: Option<&str>) -> Result<String> {
    expect(
        &argv![&env["LEAN"], "--stdin"],
        env,
        Some(source),
        error.is_none(),
        error.unwrap_or(""),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 941f3b4c08ee8cbe71388504ef69468b7903110e48b80b809850272ac7fb7365 Write and compile a Lean fixture under the requested artifact root.
fn compile(env: &Environment, dir: &Path, name: &str, source: &str) -> Result<()> {
    let p = at(dir, name, "lean");
    fs::create_dir_all(p.parent().unwrap())?;
    fs::write(&p, source)?;
    run(
        &argv![&env["LEAN"], "-R", dir, "-o", p.with_extension("olean"), p],
        Some(env),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary eb2531ff2f0a23ad7a2cdfc683c5a441662571a99340dc4eebe3f512940ebbe2 Invoke the exact-module auditor with a temporary Lean search path.
fn audit(
    env: &Environment,
    dir: &Path,
    name: &str,
    imports: &[String],
    with_lib: bool,
    error: Option<&str>,
) -> Result<()> {
    let mut search = text(dir);
    if with_lib {
        search.push_str(&format!(":{}", path(BUILD).join("lib/lean").display()))
    }
    let mut cmd = args![path(AUDIT), "--exact", name, search];
    cmd.extend_from_slice(imports);
    cmd.push(name.into());
    let log = expect(&cmd, env, None, error.is_none(), error.unwrap_or(""))?;
    if let Some(reason) = error {
        println!("{name}: rejected ({reason})")
    } else {
        println!("{log}")
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7de78fffb4038ddd94e5ca1c4d1e3dc585c312a6144bac4762f3b4d3795cff52 Build and compile the publication consumer.
pub fn ordinary() -> Result<()> {
    let mut build = args!["lake", "build"];
    build.extend(scope::IMPORTER.iter().map(|n| format!("+{n}")));
    run(&build, Some(&clean()))?;
    check(&environment(&argv!["lake"])?, &fixtures()?.ordinary, None)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 79d094459cf6a9089ff799a1ed54cdbe0bd73bc236bae308cc859c567e165ef8 Send reduction probes through four Lake profiles.
pub fn fibonacci() -> Result<()> {
    let data = fixtures()?;
    for (lake, public) in [
        (args!["lake"], true),
        (mathlib(&[]), true),
        (lake::layout(false, true, None)?.0, false),
        (mathlib(&argv!["-f", lake::strict()?]), false),
    ] {
        let env = environment(&lake)?;
        for header in ["", "module\n"] {
            let import = format!("{header}import {}\n", scope::FIB);
            check(&env, &format!("{import}{}", data.named), None)?;
            check(
                &env,
                &format!(
                    "{import}example (n : Omega.Nat) : Omega.Eq (Omega.Nat.fib n) ({}) := Omega.rfl\n",
                    data.iterator
                ),
                Some("Type mismatch"),
            )?;
            for k in [0, 5] {
                let n = format!("Omega.Nat.zero{}", ".succ".repeat(k));
                check(
                    &env,
                    &format!("{import}example : Omega.Eq (Omega.Nat.fib {n}) {n} := Omega.rfl\n"),
                    (!public).then_some("Type mismatch"),
                )?;
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3b8e99139bf94fd36f6cd4a85d620b58e4760de5c960c563f31d1c9f4b0c0488 Elaborate public API and representation probes in both Lean file formats.
fn representation(data: &Fixtures) -> Result<()> {
    run(
        &argv!["lake", "build", "+OmegaMathlib.Data.Nat.Fib.Basic"],
        None,
    )?;
    for lake in [
        args!["lake"],
        mathlib(&[]),
        mathlib(&argv!["-f", lake::strict()?]),
    ] {
        let env = environment(&lake)?;
        for header in ["", "module\n"] {
            for (goal, term, error) in &data.examples {
                check(
                    &env,
                    &format!(
                        "{header}import OmegaInit.Prelude\nexample {{p q : Prop}} (h : Omega.And p q) : {goal} := {term}\n"
                    ),
                    error.as_deref(),
                )?;
            }
            check(
                &env,
                &format!(
                    "{header}import {}\nexample (n : Omega.Nat) : Omega.Eq (Omega.Nat.fib n) ({}) := Omega.rfl\n",
                    scope::FIB,
                    data.iterator
                ),
                Some("Type mismatch"),
            )?;
            check(
                &env,
                &format!(
                    "{header}import OmegaInit.Prelude\nexample (a : Omega.Nat) : Omega.Eq a.pred (Omega.Nat.rec Omega.Nat.zero (fun n _ => n) a) := Omega.rfl\n"
                ),
                Some("Type mismatch"),
            )?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e8e3631acfaf2b5ae2e295c7c37ca294329bbca393ed4b8851b15b9257991d2 Build strict roots and compile export comparison fixtures.
pub fn audits(ctx: &ContextData) -> Result<()> {
    ctx.library(&[])?;
    run(
        &mathlib(&argv!["build", "+OmegaChecks.Portable.Common"]),
        None,
    )?;
    let data = fixtures()?;
    representation(&data)?;
    lake::build(&ctx.graph, &argv!["OmegaChecks.ModuleSurface"])?;
    let env = &ctx.env;
    let official = audit_environment()?;
    let hosted = environment(&mathlib(&argv!["-f", lake::strict()?]))?;
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    compile(env, dir, "OtherQuot", &data.quot)?;
    audit(
        &official,
        dir,
        "OtherQuot",
        &[],
        false,
        Some("unexpected native quotient support OtherQuot/"),
    )?;
    for (name, source, reason) in &data.rejections {
        compile(
            if name == "ImplicitInit" { &hosted } else { env },
            dir,
            name,
            source,
        )?;
        audit(
            &official,
            dir,
            name,
            &argv!["OmegaInit.Prelude"],
            true,
            Some(reason),
        )?;
    }
    admission(ctx, &official, &data)?;
    surface(env, &official, &data)?;
    let name = "ConsumerExportProbe";
    for (strict, standard, error, marker) in &data.exports {
        let strict_env = if strict.starts_with("public import Init\n") {
            &hosted
        } else {
            env
        };
        let mut cmd = args![path(AUDIT), "--consumer"];
        for (side, header, body, environment) in [
            ("strict", "module\nprelude\n", strict, strict_env),
            ("official", "module\n", standard, &official),
        ] {
            let base = dir.join(side);
            compile(environment, &base, name, &format!("{header}{body}\n"))?;
            cmd.push(format!("{}:{}", base.display(), environment["LEAN_PATH"]));
        }
        cmd.push(name.into());
        expect(&cmd, &official, None, !error, marker)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ef6a678842d6f2a63225ed41cfd2d8125a7b6370cc4d17841be965f53634e447 Compile and submit ownership, axiom and interface fixtures to the auditor.
fn admission(ctx: &ContextData, official: &Environment, data: &Fixtures) -> Result<()> {
    let env = &ctx.env;
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let prelude = "OmegaInit.Prelude";
    compile(env, dir, prelude, &data.pred)?;
    audit(
        official,
        dir,
        prelude,
        &[],
        false,
        Some(
            "invalid Lean.OLeanLevel.private natural bootstrap declaration OmegaInit.Prelude/Nat.pred",
        ),
    )?;
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    for (name, decl, reason) in &data.names {
        let marker = if name == "OmegaMath.Projective.Local" {
            "/-! Omega original. -/\n"
        } else {
            ""
        };
        let body = if decl.starts_with("axiom ") {
            ""
        } else {
            " := ∀ p : Prop, p → p"
        };
        let mut source = format!("module\nprelude\n{marker}public {decl} : Prop{body}\n");
        if let Some(field) = decl.strip_prefix("def Omega.Nat.")
            && field != "add"
        {
            source.push_str(&format!(
                "public section\nnamespace Nat\nexport Omega.Nat ({field})\nend Nat\n"
            ))
        }
        compile(env, dir, name, &source)?;
        audit(official, dir, name, &[], false, reason.as_deref())?;
    }
    // Lean resolves an entire prefix in the first matching directory. The name
    // probes above leave OmegaInit/ behind and would hide the strict Prelude.
    let certificates = tempfile::tempdir()?;
    let dir = certificates.path();
    for (name, source, error) in [
        (
            "OmegaMathlib.Data.Nat.Prime.Defs",
            &data.prime,
            "certificate statement mismatch for Omega.Nat.Prime",
        ),
        (
            scope::FIB,
            &data.fib,
            "certificate statement mismatch for Omega.Nat.fib",
        ),
        (
            scope::FIB,
            &data.fib_iterator,
            "legacy importer can unfold the hidden implementation of Omega.Nat.fib",
        ),
    ] {
        compile(env, dir, name, source)?;
        audit(official, dir, name, &argv![prelude], true, Some(error))?;
    }
    let reverse = "OmegaMathlib.Reverse";
    compile(
        env,
        dir,
        reverse,
        "module\nprelude\nimport OmegaMath.Data.Nat\n",
    )?;
    audit(
        official,
        dir,
        reverse,
        &closure(&ctx.graph, &argv!["OmegaMath.Data.Nat"])?,
        true,
        Some("forbidden strict import"),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7a5c1a29937f2ac48cffb6c6f5c2a977e782a26d6679aa4832817f9d7235aab1 Compile class metadata, alias and parser probes in temporary Lean environments.
fn surface(env: &Environment, official: &Environment, data: &Fixtures) -> Result<()> {
    for lake in [
        args!["lake"],
        mathlib(&[]),
        lake::layout(true, false, None)?.0,
    ] {
        let profile = environment(&lake)?;
        for (expression, error) in [
            ("Omega.Nat.add_comm", None),
            ("add_comm", Some("unknownIdentifier")),
        ] {
            check(
                &profile,
                &format!("{}#check {expression}\n", data.visibility),
                error,
            )?;
        }
    }
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    fs::create_dir(dir.join("OmegaInit"))?;
    for item in fs::read_dir(path(BUILD).join("lib/lean/OmegaInit"))? {
        let item = item?;
        if item.file_name().to_string_lossy().starts_with("Prelude.") {
            symlink(item.path(), dir.join("OmegaInit").join(item.file_name()))?;
        }
    }
    for (n, imports, body, error) in &data.surface {
        let mut source = String::from("module\nprelude\n");
        for dep in imports {
            source.push_str(&format!("public import {dep}\n"));
        }
        source.push_str(&format!("{body}\n"));
        compile(env, dir, n, &source)?;
        audit(official, dir, n, imports, true, error.as_deref())?;
    }
    compile(env, dir, "ClassRegistration", &data.registration)?;
    let mut extra = env.clone();
    extra.insert(
        "LEAN_PATH".into(),
        format!("{}:{}", dir.display(), env["LEAN_PATH"]),
    );
    for (profile, module, error) in [
        (&extra, "ClassRegistration", None),
        (
            official,
            "OmegaInit.Prelude",
            Some("invalid binder annotation"),
        ),
    ] {
        check(
            profile,
            &format!(
                "module\nprelude\nimport {module}\nexample [h : Omega.True] : Omega.True := h\n"
            ),
            error,
        )?;
    }
    for n in ["OmegaInit.Core", "OmegaInit"] {
        let src = at(dir, n, "lean");
        fs::write(
            &src,
            "module\nprelude\npublic import all OmegaInit.Prelude\n",
        )?;
        expect(
            &argv![&env["LEAN"], "-R", dir, src],
            env,
            None,
            false,
            "cannot use \u{60}all\u{60} with \u{60}public import\u{60}",
        )?;
    }
    let probe = dir.join("SyntaxProbe.lean");
    fs::write(&probe, &data.syntax)?;
    let classes = tempfile::tempdir()?;
    for (body, accept) in &data.classes {
        compile(
            env,
            classes.path(),
            "OmegaInit.Prelude",
            &format!("module\nprelude\n{body}\n"),
        )?;
        expect(
            &argv![
                &env["LEAN"],
                "--run",
                &probe,
                classes.path(),
                "OmegaInit.Prelude"
            ],
            env,
            None,
            *accept,
            if *accept {
                ""
            } else {
                "public class registration mismatch"
            },
        )?;
    }
    for (name, body, kind) in &data.extensions {
        compile(
            env,
            dir,
            name,
            &format!("module\nprelude\npublic import Lean\n{body}\n"),
        )?;
        expect(
            &argv![&env["LEAN"], "--run", &probe, dir, name],
            env,
            None,
            false,
            &format!("no elaboration correspondence for public {kind}"),
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 63f9234e4a9e272868b90bcbba764b9febaabddeee4b6ae5757a1f9daac9b987 Run the InitPort builder and compile its strict and hosted clients.
pub fn generated(env: &Environment) -> Result<()> {
    let data = fixtures()?;
    let temp = tempfile::tempdir()?;
    let port = temp.path().join("port");
    let (files, g) = import_graph(&env["LEAN"], &["strict/OmegaChecks/InitPort/*.lean"])?;
    let mut roots: Set = args![
        "Init.Prelude",
        "Init.Data.Function",
        "Init.Data.List.Impl",
        "Init.Data.List.TakeDrop",
        "Init.Data.Nat.Coprime"
    ]
    .into_iter()
    .collect();
    roots.extend(
        g.values()
            .flatten()
            .filter(|n| root(n) == "OmegaInit")
            .map(|n| n[5..].to_owned()),
    );
    let mut cmd = args![
        "cargo",
        "run",
        "--locked",
        "--manifest-path",
        "tools/initport/Cargo.toml",
        "--",
        "build",
        &port
    ];
    cmd.extend(roots);
    run(&cmd, None)?;
    let mut profile = env.clone();
    profile.insert("LEAN_PATH".into(), text(port.join("hosted")));
    check(&profile, &data.hosted, None)?;
    let clients = temp.path().join("clients");
    fs::create_dir(&clients)?;
    profile.insert(
        "LEAN_PATH".into(),
        format!("{}:{}", clients.display(), port.join("lib").display()),
    );
    let mut sources = Sources::new();
    for p in files.values() {
        sources.insert(
            p.file_stem().unwrap().to_string_lossy().into_owned(),
            p.clone(),
        );
    }
    let graph: Graph = files
        .iter()
        .map(|(name, p)| {
            (
                p.file_stem().unwrap().to_string_lossy().into_owned(),
                g[name]
                    .iter()
                    .filter(|n| sources.contains_key(*n))
                    .cloned()
                    .collect(),
            )
        })
        .collect();
    for n in closure(&graph, &sources.keys().cloned().collect::<Names>())? {
        let src = &sources[&n];
        run(
            &argv![
                &env["LEAN"],
                "-R",
                src.parent().unwrap(),
                "-o",
                clients.join(format!("{n}.olean")),
                src
            ],
            Some(&profile),
        )?;
    }
    run(
        &argv![
            "lean",
            "--run",
            path("src/OmegaChecks/InitPort/NativeConsumer.lean"),
            port.join("lib")
        ],
        None,
    )?;
    profile.insert("LEAN_PATH".into(), text(port.join("lib")));
    for source in [&data.quotient, &data.addition, &data.reverse] {
        check(&profile, source, None)?;
    }
    for module in ["OmegaInit.Data.List.Impl", "OmegaInit.Data.List.TakeDrop"] {
        let names = ["Omega.List.take.eq_def", "Omega.List.takeWhile.eq_def"];
        let mut source = format!("module\nprelude\nimport {module}\n");
        for name in names {
            source.push_str(&format!("#print axioms {name}\n"));
        }
        let report = check(&profile, &source, None)?;
        for name in names {
            ensure!(
                report.contains(&format!("'{name}' does not depend on any axioms")),
                "{module}: {report}"
            );
        }
    }
    let mut official = env.clone();
    official.insert("LEAN_PATH".into(), String::new());
    check(
        &official,
        &format!("{}{}", data.official_import, data.coprime),
        None,
    )?;
    for source in [&data.coprime, &data.large_arithmetic] {
        check(&profile, &format!("{}{source}", data.strict_import), None)?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b23bdf0f21a771c922fbcd1e404020de6f9c7bcc585577a879fbeae544e9592 Guard clean source edits and compare resulting artifact modification times.
pub fn incremental(ctx: &ContextData) -> Result<()> {
    let graph = &ctx.graph;
    let mut imports = Graph::new();
    for n in graph
        .keys()
        .filter(|n| foundation(n) || root(n) == "OmegaChecks")
    {
        let deps = closure(graph, std::slice::from_ref(n))?;
        if deps.iter().any(|n| foundation(n)) {
            imports.insert(n.clone(), deps.into_iter().collect());
        }
    }
    let skipped = library_mathlib_only(graph, &imports.keys().cloned().collect::<Names>())?;
    imports.retain(|n, _| !skipped.contains(n));
    let targets = scope::terminal(graph, &imports.keys().cloned().collect());
    lake::build(graph, &targets)?;
    let mut artifacts = Sources::new();
    let manifest: serde_json::Value = json(path("checks/mathlib/lake-manifest.json"))?;
    let mathlib = path(lake::MATHLIB)
        .join(
            manifest["packagesDir"]
                .as_str()
                .context("missing packages dir")?,
        )
        .join("mathlib/.lake/build/lib/lean");
    for name in imports.keys() {
        artifacts.insert(
            name.clone(),
            at(&path(BUILD).join("lib/lean"), name, "olean"),
        );
        for dep in &graph[name] {
            if root(dep) == "Mathlib" {
                artifacts.insert(dep.clone(), at(&mathlib, dep, "olean"));
            }
        }
    }
    let affected = |module: &str| {
        imports
            .iter()
            .filter(|(_, deps)| deps.contains(module))
            .map(|(n, _)| n.clone())
            .collect::<Set>()
    };
    let topic = "OmegaMath.Projective";
    for (file, old, addition, expected) in [
        (
            "src/OmegaMath/SeparateTopicProbe.lean",
            None,
            "module\nprelude\npublic import OmegaInit\n",
            Set::new(),
        ),
        (
            "src/OmegaMath/Projective.lean",
            Some("he.symm\n"),
            "he.symm.symm.symm\n",
            Set::from([topic.into()]),
        ),
        (
            "src/OmegaMath/Projective.lean",
            None,
            "\npublic theorem Omega.Projective.probe (p : Omega.Nat) : Omega.Eq p p := Omega.rfl\n",
            affected(topic),
        ),
        (
            "strict/OmegaInit/Prelude.lean",
            None,
            "\npublic theorem Omega.congrFun' {α β : Sort u} {f g : α → β} (h : Omega.Eq f g) (a : α) : Omega.Eq (f a) (g a) := Omega.congrArg (fun k : α → β => k a) h\n",
            affected("OmegaInit.Prelude"),
        ),
    ] {
        run(&argv!["git", "diff", "--quiet", "HEAD", "--", file], None)?;
        let before: Map<_, _> = artifacts
            .iter()
            .map(|(n, p)| Ok((n, p.metadata()?.modified()?)))
            .collect::<Result<_>>()?;
        let dest = path(file);
        let fresh = file.ends_with("SeparateTopicProbe.lean");
        let original = if fresh {
            String::new()
        } else {
            fs::read_to_string(&dest)?
        };
        let modified = if let Some(fragment) = old {
            ensure!(
                original.matches(fragment).count() == 1,
                "Expected one proof fragment in {file}"
            );
            original.replace(fragment, addition)
        } else {
            format!("{original}{addition}")
        };
        if fresh {
            use std::io::Write;
            fs::File::create_new(&dest)?.write_all(modified.as_bytes())?;
        } else {
            write_atomic(&dest, modified.as_bytes())?
        }
        let probe = (|| -> Result<()> {
            lake::build(graph, &targets)?;
            let mut changed = Set::new();
            for (n, p) in &artifacts {
                if p.metadata()?.modified()? != before[n] {
                    changed.insert(n.clone());
                }
            }
            ensure!(
                changed == expected,
                "{file}: rebuilt {changed:?}, expected {expected:?}"
            );
            Ok(())
        })();
        ensure!(
            fs::read_to_string(&dest)? == modified,
            "{file} changed during probe, leaving intact"
        );
        if fresh {
            fs::remove_file(dest)?
        } else {
            write_atomic(&dest, original.as_bytes())?
        }
        let recovery = lake::build(graph, &targets);
        probe?;
        recovery?;
    }
    Ok(())
}
