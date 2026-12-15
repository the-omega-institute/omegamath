use super::*;
use check::ContextData;
use lake::{AUDIT, BUILD};
use serde::Deserialize;
use std::os::unix::fs::symlink;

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
// verus-boundary 97cc21804d2c7a2aa8a6a9ddbc31945f8e1f377dfe9802a550ad7f87b6e2b20b Deserialize the original Lean probe data and expected rejection diagnostics.
pub(crate) fn fixtures() -> Result<Fixtures> {
    Ok(serde_json::from_str(include_str!("probes.json"))?)
}

// verus-boundary 0da1df2dfcde13cd399bb4ed8eea64024481a6c9913a38b879275c7f843c6ec5 Collect both child streams and compare command status with the expected diagnostic.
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
            && policy::accept_probe(
                result.status.success(),
                success,
                log.to_lowercase().contains(&marker.to_lowercase())
            ),
        "unexpected {cmd:?} status {} for {stdin:?}, expected success={success}, marker {marker:?}: {log}",
        result.status
    );
    Ok(log)
}
// verus-boundary 83c2d819068d00c4bb5e362113c9da9efb1d71cfb366874990fd9bfd3911d434 Run a Lean source probe over stdin.
fn check(env: &Environment, source: &str, error: Option<&str>) -> Result<String> {
    expect(
        &argv![&env["LEAN"], "--stdin"],
        env,
        Some(source),
        error.is_none(),
        error.unwrap_or(""),
    )
}
// verus-boundary 8e75164669a42c45201e66a0f4c8f6220a772f3108f65dfe515f42af895d221a Write and compile a Lean fixture under the requested artifact root.
fn compile(env: &Environment, dir: &Path, name: &str, source: &str) -> Result<()> {
    let p = at(dir, name, "lean");
    fs::create_dir_all(p.parent().unwrap())?;
    fs::write(&p, source)?;
    run(
        &argv![&env["LEAN"], "-R", dir, "-o", p.with_extension("olean"), p],
        Some(env),
    )
}
// verus-boundary 1e10e0ceb92f250c8766b1e3dccc341630f80a2ed5d7b66b35906dc21acb691d Invoke the exact-module auditor with a temporary Lean search path.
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

// verus-boundary ae4db1ceb3bd7b024cd4d5c2282143ac9faaf4968765756b5ee3ac2573b07abf Build and compile the publication consumer.
pub fn ordinary() -> Result<()> {
    let mut build = args!["lake", "build"];
    build.extend(scope::IMPORTER.iter().map(|n| format!("+{n}")));
    run(&build, Some(&clean()))?;
    check(&environment(&argv!["lake"])?, &fixtures()?.ordinary, None)?;
    Ok(())
}

// verus-boundary 52e12581dbda67639ff60ae25638b7cd4fdbaa5d7d460b966b17425314942a3b Send reduction probes through four Lake profiles.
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

// verus-boundary 430c0e3671c6e8d40e971e0eaab9f0fe284787b850d92d64a70ccf255b597deb Elaborate public API and representation probes in both Lean file formats.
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

// verus-boundary 65cbfce6177a9141b0ceb9c51d50974998b59781195706186d8666db6a1aa048 Build strict roots and compile export comparison fixtures.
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

// verus-boundary 7f7546a44c9a668ca50616d3a750f9d823661aa4f096bec485cd5293fcb05d77 Compile and submit ownership, axiom and interface fixtures to the auditor.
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

// verus-boundary 1b9527587fba494b9c2b8760bb87af291372ffe1782544992ffe8ae98eb574a5 Compile class metadata, alias and parser probes in temporary Lean environments.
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

// verus-boundary 40e5c79b64a8f95b193979b2714bc4a0cbf7c8fc3a01bc9fa56e092d8411a8a7 Run the InitPort builder and compile its strict and hosted clients.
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
// verus-boundary 51aedbd4ad33e915e0aaa3f96decffb32e1373a8d534904ea29797b5beb7da39 Guard clean source edits and compare resulting artifact modification times.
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
