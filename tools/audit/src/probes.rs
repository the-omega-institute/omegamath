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
use lake::{AUDIT, BUILD, RECORDS};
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
    parser_clients: Vec<(String, Option<String>)>,
    surface: Vec<(String, Names, String, Option<String>)>,
    registration: String,
    syntax: String,
    tamper: String,
    digest: String,
    records: (String, String),
    changes: Vec<(String, String, Option<String>)>,
    stored_data: Vec<(String, String, String)>,
    classes: Vec<(String, bool)>,
    extensions: Vec<(String, Names, String, String)>,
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
// verus-boundary fd0a74fc6f01f1933db228ebc37996efee2d53bee011679f233aae9fff7b3f03 Check one compiled fixture in the way that the Lake target of a strict module does.
fn record(
    env: &Environment,
    dir: &Path,
    name: &str,
    imports: &[&str],
    error: Option<&str>,
) -> Result<()> {
    let mut cmd = args![path(AUDIT), "--module", dir, dir.join("records"), name];
    cmd.extend(imports.iter().map(text));
    expect(&cmd, env, None, error.is_none(), error.unwrap_or(""))?;
    if let Some(reason) = error {
        println!("{name}: record refused ({reason})")
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f6406ece5320bbd60fc405608d7f635b2e5fcb6b6bad64a6cda3cc0e5f3af48f Serve each given content to one reader of a file through a named pipe and then leave an ordinary file.
fn successive(file: &Path, served: Vec<Vec<u8>>, last: Vec<u8>) -> Result<()> {
    use std::io::Write;
    let next = file.with_extension("next");
    run(&argv!["mkfifo", &next], None)?;
    fs::rename(&next, file)?;
    let file = file.to_owned();
    std::thread::spawn(move || -> Result<()> {
        for (i, content) in served.iter().enumerate() {
            if i + 1 < served.len() {
                run(&argv!["mkfifo", &next], None)?
            } else {
                fs::write(&next, &last)?
            }
            // Opening waits for a reader. When it has the whole content, the next file is in place.
            let mut pipe = fs::OpenOptions::new().write(true).open(&file)?;
            fs::rename(&next, &file)?;
            pipe.write_all(content)?;
        }
        Ok(())
    });
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 26f5ab7d40087d927a882aa3b6bb35fec15a99adf314bf59992c3ddf4e6b9cb4 Change compiled modules and their records and require the module check, the replay of a closure and the final comparison to refuse them.
fn records(env: &Environment, official: &Environment, data: &Fixtures) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let (base, top) = ("OmegaMath.Probe.Base", "OmegaMath.Probe.Top");
    let mut env = env.clone();
    env.insert("LEAN_PATH".into(), text(dir));
    let env = &env;
    let script = dir.join("Tamper.lean");
    fs::write(&script, &data.tamper)?;
    let build = |name: &str| {
        let source = if name == base {
            &data.records.0
        } else {
            &data.records.1
        };
        compile(env, dir, name, source)
    };
    let check = |name: &str, error: Option<&str>| {
        let imports: &[&str] = if name == base { &[] } else { &[base] };
        record(official, dir, name, imports, error)
    };
    let library = |root: &str, modules: &[&str], error: Option<&str>| {
        let mut cmd = args![
            path(AUDIT),
            "--library",
            dir,
            dir.join("records"),
            "-",
            root,
            "--"
        ];
        cmd.extend(modules.iter().map(text));
        let marker = error.unwrap_or("zero axioms, kernel replay verified");
        expect(&cmd, official, None, error.is_none(), marker)
    };
    let stale = |name: &str| format!("the record of {name} does not describe its current files");
    for name in [base, top] {
        build(name)?;
        check(name, None)?;
    }
    library(top, &[base, top], None)?;
    library(top, &[top], Some("module closure differs"))?;
    record(
        official,
        dir,
        top,
        &[],
        Some("imports OmegaMath.Probe.Base, which has no record"),
    )?;
    let tamper = |name: &str, change: &str| {
        let file = at(dir, name, "olean");
        run(
            &argv![&env["LEAN"], "--run", &script, change, name, file],
            Some(env),
        )
    };
    for (name, change, error) in &data.changes {
        tamper(name, change)?;
        let refusal = if change == "copy statement" {
            "environment already contains 'Omega.Probe.same'".into()
        } else {
            stale(name)
        };
        library(top, &[base, top], Some(&refusal))?;
        check(name, error.as_deref())?;
        build(name)?;
        check(name, None)?;
    }
    // With a wrong flag for universe parameters, `Types.{0}` and `Types.{1}` are the same type to the
    // kernel, and a later module can prove every proposition. The replay of a module and the replay
    // of a whole closure must both refuse the file.
    for (name, change, error) in &data.stored_data {
        tamper(name, change)?;
        check(name, Some(error))?;
        audit(official, dir, top, &[base.into()], false, Some(error))?;
        build(name)?;
        check(name, None)?;
    }
    // A file or the record of an import changes while the module is checked.
    let changed = Some("or the records of its imports changed during the replay");
    let file = at(dir, top, "ir");
    let original = bytes(&file)?;
    successive(&file, vec![original], b"later".into())?;
    check(top, changed)?;
    build(top)?;
    let file = at(&dir.join("records"), base, "json");
    let original = bytes(&file)?;
    successive(&file, vec![original.clone(); 2], b"later".into())?;
    check(top, changed)?;
    // Another program made the record.
    let mut other: serde_json::Value = serde_json::from_slice(&original)?;
    other["checker"] = "other".into();
    fs::write(&file, other.to_string())?;
    check(
        top,
        Some("another program made the record of OmegaMath.Probe.Base"),
    )?;
    library(base, &[base], Some(&stale(base)))?;
    fs::write(&file, original)?;
    library(top, &[base, top], None)?;
    // An import has other files than its record describes, and then a record of its own.
    let later = "theorem Omega.Probe.later : Omega.Probe.value := Omega.Probe.same\n";
    compile(env, dir, base, &format!("{}{later}", data.records.0))?;
    check(top, Some(&stale(base)))?;
    check(base, None)?;
    library(top, &[base, top], Some(&stale(top)))?;
    let above = "OmegaMath.Probe.Above";
    compile(
        env,
        dir,
        above,
        "module\nprelude\npublic import OmegaMath.Probe.Top\n",
    )?;
    let unnamed = "the record of OmegaMath.Probe.Base is not the one that its importer names";
    record(official, dir, above, &[top], Some(unnamed))?;
    check(top, None)?;
    record(official, dir, above, &[top], None)?;
    library(above, &[base, top, above], None)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6eb70c6848dd36d29d9f19cbec6d44de1a1f2d78d00bedf67b5e3cbebb4a817 Change the record of the interface comparison and the records that it is made from and require a refusal.
fn interfaces(env: &Environment, official: &Environment, data: &Fixtures) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let prelude = "OmegaInit.Prelude";
    let lib = path(BUILD).join("lib/lean");
    let original: serde_json::Value = json(path(RECORDS).join("interfaces.json"))?;
    // The record names the program, Lean and the Mathlib that made it.
    let script = dir.join("Digest.lean");
    fs::write(&script, &data.digest)?;
    let manifest = path("checks/mathlib/lake-manifest.json");
    let digests = output(
        &argv![&env["LEAN"], "--run", script, path(AUDIT), manifest],
        Some(env),
        None,
    )?;
    let digests: Vec<_> = digests.lines().collect();
    let version = output(&argv![&env["LEAN"], "--version"], Some(env), None)?;
    ensure!(
        digests == [&original["checker"], &original["manifest"]]
            && original["lean"]
                .as_str()
                .is_some_and(|lean| version.contains(&format!("version {lean},"))),
        "the interface record does not name its inputs: {original}"
    );
    let file = dir.join("interfaces.json");
    let mut others = original["modules"].clone();
    for entry in others.as_array_mut().context("invalid interface record")? {
        entry[1] = "other".into();
    }
    for (key, value) in [
        ("checker", original["checker"].clone()),
        ("checker", "other".into()),
        ("lean", "other".into()),
        ("manifest", "other".into()),
        ("modules", others),
        ("modules", serde_json::json!([])),
    ] {
        let mut changed = original.clone();
        changed[key] = value;
        fs::write(&file, changed.to_string())?;
        let good = changed == original;
        let marker = if good {
            "Omega: 1 modules"
        } else {
            "the interface record does not describe the current foundation modules"
        };
        let cmd = argv![
            path(AUDIT),
            "--library",
            &lib,
            path(RECORDS),
            &file,
            prelude,
            "--",
            prelude
        ];
        expect(&cmd, official, None, good, marker)?;
    }
    let compare = |records: &Path, module: &str, error: &str| {
        let cmd = argv![path(AUDIT), "--foundations", &lib, records, &file, module];
        expect(&cmd, official, None, false, error)
    };
    compare(
        &path(RECORDS),
        "OmegaInit.Coe",
        "the foundation modules are not closed under imports",
    )?;
    let stored = at(dir, prelude, "json");
    let original = bytes(at(&path(RECORDS), prelude, "json"))?;
    fs::create_dir_all(stored.parent().unwrap())?;
    let mut other: serde_json::Value = serde_json::from_slice(&original)?;
    other["checker"] = "other".into();
    fs::write(&stored, other.to_string())?;
    compare(
        dir,
        prelude,
        "another program made the record of OmegaInit.Prelude",
    )?;
    successive(&stored, vec![original; 2], b"later".into())?;
    compare(dir, prelude, "changed during the interface comparison")?;
    println!("Interface records: changed and incomplete records refused");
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
// verus-boundary 20647b8eb70b2d2f234c7b740948b109e76a1d7c8168881503868c2040be29cb Send reduction probes through four Lake profiles.
pub fn fibonacci() -> Result<()> {
    let data = fixtures()?;
    let common = lake::layout(false, true, None)?.0;
    // The comparison may use cached products of this profile, and then nothing was compiled in it.
    let build = argv!["build", format!("+{}", scope::FIB)];
    run(&[common.as_slice(), &build].concat(), None)?;
    for (lake, public) in [
        (args!["lake"], true),
        (mathlib(&[]), true),
        (common, false),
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
// verus-boundary 136081082beeb10a95d142eb36f64422d3d184d279c04fe30f0253a23c022082 Elaborate public API and representation probes in both Lean file formats.
fn representation(data: &Fixtures) -> Result<()> {
    for mut profile in [
        args!["lake"],
        mathlib(&[]),
        mathlib(&argv!["-f", lake::isolated()?]),
    ] {
        profile.extend(args![
            "build",
            "+OmegaMathlib.Data.Nat.Fib.Basic",
            "+OmegaInit.Data.Range.Polymorphic.GetElemTactic"
        ]);
        run(&profile, None)?;
    }
    for lake in [
        args!["lake"],
        mathlib(&[]),
        mathlib(&argv!["-f", lake::strict()?]),
    ] {
        let env = environment(&lake)?;
        run(
            &argv![
                &env["LEAN"],
                path("checks/mathlib/fixtures/range-index/Check.lean")
            ],
            Some(&env),
        )?;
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
// verus-boundary fe67d732830bdc201d7223a41fa6575c76415113927c242e155a65fa2564b738 Check the strict library with a replay of the whole closure and compile export comparison fixtures.
pub fn audits(ctx: &ContextData) -> Result<()> {
    // A release rests on this check, so its statement must not depend on the records alone.
    ctx.library(&[], true)?;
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
    record(
        &official,
        dir,
        "OtherQuot",
        &[],
        Some("unexpected native support OtherQuot/"),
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
    record(
        &official,
        dir,
        "ImplicitInit",
        &[],
        Some("forbidden strict import: ImplicitInit imports Init"),
    )?;
    records(env, &official, &data)?;
    interfaces(env, &official, &data)?;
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
// verus-boundary f4910dd0b67432a6f115ad78d417f319189d8d2ab4d5fba8d4634a5e65d7b744 Compile and submit ownership, axiom and interface fixtures to the auditor.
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
        if let Some(field) = decl.strip_prefix("def Omega.Nat.").filter(|f| *f != "add") {
            source.push_str(&format!(
                "public section\nnamespace Nat\nexport Omega.Nat ({field})\nend Nat\n"
            ))
        }
        compile(env, dir, name, &source)?;
        audit(official, dir, name, &[], false, reason.as_deref())?;
        if !basis(name) {
            record(official, dir, name, &[], reason.as_deref())?
        }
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
    )?;
    record(official, dir, reverse, &[], Some("forbidden strict import"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b9dc7bcf1fa1b82def1257798806c4bcf8c1a50f8ea94a5c060a7a06037fc12 Check standalone parser clients against a strict library.
fn parser_clients(env: &Environment, data: &Fixtures) -> Result<()> {
    for (source, error) in &data.parser_clients {
        check(env, source, error.as_deref())?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e9f096d4577c34c1d65267895e549d56f3115c30aa4bc77b60904642da01ed5e Compile class metadata, alias and parser probes in temporary Lean environments.
fn surface(env: &Environment, official: &Environment, data: &Fixtures) -> Result<()> {
    parser_clients(env, data)?;
    defeq_sites(official)?;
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
    for (name, imports, body, diagnostic) in &data.extensions {
        let imports = imports.join("\npublic import ");
        compile(
            env,
            dir,
            name,
            &format!("module\nprelude\npublic import {imports}\n{body}\n"),
        )?;
        expect(
            &argv![&env["LEAN"], "--run", &probe, dir, name],
            env,
            None,
            false,
            diagnostic,
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b4fd7aa252adec15e79e61b0b9ec45c93feb627b84f49e0dc8ec0db24becfc6a Compile duplicated Lean theorem sites and submit each pair to the declaration-site checker.
pub(crate) fn defeq_sites(env: &Environment) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let prefix = output(&argv![&env["LEAN"], "--print-prefix"], Some(env), None)?;
    let pinned = Path::new(prefix.trim()).join("lib/lean");
    fs::create_dir(dir.join("Init"))?;
    for item in fs::read_dir(&pinned)? {
        let item = item?;
        if item.file_name().to_string_lossy().starts_with("Init.") {
            symlink(item.path(), dir.join(item.file_name()))?;
        }
    }
    for item in fs::read_dir(pinned.join("Init"))? {
        let item = item?;
        symlink(item.path(), dir.join("Init").join(item.file_name()))?;
    }
    let site = |strict: bool,
                owner: &str,
                shared: bool,
                moved: bool,
                changed: bool,
                exposed: bool| {
        let (family, ns) = if strict {
            ("OmegaInit", "Omega.")
        } else {
            ("Init", "")
        };
        let binder = if changed { "y" } else { "x" };
        let mut src = String::from("module\nprelude\npublic import Init.Prelude\n");
        let name = format!("{ns}defeqSiteShared");
        if exposed {
            src.push_str(&format!("meta import Lean\nprivate theorem {name}Body (x : Nat) : Eq x x := Eq.refl _\n\
                run_cmd Lean.Elab.Command.liftCoreM do\n  let .thmInfo t ← Lean.getConstInfo ``{name}Body | throwError \"missing theorem\"\n  \
                Lean.withExporting <| Lean.addDecl (.thmDecl {{t with name := `{name}, all := [`{name}]}}) (forceExpose := true)\n"));
        } else {
            src.push_str(&format!(
                "public theorem {name} ({binder} : Nat) : Eq {binder} {binder} := Eq.refl _\n"
            ));
        }
        src.push_str(&format!(
            "public theorem {ns}defeqSiteMoved : Eq Nat.zero Nat.zero := Eq.refl _\n"
        ));
        if owner == "A" {
            src.push_str(&format!("public theorem {ns}defeqSiteWrapped (x : Nat) : (fun n : Nat => Eq n n) x := Eq.refl _\nattribute [defeq] {ns}defeqSiteWrapped\n"));
        }
        if shared {
            src.push_str(&format!("attribute [defeq] {name}\n"));
        }
        if moved {
            src.push_str(&format!("attribute [defeq] {ns}defeqSiteMoved\n"));
        }
        compile(env, dir, &format!("{family}.DefEqSite{owner}"), &src)
    };
    site(false, "A", true, true, false, true)?;
    site(false, "B", true, false, false, false)?;
    for (exposed, moved_a, shared_b, moved_b, changed, reason) in [
        (true, true, true, false, false, ""),
        (true, true, true, false, true, "incompatible theorem at"),
        (false, true, true, false, false, ""),
        (
            false,
            true,
            false,
            false,
            false,
            "tags differ in OmegaInit.DefEqSiteB",
        ),
        (
            false,
            true,
            true,
            true,
            false,
            "tags differ in OmegaInit.DefEqSiteB",
        ),
        (
            false,
            false,
            true,
            true,
            false,
            "tags differ in OmegaInit.DefEqSiteA",
        ),
        (false, true, true, false, true, "incompatible theorem at"),
    ] {
        site(true, "A", true, moved_a, false, exposed)?;
        site(true, "B", shared_b, moved_b, changed, false)?;
        expect(
            &argv![
                &env["LEAN"],
                "--run",
                path("checks/mathlib/fixtures/defeq-sites/Check.lean"),
                dir
            ],
            env,
            None,
            reason.is_empty(),
            reason,
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8aea26060d2cfdc8b8eb5bc669f3cf979068b14e5136bb830ae065d676aecf5d Run the InitPort builder and compile its strict and hosted clients.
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
        "Init.Data.Array.Extract",
        "Init.System.IOError",
        "Init.Data.Nat.Coprime",
        "Init.Grind.Annotated",
        "Init.Internal.Order.Tactic"
    ]
    .into_iter()
    .collect();
    roots.extend(
        g.values()
            .flatten()
            .filter(|n| root(n) == "OmegaInit")
            .map(|n| n[5..].to_owned()),
    );
    generate_configured(&port, roots, true)?;
    run(
        &argv![
            &env["LEAN"],
            "--run",
            path("checks/mathlib/fixtures/defeq-sites/ListTakeDrop.lean"),
            port.join("lib")
        ],
        Some(env),
    )?;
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
    parser_clients(&profile, &data)?;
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
// verus-boundary 0e7ee157fde26fe68d4229407cecf95c72e29e2988f500e78df0a9726f68585d Invoke the current InitPort builder for a sorted set of official roots.
pub fn generate(port: &Path, roots: Set) -> Result<()> {
    let mut cmd = initport();
    cmd.extend(args!["build", port]);
    cmd.extend(roots);
    run(&cmd, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f2dedff59742f7ddb95f25cf3dab268b5cdee549a47b443e7121739007771d87 Invoke the registered InitPort Cargo binary with its locked dependencies.
fn initport() -> Names {
    args!["cargo", "run", "--locked", "--manifest-path", "tools/initport/Cargo.toml", "--"]
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct GeneratedProduct {
    bundle: PathBuf,
    source: String,
    receipt_sha256: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 78dbbbe946feab011f1035920fff154cfdc09b939dbab3b4f09710c91c129007 Resolve an authorized product for the independently keyed scoped Lean view and invoke its protected admission.
fn restore_scoped(
    reader: &Path, publisher: &Path, port: &Path, roots: &Set, native_replay: bool,
) -> Result<bool> {
    let scratch = tempfile::tempdir_in(port.parent().context("missing generated product parent")?)?;
    let mut request = initport();
    request.push("generated-request".into());
    if native_replay {
        request.push("--native-replay".into());
    }
    request.extend(roots.iter().cloned());
    let requested: serde_json::Value = serde_json::from_str(&output(&request, None, None)?)?;
    let key = requested["input_sha256"].as_str().context("missing generated input digest")?;
    let fetch = argv![reader, "fetch-compiler-product", "initport", key, scratch.path()];
    let Some(product) = serde_json::from_str::<Option<GeneratedProduct>>(&output(&fetch, None, None)?)? else {
        return Ok(false);
    };
    let mut restore = initport();
    restore.extend(args![
        "restore-generated", port, "--publisher", publisher, "--bundle", &product.bundle,
        "--producer-source", &product.source, "--trusted-receipt-sha256", &product.receipt_sha256
    ]);
    if native_replay {
        restore.push("--native-replay".into());
    }
    restore.extend(roots.iter().cloned());
    run(&restore, None)?;
    Ok(true)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 171d224daaf49c2b4133ab1540b5f168adc40c79ea6b9d1c4166b3252633e15e Treat the empty cache environment value as a disabled option.
fn cache_path(value: Option<std::ffi::OsString>) -> Option<PathBuf> {
    value.filter(|value| !value.is_empty()).map(PathBuf::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e92e81edfe16876c31c8456f2c22b25923760a7728e5203ac6c84125c42c303b Resolve the configured compiler product tools. Only use the reader when its scoped credential exists.
pub fn generate_scoped(port: &Path, roots: Set) -> Result<()> {
    generate_configured(port, roots, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0dd9f78414c4f6a46389a3611a218926a1567411600555d1289630c376aff440 Resolve the configured cache tool paths and run the selected audit consumer profile.
fn generate_configured(port: &Path, roots: Set, native_replay: bool) -> Result<()> {
    let publisher = cache_path(std::env::var_os("OMEGA_COMPILER_PRODUCT_PUBLISHER"));
    let reader = std::env::var_os("OMEGA_COMPILER_PRODUCT_TOKEN")
        .filter(|token| !token.is_empty())
        .and_then(|_| cache_path(std::env::var_os("OMEGA_COMPILER_PRODUCT_READER")));
    let spool = cache_path(std::env::var_os("OMEGA_COMPILER_PRODUCT_SPOOL"));
    generate_cached(port, roots, publisher.as_deref(), reader.as_deref(), spool.as_deref(), native_replay)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b1f85fd6aabf0357a735e5373b7888482f5f8e90085b608637a70845adca60c Attempt verified scoped reuse and leave ordinary Build available when optional lookup or staging cannot proceed.
fn generate_cached(
    port: &Path, roots: Set, publisher: Option<&Path>, reader: Option<&Path>, spool: Option<&Path>,
    native_replay: bool,
) -> Result<()> {
    let Some(publisher) = publisher else {
        return generate(port, roots);
    };
    if let Some(reader) = reader {
        match restore_scoped(reader, publisher, port, &roots, native_replay) {
            Ok(true) => return Ok(()),
            Ok(false) => eprintln!("InitPort: no admitted product for the current scoped inputs"),
            Err(error) => eprintln!("InitPort cache restore unavailable: {error:#}"),
        }
    }
    let Some(spool) = spool else {
        return generate(port, roots);
    };
    if let Err(error) = fs::create_dir_all(spool) {
        eprintln!("InitPort cache spool unavailable: {error}");
        return generate(port, roots);
    }
    let bundle = spool.join("initport");
    match bundle.try_exists() {
        Ok(false) => {}
        Ok(true) => return generate(port, roots),
        Err(error) => {
            eprintln!("InitPort cache destination unavailable: {error}");
            return generate(port, roots);
        }
    }
    let mut build = initport();
    build.extend(args![
        "build", port, "--cache-publisher", publisher, "--stage-generated", bundle
    ]);
    if native_replay {
        build.push("--native-replay".into());
    }
    build.extend(roots);
    run(&build, None)
}

#[cfg(test)]
#[test]
fn disabled_or_busy_generated_cache_runs_the_original_build() -> Result<()> {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    let directory = tempfile::tempdir()?;
    let port = directory.path().join("port");
    let spool = directory.path().join("spool");
    let bundle = spool.join("initport");
    fs::create_dir_all(&bundle)?;
    let retained = bundle.join("old");
    fs::write(&retained, b"previous scoped candidate")?;
    let disabled = cache_path(Some(std::ffi::OsString::new()));
    assert!(disabled.is_none());
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed = calls.clone();
    let expected = text(&port);
    process::MOCK.with(|mock| {
        mock.replace(Some(Box::new(move |command, input| -> Result<Output> {
            assert_eq!(command.get_program(), "cargo");
            assert!(input.is_none());
            let args: Vec<_> = command.get_args().map(|value| value.to_string_lossy()).collect();
            assert_eq!(&args[5..], ["build", expected.as_str(), "Init.Prelude"]);
            observed.set(observed.get() + 1);
            Ok(Output { status: ExitStatus::from_raw(0), stdout: Vec::new(), stderr: Vec::new() })
        })));
    });
    let publisher = Some(Path::new("/approved-publisher"));
    for (publisher, spool) in [
        (disabled.as_deref(), Some(spool.as_path())),
        (publisher, disabled.as_deref()),
        (publisher, Some(spool.as_path())),
    ] {
        generate_cached(&port, Set::from(["Init.Prelude".into()]), publisher, None, spool, false)?;
    }
    process::MOCK.with(|mock| { mock.replace(None); });
    assert_eq!(calls.get(), 3);
    assert_eq!(fs::read(&retained)?, b"previous scoped candidate");
    Ok(())
}

#[cfg(test)]
#[test]
fn scoped_generated_lookup_replays_only_the_authorized_product() -> Result<()> {
    use std::os::unix::process::ExitStatusExt;
    use std::process::{ExitStatus, Output};

    let directory = tempfile::tempdir()?;
    let port = directory.path().join("port");
    let roots = Set::from(["Init.Prelude".to_owned()]);
    for (hit, native_replay) in [(false, false), (true, false), (true, true)] {
        let mut steps = 0;
        process::MOCK.with(|mock| {
            mock.replace(Some(Box::new(move |command, input| -> Result<Output> {
                assert!(input.is_none());
                let args: Vec<_> = command.get_args().map(|value| value.to_string_lossy()).collect();
                let result = match steps {
                    0 => {
                        assert_eq!(command.get_program(), "cargo");
                        let mut expected = vec!["generated-request"];
                        if native_replay {
                            expected.push("--native-replay");
                        }
                        expected.push("Init.Prelude");
                        assert_eq!(&args[5..], expected);
                        r#"{"input_sha256":"effective-key"}"#
                    }
                    1 => {
                        assert_eq!(command.get_program(), "/approved-reader");
                        assert_eq!(&args[..3], ["fetch-compiler-product", "initport", "effective-key"]);
                        if hit {
                            r#"{"bundle":"/authorized/bundle","source":"producer-sha","receipt_sha256":"trusted-digest"}"#
                        } else {
                            "null"
                        }
                    }
                    2 if hit => {
                        assert_eq!(command.get_program(), "cargo");
                        assert_eq!(args[5], "restore-generated");
                        let mut expected = vec![
                            "--publisher", "/approved-publisher", "--bundle", "/authorized/bundle",
                            "--producer-source", "producer-sha", "--trusted-receipt-sha256", "trusted-digest",
                        ];
                        if native_replay {
                            expected.push("--native-replay");
                        }
                        expected.push("Init.Prelude");
                        assert_eq!(&args[7..], expected);
                        ""
                    }
                    _ => panic!("unexpected InitPort cache operation"),
                };
                steps += 1;
                Ok(Output {
                    status: ExitStatus::from_raw(0),
                    stdout: result.as_bytes().to_vec(),
                    stderr: Vec::new(),
                })
            })));
        });
        assert_eq!(
            restore_scoped(Path::new("/approved-reader"), Path::new("/approved-publisher"),
                &port, &roots, native_replay)?,
            hit
        );
        process::MOCK.with(|mock| { mock.replace(None); });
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
