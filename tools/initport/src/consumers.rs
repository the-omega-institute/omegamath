#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use coverage::{
    CHOICES, MODULE, ORDER, PROMISE, Site, TOKENS, candidate, site, string, valid_site,
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 684874d074ff2fd6f86064cd6e3777745d90f62dc504626b3acdee2343b6b311 Deserialize Lean diagnostic JSON lines from captured stdout
fn errors(output: &std::process::Output) -> Result<Vec<Value>> {
    let values = std::str::from_utf8(&output.stdout)?
        .lines()
        .map(serde_json::from_str)
        .collect::<serde_json::Result<Vec<Value>>>()?;
    Ok(values
        .into_iter()
        .filter(|v| v["severity"] == "error")
        .collect())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3933fdd2ff5e4d1ec9e95fda0a642128d2dd008cac4003e75b4a38d37236d860 Compile generated positive and negative Lean clients and check diagnostic positions
pub fn public(
    lib: &Path,
    dir: &Path,
    names: &Set<String>,
    changed: &str,
    mode: Option<&str>,
) -> Result<()> {
    for variant in ["Official", "Strict"] {
        let strict = variant == "Strict";
        let lean = || {
            let mut call = Call::new("lean");
            if strict {
                call.env("LEAN_PATH", lib);
            }
            call
        };
        lean().arg(dir.join(format!("{variant}.lean"))).run()?;
        let negative = lean()
            .arg("--json")
            .arg(dir.join(format!("{variant}{changed}.lean")))
            .output()?;
        let diagnostics = errors(&negative)?;
        let mut found = Set::new();
        for e in &diagnostics {
            let mut lines = string(e, "data").lines();
            ensure!(
                lines.next() == Some("Type mismatch"),
                "unexpected diagnostic {e}"
            );
            found.insert(
                lines
                    .next()
                    .context("missing declaration")?
                    .trim()
                    .trim_start_matches('@')
                    .to_owned(),
            );
        }
        let expected = names
            .iter()
            .map(|n| {
                if strict {
                    format!("Omega.{n}")
                } else {
                    n.clone()
                }
            })
            .collect::<Set<_>>();
        ensure!(
            accept_failure(
                !negative.status.success(),
                expected == found,
                diagnostics.len(),
                names.len()
            ),
            "{variant} did not reject every changed statement"
        );
        if mode.is_some() && (!strict || mode != Some("ordinary")) {
            let client = dir.join(format!("{variant}Ordinary.lean"));
            let negative = lean().arg("--json").arg(&client).output()?;
            let sections = fs::read_to_string(client)?
                .lines()
                .enumerate()
                .filter_map(|(i, l)| (l == "section").then_some(i + 1))
                .collect::<Vec<_>>();
            let mut rejected = Set::new();
            for e in errors(&negative)? {
                let line = e["pos"]["line"]
                    .as_u64()
                    .context("missing diagnostic position")? as usize;
                rejected.insert(sections.partition_point(|i| *i <= line));
            }
            ensure!(
                accept_failure(
                    !negative.status.success(),
                    rejected == (1..=names.len()).collect(),
                    sections.len(),
                    names.len()
                ),
                "ordinary import did not reject all clients"
            );
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2c5f3d8c66e3ee9db13cbcf7969d90b1b6aeadbfa053c54e2f24733c3d3e36ec Write compiler site lists and match generated client certificates
fn grouped(product: &Path, rows: &[Value], category: &str) -> Result<Vec<Vec<String>>> {
    let mut selected = Set::new();
    let mut grouped: Map<&str, Set<String>> = Map::new();
    for r in rows.iter().filter(|r| candidate(r, category)) {
        let (o, n) = site(r)?;
        ensure!(valid_site(&o, &n), "invalid declaration site");
        grouped
            .entry(string(r, "module"))
            .or_default()
            .insert(n.clone());
        selected.insert((o, n));
    }
    if selected.is_empty() {
        return Ok(vec![]);
    }
    let lib = product.join("lib");
    let temp = tempfile::tempdir_in(product)?;
    for (owner, names) in &grouped {
        let dir = temp.path().join(owner);
        fs::create_dir(&dir)?;
        fs::write(
            dir.join("sites.txt"),
            format!("{}\n", names.iter().cloned().collect::<Vec<_>>().join("\n")),
        )?;
    }
    let scoped = category == "scoped";
    let mut call = helper(
        false,
        if scoped {
            "ScopedConsumerCheck"
        } else {
            "PublicConsumerCheck"
        },
    );
    call.arg(&lib).arg(temp.path());
    if !scoped {
        call.arg(category);
    }
    let mut checks = lines(&call.checked()?)?;
    checks.sort();
    let mut found = Set::new();
    let mut by_mode: Map<(&str, &str), Set<String>> = Map::new();
    for c in &checks {
        ensure!(
            c.len() == if scoped { 3 } else { 2 },
            "invalid public type certificate"
        );
        let key = (c[0].clone(), c[1].clone());
        ensure!(
            selected.contains(&key) && found.insert(key),
            "unexpected public type evidence"
        );
        if scoped {
            ensure!(
                matches!(c[2].as_str(), "ordinary" | "all" | "with-collect"),
                "invalid import mode"
            );
            by_mode
                .entry((&c[0], &c[2]))
                .or_default()
                .insert(c[1].clone());
        }
    }
    if scoped {
        for ((owner, mode), names) in by_mode {
            public(
                &lib,
                &temp.path().join(owner).join(mode),
                &names,
                "Changed",
                Some(mode),
            )?;
        }
    } else {
        ensure!(
            found == selected,
            "public types do not cover requested sites"
        );
        for (owner, names) in grouped {
            public(&lib, &temp.path().join(owner), &names, "Changed", None)?;
        }
    }
    Ok(checks)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 69fbb120129dd9e40e14fad031869b950f394eadfbac496686d0cf7cf8549499 Compile list and array Fin search assertions and reject their negative variants
fn fin(product: &Path, lib: &Path) -> Result<Vec<Vec<String>>> {
    let checked = lines(&helper(false, "FinBoundCheck").arg(lib).checked()?)?;
    let temp = tempfile::tempdir_in(product)?;
    let client = temp.path().join("FinSearchClient.lean");
    for pair in &checked {
        ensure!(pair.len() == 2, "invalid Fin certificate");
        let (owner, name) = (&pair[0], &pair[1]);
        let carrier = name.split('.').next().unwrap();
        ensure!(
            matches!(carrier, "List" | "Array")
                && *owner == format!("Init.Data.{carrier}.Find")
                && *name == format!("{carrier}.findFinIdx?_eq_pmap_findIdx?"),
            "invalid finite-index certificate"
        );
        for strict in [false, true] {
            let imports = if strict {
                format!("import Omega{owner}\nopen Omega")
            } else {
                format!("import {owner}")
            };
            let header = format!(
                "module\nprelude\n{imports}\nuniverse u\nexample {{α : Type u}} {{xs : {carrier} α}} {{p : α → Bool}} :\n    Eq ({carrier}.findFinIdx? p xs) "
            );
            let endpoint = format!(
                "(Option.pmap (fun i hit => Fin.mk i (And.left (Iff.mp {carrier}.findIdx?_eq_some_iff_findIdx_eq hit))) ({carrier}.findIdx? p xs) (fun _ h => h))"
            );
            let submit = |rhs: &str| -> Result<Call> {
                fs::write(&client, format!("{header}{rhs} :=\n  @{name} α xs p\n"))?;
                let mut c = cmd!("lean", &client);
                if strict {
                    c.env("LEAN_PATH", lib);
                }
                Ok(c)
            };
            submit(&endpoint)?.run()?;
            let bad = submit("Option.none")?.output()?;
            let message =
                String::from_utf8_lossy(&[bad.stdout, bad.stderr].concat()).to_lowercase();
            ensure!(
                !bad.status.success() && message.contains("type mismatch"),
                "expected changed index result to fail for {name}"
            );
        }
    }
    Ok(checked)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 928b6c6de020725f9d4006393e66c98c73a30f93eec8b67456218d9b4953e785 Invoke the selected compiler evidence producer and decode its stdout
pub fn certificates(product: &Path, rows: &[Value], kind: &str) -> Result<Vec<Vec<String>>> {
    let lib = product.join("lib");
    let exists = |o: &str| module(&lib, &format!("Omega{o}"), "olean").is_file();
    let mut call = match kind {
        "ImportAllOriginalTypes" => {
            let names = rows
                .iter()
                .filter(|r| {
                    r["module"] == PROMISE
                        && r["matchingNameAndModule"] == true
                        && matches!(
                            string(r, "name"),
                            "IO.Promise.rec" | "IO.Promise.recOn" | "IO.Promise.casesOn"
                        )
                })
                .map(|r| string(r, "name"))
                .collect::<Vec<_>>();
            if names.is_empty() {
                return Ok(vec![]);
            }
            let output = helper(true, "PromiseAccess")
                .arg(&lib)
                .args(names.iter().map(|n| n.rsplit('.').next().unwrap()))
                .checked()?;
            let checked = lines(&output)?;
            ensure!(
                checked
                    == names
                        .iter()
                        .map(|n| vec![PROMISE, *n, TOKENS[0], TOKENS[1]])
                        .collect::<Vec<_>>(),
                "incomplete or unexpected Promise import all certificates"
            );
            return Ok(checked);
        }
        "OrderTypeDependencies" if exists(ORDER) => helper(true, "ImplicationOrderCheck"),
        "ChoiceTypeDependencies" if CHOICES.iter().any(|(o, ..)| exists(o)) => {
            helper(true, "ChoiceTypeDependencyCheck")
        }
        "EnvelopeTypeDependencies" | "EnvelopeOrderCoherence" if exists(MODULE) => {
            helper(true, "EnvelopeInstanceCheck")
        }
        "EnvelopeOrderFormations" => helper(true, "EnvelopeOrderFormation"),
        "SemiringEquations" => helper(true, "SemiringEquationsCheck"),
        "SpecifiedChoice" => helper(true, "SpecifiedChoiceCheck"),
        "RingInstanceFormations" => helper(true, "RingInstanceFormation"),
        "FinBoundTypes" if exists("Init.Data.List.Find") || exists("Init.Data.Array.Find") => {
            return fin(product, &lib);
        }
        "PointwiseOrderTypes" => {
            let mut result = vec![];
            for owner in [
                ORDER,
                "Init.Internal.Order.Lemmas",
                "Init.Internal.Order.MonadTail",
            ] {
                if !exists(owner) {
                    continue;
                }
                let temp = tempfile::tempdir_in(product)?;
                let checked = lines(
                    &helper(false, "PointwiseOrderCheck")
                        .arg(&lib)
                        .arg(owner)
                        .arg(temp.path())
                        .checked()?,
                )?;
                ensure!(
                    checked
                        .iter()
                        .all(|pair| pair.len() == 2 && pair[0] == owner),
                    "invalid pointwise certificate"
                );
                if !checked.is_empty() {
                    public(
                        &lib,
                        temp.path(),
                        &checked.iter().map(|c| c[1].clone()).collect(),
                        "Reversed",
                        None,
                    )?;
                }
                result.extend(checked);
            }
            return Ok(result);
        }
        "FiniteConsumerTypes" => return grouped(product, rows, "finite"),
        "ProjectionTypes" => return grouped(product, rows, "projection"),
        "ModuleBodyTypes" => return grouped(product, rows, "scoped"),
        "FinBoundTypes"
        | "OrderTypeDependencies"
        | "ChoiceTypeDependencies"
        | "EnvelopeTypeDependencies"
        | "EnvelopeOrderCoherence" => return Ok(vec![]),
        _ => bail!("unknown certificate type {kind}"),
    };
    call.arg(lib);
    if kind == "EnvelopeOrderCoherence" {
        call.arg("order");
    }
    lines(&call.checked()?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b6321cbae3698daff155c99a46b62a9779d55307883d1ec74255f04041ad788 Run strict Lean clients and import their proof witnesses
pub fn strict(lib: &Path, stage: &Path, inv: &build::Inventory, rows: &mut [Value]) -> Result<()> {
    let exists = |o: &str| module(lib, &format!("Omega{o}"), "olean").is_file();
    let mut choices = Map::new();
    let mut pending: Map<Site, (String, String, &str, bool)> = Map::new();
    let compile = |name: &str| -> Result<()> {
        let paths = if name == "StrictPromiseChoice" {
            std::env::join_paths([stage, lib])?
        } else {
            lib.as_os_str().to_owned()
        };
        cmd!(
            "lean",
            "-R",
            STRICT,
            "-o",
            stage.join(format!("{name}.olean")),
            Path::new(STRICT).join(format!("{name}.lean"))
        )
        .env("LEAN_PATH", paths)
        .run()
    };
    if build::has(
        inv,
        "Init.System.ST",
        "Void.mk ST.Prim.mkRef ST.Ref.ref ST.Out.val",
    ) {
        let mut owners = vec![
            "Init.System.ST",
            "Init.Control.StateRef",
            ORDER,
            "Init.Internal.Order.MonadTail",
        ];
        if build::has(inv, PROMISE, "_private.Init.System.Promise.0.IO.Promise.mk") {
            owners.push(PROMISE);
        }
        owners.retain(|o| exists(o));
        compile("StrictReferenceChoice")?;
        if owners.contains(&PROMISE) {
            compile("StrictPromiseChoice")?;
        }
        let output = stage.join("strict-reference-choice.json");
        helper(true, "ReferenceChoiceCheck")
            .arg(lib)
            .arg(stage)
            .arg(&output)
            .args(owners.iter().map(|o| format!("Omega{o}")))
            .run()?;
        let entries: Vec<(String, String, String)> = serde_json::from_value(read_json(&output)?)?;
        for (o, n, w) in entries {
            choices.insert((o, n), w);
        }
    }
    let range = [
        "Init.Data.Range.Polymorphic.NatLemmas",
        "Init.Data.Range.Polymorphic.IntLemmas",
        "Init.Omega.Constraint",
        "Init.Control.Lawful.MonadAttach.Lemmas",
        "Init.Grind.Order",
        "Init.Grind.Ordered.Linarith",
        "Init.Grind.Ring.CommSolver",
        "Init.Data.Sum.Lemmas",
        "Init.Data.Vector.Count",
        "Init.Data.Fin.Lemmas",
    ]
    .into_iter()
    .filter(|n| exists(n))
    .collect::<Vec<_>>();
    for (tool, run) in [
        (
            "StringLongestCheck",
            exists("Init.Data.String.Lemmas.Pattern.Basic"),
        ),
        ("FinFoldCheck", exists("Init.Data.Fin.Fold")),
        ("RangeIndexCheck", !range.is_empty()),
    ] {
        if !run {
            continue;
        }
        let output = stage.join(format!("{tool}.json"));
        let mut call = helper(true, tool);
        call.arg(lib);
        if tool == "StringLongestCheck" {
            compile("StrictStringLongest")?;
            call.arg(stage);
        }
        call.arg(&output);
        if tool == "RangeIndexCheck" {
            call.args(&range);
        }
        call.run()?;
        let entries: Vec<(String, String, String, String)> =
            serde_json::from_value(read_json(&output)?)?;
        for (o, n, target, proof) in entries {
            pending.insert(
                (o, n),
                (
                    target,
                    proof,
                    if tool == "RangeIndexCheck" {
                        "strictEquivalenceWitness"
                    } else {
                        "strictLogicalConsequenceWitness"
                    },
                    tool == "FinFoldCheck",
                ),
            );
        }
    }
    if build::has(inv, ORDER, "Lean.Order.admissible") {
        helper(true, "AdmissibilityCheck").arg(lib).run()?;
    }
    for row in rows {
        let key = site(row)?;
        if let Some(w) = choices.get(&key) {
            row["strictSelectionWitness"] = json!(w);
            row["strictImpliesAxiom"] = json!("Classical.choice.{1}");
        }
        if let Some((target, proof, k, fold)) = pending.remove(&key) {
            ensure!(
                row["logicalConsequence"] == target
                    && row["kind"] == "theorem"
                    && (fold || !coverage::enabled(row, "requiredBehavior")),
                "official logical consequence differs from strict proof for {key:?}"
            );
            row["strictLogicalConsequence"] = json!(target);
            row[k] = json!(proof);
        }
    }
    ensure!(
        pending.is_empty(),
        "missing official definition sites for strict consequences: {:?}",
        pending.keys()
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn accept_failure(failed: bool, all_rejected: bool, checked: usize, expected: usize) -> (ok: bool)
    ensures ok == (failed && all_rejected && checked == expected),
{
    failed && all_rejected && checked == expected
}
}
