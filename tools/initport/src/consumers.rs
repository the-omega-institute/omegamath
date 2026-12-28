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
// verus-boundary 4547b427acd4e1230bd1d237e0b4d4a0a896c5e9d3fe15d38587701c3816777a Compile generated positive and negative Lean clients and check diagnostic positions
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
        if mode.is_some()
            && if mode == Some("pattern") {
                strict
            } else {
                !strict || mode != Some("ordinary")
            }
        {
            let client = if mode == Some("pattern") {
                dir.join("StrictPinned.lean")
            } else {
                dir.join(format!("{variant}Ordinary.lean"))
            };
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
// verus-boundary 9d0a128c7896304c0fe6f21eed1a185e2ef97acff229c224ac797d2b028c61f6 Write compiler site lists and match generated client certificates
fn grouped(product: &Path, rows: &[Value], category: &str) -> Result<Vec<Vec<String>>> {
    let scoped = category == "scoped";
    let mut grouped: Map<&str, Set<String>> = Map::new();
    let mut patterns = Set::new();
    for r in rows
        .iter()
        .filter(|r| candidate(r, category) || scoped && candidate(r, "pattern"))
    {
        let (o, n) = site(r)?;
        ensure!(valid_site(&o, &n), "invalid declaration site");
        grouped
            .entry(string(r, "module"))
            .or_default()
            .insert(n.clone());
        if scoped && candidate(r, "pattern") {
            patterns.insert((o, n));
        }
    }
    let mut result = Vec::new();
    for (owner, names) in grouped {
        let names: Vec<_> = names.into_iter().collect();
        for batch in names.chunks(if scoped { names.len() } else { 12 }) {
            result.extend(check_batch(product, owner, batch, category, &patterns)?);
        }
    }
    result.sort();
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e044d6d49425e6d2333f4fee02368e01e41b41946b7fad8e587a9b84edae3dae Stage one module's requested clients and consume Lean's statement checks and rejection diagnostics.
fn check_batch(
    product: &Path,
    owner: &str,
    names: &[String],
    category: &str,
    patterns: &Set<Site>,
) -> Result<Vec<Vec<String>>> {
    let selected: Set<Site> = names
        .iter()
        .map(|n| (owner.to_owned(), n.clone()))
        .collect();
    let lib = product.join("lib");
    let temp = tempfile::tempdir_in(product)?;
    let dir = temp.path().join(owner);
    fs::create_dir(&dir)?;
    fs::write(dir.join("sites.txt"), format!("{}\n", names.join("\n")))?;
    let matcher = dir.join("PatternTransport");
    let matched: Set<String> = selected
        .intersection(patterns)
        .map(|(_, n)| n.clone())
        .collect();
    if !matched.is_empty() {
        fs::create_dir(&matcher)?;
        fs::write(
            matcher.join("sites.txt"),
            format!(
                "{}\n",
                matched.iter().cloned().collect::<Vec<_>>().join("\n")
            ),
        )?;
        fs::write(
            matcher.join("Official.lean"),
            fs::read_to_string(here("consumers/PatternTransport.lean"))? + "\n",
        )?;
        for variant in ["OfficialChanged", "Strict", "StrictChanged", "StrictPinned"] {
            let prefix = if variant.starts_with("Strict") {
                "Omega"
            } else {
                ""
            };
            fs::write(
                matcher.join(format!("{variant}.lean")),
                format!(
                    "module\nprelude\nimport {prefix}{owner}\nset_option linter.unusedVariables false\n"
                ),
            )?;
        }
    }
    let scoped = category == "scoped";
    let mut call = helper(
        true,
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
            selected.contains(&key) && !patterns.contains(&key) && found.insert(key),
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
        if !matched.is_empty() {
            public(&lib, &matcher, &matched, "Changed", Some("pattern"))?;
        }
        if dir.join("SliceTransportCases").is_file() {
            let path = dir.join("SliceTransport.lean");
            fs::write(
                &path,
                fs::read_to_string(here("consumers/SliceTransport.lean"))?
                    + "\n"
                    + &fs::read_to_string(dir.join("SliceTransportCases"))?,
            )?;
            cmd!("lean", path).run()?;
        }
        for ((owner, mode), names) in by_mode {
            public(
                &lib,
                &temp.path().join(owner).join(mode),
                &names,
                "Changed",
                Some(mode),
            )?;
        }
        for (module, client, required) in [
            (
                "Init.Data.Array.Sort.Lemmas",
                "SubarrayMergeSort",
                &["Subarray.toList_mergeSort"][..],
            ),
            (
                "Init.Data.Slice.Array.Lemmas",
                "SubarrayIndex",
                &[
                    "Subarray.getElem_toList",
                    "Subarray.getElem_eq_getElem_toList",
                ][..],
            ),
        ] {
            if module == owner
                && required
                    .iter()
                    .all(|n| found.contains(&(owner.into(), (*n).into())))
            {
                let source = fs::read_to_string(here(&format!("consumers/{client}.lean")))?;
                let path = dir.join(format!("{client}.lean"));
                fs::write(&path, source.replace("import OmegaInit.", "import Init."))?;
                cmd!("lean", &path).run()?;
                fs::write(&path, source)?;
                cmd!("lean", &path).env("LEAN_PATH", &lib).run()?;
            }
        }
    } else {
        ensure!(
            found == selected,
            "public types do not cover requested sites"
        );
        public(
            &lib,
            &dir,
            &names.iter().cloned().collect(),
            "Changed",
            None,
        )?;
    }
    Ok(checks)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b6669f6d5e84987cce513a407c497e44a59f24ab7f80085097c313b943a30c89 Compile list and array Fin search assertions and reject their negative variants
fn fin(product: &Path, lib: &Path) -> Result<Vec<Vec<String>>> {
    let checked = lines(&helper(true, "FinBoundCheck").arg(lib).checked()?)?;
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
                format!("import Omega{owner}\nnamespace Omega")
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
// verus-boundary 239b27eb7f2eaa4bab5170a380675dc544f25dd53ed6aada3ed9bfc4f9467dd0 Invoke the selected compiler evidence producer and decode its stdout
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
                    &helper(true, "PointwiseOrderCheck")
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
// verus-boundary c173b6fd093178d2c52d479c7b7a2b14002b9fd5fa1b40f0add1d9063c8d3c5d Run strict Lean clients and import their proof witnesses
pub fn strict(
    lib: &Path,
    stage: &Path,
    inv: &build::Inventory,
    rows: &mut [Value],
) -> Result<Vec<Vec<String>>> {
    let exists = |o: &str| module(lib, &format!("Omega{o}"), "olean").is_file();
    let mut choices = Map::new();
    let mut pending: Map<Site, (String, String, &str)> = Map::new();
    let mut selectors: Vec<Vec<String>> = Vec::new();
    let mut patterns = Map::new();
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
            ensure!(
                choices.insert((o, n), w).is_none(),
                "duplicate strict reference choice"
            );
        }
    }
    let range = [
        "Init.Data.Range.Polymorphic.NatLemmas",
        "Init.Data.Range.Polymorphic.IntLemmas",
        "Init.Omega.Constraint",
        "Init.Control.Lawful.MonadAttach.Lemmas",
        "Init.Grind.Offset",
        "Init.Grind.Order",
        "Init.Grind.Ordered.Linarith",
        "Init.Grind.Ring.CommSolver",
        "Init.Data.Sum.Lemmas",
        "Init.Data.Vector.Count",
        "Init.Data.Fin.Lemmas",
        "Init.Data.BitVec.Lemmas",
        "Init.Data.Int.Linear",
        "Init.Data.Range.Polymorphic.Lemmas",
        "Init.Data.Array.Monadic",
        "Init.Data.Array.OfFn",
        "Init.Data.List.OfFn",
        "Init.Data.List.FinRange",
        "Init.Data.String.Lemmas.Iterate",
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
        let mut result = read_json(&output)?;
        if tool == "StringLongestCheck" {
            selectors = serde_json::from_value(result["selectors"].take())?;
            ensure!(
                complete_pattern_results(
                    selectors.len(),
                    result["statements"]
                        .as_array()
                        .context("missing string statements")?
                        .len()
                ),
                "incomplete StringLongestCheck statements or conditional selector proofs"
            );
            for fields in &selectors {
                ensure!(fields.len() == 5, "invalid string selector evidence");
                let key = (fields[0].clone(), fields[1].clone());
                ensure!(
                    patterns.insert(key, json!(fields[2..])).is_none(),
                    "duplicate string selector"
                );
            }
            result = result["statements"].take();
        }
        let entries: Vec<(String, String, String, String)> = serde_json::from_value(result)?;
        for (o, n, target, proof) in entries {
            ensure!(
                pending
                    .insert(
                        (o, n),
                        (
                            target,
                            proof,
                            if tool == "RangeIndexCheck" {
                                "strictEquivalenceWitness"
                            } else {
                                "strictLogicalConsequenceWitness"
                            },
                        ),
                    )
                    .is_none(),
                "duplicate strict consequence in {tool}"
            );
        }
    }
    let mut request = Vec::new();
    let mut subjects = Map::new();
    let full = lib.join("OmegaInit.olean").is_file();
    let finite_range = "Init.Data.Range.Polymorphic.Fin";
    for r in rows.iter() {
        if r["matchingNameAndModule"] == true
            || r["logicalConsequence"] != "funext"
            || coverage::enabled(r, "requiredBehavior")
        {
            continue;
        }
        let key = site(r)?;
        if pending
            .get(&key)
            .is_some_and(|entry| entry.2 == "strictLogicalConsequenceWitness")
        {
            continue;
        }
        let witness = r["logicalConsequenceWitness"]
            .as_str()
            .context("missing funext witness")?;
        let family = witness.rsplit('.').nth(1).unwrap_or_default();
        if !full
            && !(exists(&key.0)
                && (matches!(
                    family,
                    "ArrayLoopCongruence" | "MonadicTraversal" | "IteratorLoopCongruence"
                ) || family == "RangeCongruence" && exists(finite_range)))
        {
            continue;
        }
        request.push(json!([key.0, key.1, witness]));
        ensure!(
            subjects.insert(key, format!("Omega.{witness}")).is_none(),
            "duplicate funext request"
        );
    }
    let mut orders = Map::new();
    if !request.is_empty() {
        let mut owners: Set<_> = subjects
            .keys()
            .map(|(owner, _)| format!("Omega{owner}"))
            .collect();
        if full {
            owners = Set::from(["OmegaInit".to_owned()]);
        } else if owners.contains("OmegaInit.Data.Range.Polymorphic.Lemmas") {
            owners.insert(format!("Omega{finite_range}"));
        }
        let input = stage.join("function-extensionality-sites.json");
        let output = stage.join("strict-function-extensionality.json");
        write_json(&input, json!(request))?;
        helper(true, "FunctionExtensionalityCheck")
            .arg(lib)
            .arg(input)
            .arg(&output)
            .args(owners)
            .run()?;
        let result: Vec<Vec<String>> = serde_json::from_value(read_json(&output)?)?;
        for fields in result {
            let [owner, name, target, proof, rest @ ..] = fields.as_slice() else {
                bail!("truncated funext result")
            };
            let key = (owner.clone(), name.clone());
            let requested = subjects.remove(&key).context("unexpected funext site")?;
            let parameter = match rest {
                [] => "",
                [p] if !p.is_empty() => p.as_str(),
                _ => bail!("invalid funext parameters at {key:?}"),
            };
            ensure!(
                target == "funext" && funext_witness(owner, name, proof, parameter, &requested),
                "invalid funext proof at {key:?}"
            );
            if rest.is_empty() {
                pending.entry(key).or_insert((
                    target.clone(),
                    proof.clone(),
                    "strictLogicalConsequenceWitness",
                ));
            } else {
                orders.insert(
                    key,
                    json!({"parameter":parameter,"target":target,"witness":proof}),
                );
            }
        }
        ensure!(
            subjects.is_empty(),
            "missing strict funext proofs: {subjects:?}"
        );
    }
    if build::has(inv, ORDER, "Lean.Order.admissible") {
        helper(true, "AdmissibilityCheck").arg(lib).run()?;
    }
    for row in rows {
        let key = site(row)?;
        if let Some(evidence) = patterns.remove(&key) {
            row["strictPatternSelectorConsequence"] = evidence;
        }
        if let Some(order) = orders.remove(&key) {
            row["strictOrderParameterizedConsequence"] = order;
        }
        if let Some(w) = choices.remove(&key) {
            row["strictSelectionWitness"] = json!(w);
            row["strictImpliesAxiom"] = json!("Classical.choice.{1}");
        }
        if let Some((target, proof, k)) = pending.remove(&key) {
            ensure!(
                strict_consequence(
                    row["kind"] == "theorem",
                    row["logicalConsequence"] == target,
                    coverage::enabled(row, "requiredBehavior"),
                    row["unconditionalLogicalConsequence"] == target,
                    coverage::enabled(row, "unconditionalLogicalConsequenceWitness")
                ) && !proof.is_empty(),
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
    ensure!(
        choices.is_empty() && patterns.is_empty() && orders.is_empty(),
        "unmatched strict evidence"
    );
    Ok(selectors)
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
// Both directions have a success and failure selector. The four direct
// implications are reported separately by StringLongestCheck.
pub fn complete_pattern_results(selectors: usize, statements: usize) -> (complete: bool)
    ensures complete == (selectors == 4 && statements == 4),
{
    selectors == 4 && statements == 4
}

pub fn funext_witness(owner: &str, name: &str, witness: &str, parameter: &str, requested: &str) -> (ok: bool)
    ensures
        ok == (if name@ == "Lean.Order.instMonoBindReaderT"@ {
            owner@ == "Init.Internal.Order.Basic"@ && parameter@ == "Lean.Order.instPartialOrderReaderT"@ &&
                witness@ == "Omega.OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedReader"@
        } else if name@ == "Lean.Order.instMonoBindStateT"@ {
            owner@ == "Init.Internal.Order.Basic"@ && parameter@ == "Lean.Order.instPartialOrderStateT"@ &&
                witness@ == "Omega.OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedState"@
        } else { parameter@ == ""@ && witness@ == requested@ }),
{
    if name == "Lean.Order.instMonoBindReaderT" {
        owner == "Init.Internal.Order.Basic" && parameter == "Lean.Order.instPartialOrderReaderT" &&
            witness == "Omega.OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedReader"
    } else if name == "Lean.Order.instMonoBindStateT" {
        owner == "Init.Internal.Order.Basic" && parameter == "Lean.Order.instPartialOrderStateT" &&
            witness == "Omega.OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedState"
    } else { parameter == "" && witness == requested }
}

pub fn strict_consequence(theorem: bool, primary: bool, premise: bool, direct: bool, witness: bool) -> (ok: bool)
    ensures ok == (theorem && ((primary && !premise) || (direct && witness))),
{
    theorem && ((primary && !premise) || (direct && witness))
}

pub fn accept_failure(failed: bool, all_rejected: bool, checked: usize, expected: usize) -> (ok: bool)
    ensures ok == (failed && all_rejected && checked == expected),
{
    failed && all_rejected && checked == expected
}
}
