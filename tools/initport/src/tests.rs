#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
/// A full publication cannot omit reporting, even in isolated mode.
fn full_publication_requires_report(isolated: bool, hosted: bool) {
    let published = crate::publish(true, false, isolated, hosted);
    assert(!published);
}

/// A broken stdin pipe cannot mask the original failed process.
fn preserve_command_failure(write_failed: bool) {
    let propagate = crate::command::propagate_write_error(false, write_failed);
    assert(!propagate);
}
}

#[cfg(test)]
use super::*;
#[test]
fn failed_child_diagnostic_takes_priority_over_a_broken_input_pipe() {
    assert!(!command::propagate_write_error(false, true));
    assert!(!command::propagate_write_error(false, false));
    assert!(command::propagate_write_error(true, true));
    assert!(!command::propagate_write_error(true, false));
}

#[test]
fn no_partial_publication() {
    for mask in 0..16 {
        let [full, report, isolated, hosted] = [1, 2, 4, 8].map(|bit| mask & bit != 0);
        assert_eq!(
            publish(full, report, isolated, hosted),
            (!full || report) && (isolated || hosted)
        );
    }
}
#[test]
fn unsafe_boundary_never_counts_as_safe_reduction() {
    assert_eq!(
        policy::classify(false, false, true, true, false, false, false),
        policy::Coverage::Unresolved
    );
    assert_eq!(
        policy::classify(false, false, true, false, false, false, false),
        policy::Coverage::Reduction
    );
}

#[cfg(test)]
use coverage::check;
#[cfg(test)]
use std::cell::RefCell;
#[cfg(test)]
use std::os::unix::process::ExitStatusExt;
#[cfg(test)]
use std::process::{ExitStatus, Output};

#[cfg(test)]
thread_local! {
    pub(super) static CALLS: RefCell<Vec<Vec<String>>> = const { RefCell::new(Vec::new()) };
    static INPUTS: RefCell<Vec<(Option<PathBuf>, Option<String>)>> = const { RefCell::new(Vec::new()) };
    static RESULTS: RefCell<std::collections::VecDeque<Result<Output>>> = const { RefCell::new(std::collections::VecDeque::new()) };
    static LEAN_INVENTORY: RefCell<Option<Value>> = const { RefCell::new(None) };
}

#[cfg(test)]
pub fn mock(call: &Call) -> Result<Output> {
    let mut args = vec![call.command.get_program().to_string_lossy().to_string()];
    args.extend(
        call.command
            .get_args()
            .map(|a| a.to_string_lossy().to_string()),
    );
    if args
        .get(6)
        .is_some_and(|s| s == "src/OmegaChecks/InitPort/../InitInventory.lean")
    {
        assert_eq!(
            &args[..6],
            ["lake", "-d", "checks/mathlib", "env", "lean", "--run"]
        );
        let inventory = LEAN_INVENTORY.take().expect("unexpected inventory request");
        fs::write(&args[8], serde_json::to_vec(&inventory)?)?;
    }
    CALLS.with_borrow_mut(|c| c.push(args));
    let lean_path = call
        .command
        .get_envs()
        .find(|(k, _)| *k == "LEAN_PATH")
        .and_then(|(_, v)| v.map(PathBuf::from));
    INPUTS.with_borrow_mut(|c| c.push((lean_path, call.stdin.clone())));
    RESULTS.with_borrow_mut(|r| r.pop_front().expect("unexpected external command"))
}
#[cfg(test)]
pub(super) fn response(exit: i32, stdout: &str) {
    RESULTS.with_borrow_mut(|r| {
        r.push_back(Ok(Output {
            status: ExitStatus::from_raw(exit << 8),
            stdout: stdout.as_bytes().to_vec(),
            stderr: if exit == 0 {
                vec![]
            } else {
                b"diagnostic".to_vec()
            },
        }))
    });
}

#[test]
fn command_failure_reports_argv_and_status_without_environment() {
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("audit.txt");
    let mut call = Call::new("omegaAudit");
    call.arg("--exact-roots");
    call.command
        .env_clear()
        .env("DIAGNOSTIC_FIXTURE", "synthetic-private-value");

    response(7, "compiler output\n");
    let error = call.log(&log).unwrap_err().to_string();
    assert!(error.contains("omegaAudit"), "missing program");
    assert!(error.contains("--exact-roots"), "missing argument");
    assert!(error.contains("exit status: 7"), "missing exit code");
    assert!(
        !error.contains("DIAGNOSTIC_FIXTURE"),
        "logged environment key"
    );
    assert!(
        !error.contains("synthetic-private-value"),
        "logged environment value"
    );
    assert_eq!(
        fs::read_to_string(&log).unwrap(),
        "compiler output\ndiagnostic"
    );

    response(8, "compiler output\n");
    let error = call.checked().unwrap_err().to_string();
    assert!(error.contains("compiler output"), "missing stdout");
    assert!(error.contains("diagnostic"), "missing stderr");
    assert!(error.contains("exit status: 8"), "missing exit code");
    assert!(
        !error.contains("DIAGNOSTIC_FIXTURE"),
        "logged environment key"
    );
    assert!(
        !error.contains("synthetic-private-value"),
        "logged environment value"
    );
}

#[cfg(test)]
fn row(owner: &str, name: &str, extra: Value) -> Value {
    let matched = extra["matchingNameAndModule"] == true;
    let mut r = json!({"module":owner,"name":name,"kind":"theorem","unsafe":false,"partial":false,
        "strictUnsafe":false,"strictPartial":false,"matchingNameAndModule":matched,
        "strictModule":if matched{Some(format!("Omega{owner}"))}else{None},
        "originalTypeChecked":matched,"originalTypeGap":null,"impliesAxiom":null,"reductionWitness":null});
    r.as_object_mut()
        .unwrap()
        .extend(extra.as_object().unwrap().clone());
    r
}
#[cfg(test)]
fn data(rows: Vec<Value>) -> Value {
    let modules = rows
        .iter()
        .map(|r| r["module"].as_str().unwrap())
        .collect::<Set<_>>();
    json!({"modules":modules,"schemaVersion":6,"declarations":rows,"summary":{
        "declarations":rows.len(),"matchingNameAndModule":rows.iter().filter(|r|r["matchingNameAndModule"]==true).count(),
        "originalTypesChecked":rows.iter().filter(|r|r["originalTypeChecked"]==true).count(),
        "directAxioms":rows.iter().filter(|r|r["kind"]=="axiom").count()}})
}
#[cfg(test)]
fn certified(r: Value, key: &str, fields: Value) -> Value {
    let mut tuple = vec![r["module"].clone(), r["name"].clone()];
    tuple.extend(fields.as_array().unwrap().iter().cloned());
    let mut data = data(vec![r]);
    data[format!("certified{key}")] = json!([tuple]);
    for (k, field) in coverage::COUNTS {
        if k == key {
            data["summary"][field] = json!(1);
        }
    }
    data
}
#[cfg(test)]
fn assert_cert(data: &Value, key: &str, missing: usize) {
    assert_eq!(check(data).unwrap().unresolved.len(), missing);
    let key = format!("certified{key}");
    let mut bad = data.clone();
    let cert = &data[&key][0];
    for changed in [
        json!([]),
        json!([cert, cert]),
        json!([["Init.Fake", "elsewhere"]]),
    ] {
        bad[&key] = changed;
        assert!(check(&bad).is_err(), "accepted invalid coverage evidence");
    }
    for i in 0..cert.as_array().unwrap().len() {
        bad[&key] = data[&key].clone();
        bad[&key][0][i] = json!("other");
        assert!(check(&bad).is_err(), "accepted a modified evidence field");
    }
}
#[cfg(test)]
fn verify(v: &Value) -> Result<()> {
    report::verify(v, Path::new("product"), &check(v)?)
}
#[test]
fn duplicate_names_are_distinct_physical_sites() {
    let d = data(vec![
        row("Init.A", "a", json!({"kind":"axiom"})),
        row("Init.A", "t", json!({"matchingNameAndModule":true})),
        row("Init.B", "t", json!({"axioms":["propext"]})),
        row(
            "Init.C",
            "t",
            json!({"impliesAxiom":"propext","reductionWitness":"proof"}),
        ),
        row("Init.D", "q", json!({"kind":"quotientPrimitive"})),
    ]);
    let checked = check(&d).unwrap();
    assert_eq!(checked.reductions, 1);
    assert_eq!(
        checked.unresolved,
        [("Init.B".into(), "t".into()), ("Init.D".into(), "q".into())]
    );
    assert_eq!(
        checked.totals,
        json!({"publicNonAxioms":4,"callableAtOriginalType":1,"certifiedExceptions":1,"unresolved":2})
    );
    assert!(verify(&d).unwrap_err().to_string().contains("2 unresolved"));
    CALLS.with_borrow(|calls| assert!(calls.is_empty()));
}
#[test]
fn reduction_without_a_strict_declaration_cannot_claim_an_original_type() {
    let d = data(vec![row(
        "Init.Core",
        "eqProof",
        json!({"impliesAxiom":"propext","reductionWitness":"proof"}),
    )]);
    let checked = check(&d).unwrap();
    assert_eq!(checked.reductions, 1);
    assert_eq!(checked.totals["callableAtOriginalType"], 0);
    assert_eq!(checked.totals["certifiedExceptions"], 1);
    for (field, claim) in [
        ("originalTypeChecked", json!(true)),
        ("originalTypeChecked", Value::Null),
        (
            "originalTypeGap",
            json!("missing type dependencies: Omega.Eq"),
        ),
    ] {
        // The summary still correctly reports zero matched sites and zero original types.
        let mut bad = d.clone();
        bad["declarations"][0][field] = claim;
        match check(&bad) {
            Ok(accepted) => panic!(
                "accepted {field} on an absent strict site: {}",
                accepted.totals
            ),
            Err(err) => assert!(err.to_string().contains("Init.Core/eqProof"), "{err}"),
        }
    }
}
#[test]
fn reject_duplicate_truncated_and_empty_inventory() {
    let r = row("Init.A", "found", json!({"matchingNameAndModule":true}));
    assert!(check(&data(vec![])).is_err());
    assert!(check(&data(vec![r.clone(), r.clone()])).is_err());
    for k in [
        "declarations",
        "matchingNameAndModule",
        "directAxioms",
        "originalTypesChecked",
    ] {
        let mut bad = data(vec![r.clone()]);
        bad["summary"][k] = json!(2);
        assert!(check(&bad).is_err());
    }
}
#[test]
fn published_unresolved_sites_match_the_gate_even_after_the_first_three_examples() -> Result<()> {
    for complete in [false, true] {
        let tmp = tempfile::tempdir()?;
        let product = tmp.path();
        fs::write(product.join("inventory.jsonl"), "")?;
        fs::write(product.join("interface-rejections.jsonl"), "")?;
        let mut rows = vec![
            row("Init.A", "t", json!({"matchingNameAndModule":true})),
            row(
                "Init.B",
                "t",
                json!({"impliesAxiom":"propext","reductionWitness":"proof"}),
            ),
            row("Init.C", "ax", json!({"kind":"axiom"})),
        ];
        let mut expected = Vec::new();
        if !complete {
            for owner in ["Init.C", "Init.D", "Init.E", "Init.F"] {
                rows.push(row(owner, "t", json!({})));
                expected.push((owner, "t"));
            }
        }
        let mut source = data(rows);
        source["unresolvedSites"] = json!([["Init.A", "stale"]]);
        LEAN_INVENTORY.set(Some(source));
        // Build and inventory, four Lean certificate commands, then replay if eligible.
        for _ in 0..if complete { 9 } else { 6 } {
            response(0, "");
        }
        let result = report::report(product, true);
        if complete {
            result?;
        } else {
            let err = result.unwrap_err().to_string();
            assert!(err.contains("4 unresolved"), "{err}");
            assert!(
                err.contains("Init.C/t") && !err.contains("Init.F/t"),
                "{err}"
            );
        }
        let published = read_json(&product.join("init-inventory.json"))?;
        assert_eq!(published["unresolvedSites"], json!(expected));
        assert_eq!(
            published["summary"]["coverage"]["unresolved"],
            expected.len()
        );
        assert_eq!(published["summary"]["coverage"]["certifiedExceptions"], 1);
        let gaps = fs::read_to_string(product.join("init-gaps.tsv"))?;
        assert!(gaps.contains("Init.B\tt\t"));
        for (owner, name) in expected {
            assert!(gaps.contains(&format!("{owner}\t{name}\t")));
        }
        CALLS.with_borrow_mut(|calls| {
            assert_eq!(calls.len(), if complete { 9 } else { 6 });
            assert_eq!(Path::new(&calls[1][7]), product.join("lib"));
            calls.clear();
        });
    }
    Ok(())
}
#[test]
fn completion_replays_exact_roots_and_rejects_failed_audit() {
    let d = data(vec![
        row("Init.Core", "x", json!({"matchingNameAndModule":true})),
        row(
            "Init.Extra",
            "f",
            json!({"impliesAxiom":"propext","reductionWitness":"proof"}),
        ),
    ]);
    for code in [0, 2] {
        response(0, "");
        response(0, "");
        response(code, "kernel");
        let result = verify(&d);
        if code == 0 {
            result.unwrap();
        } else {
            let err = result.unwrap_err().to_string();
            assert!(err.contains("diagnostic") && err.contains("kernel") && err.contains("2"));
        }
        CALLS.with_borrow_mut(|calls| {
            assert_eq!(calls.len(), 3);
            assert_eq!(
                calls[1],
                [
                    "lake",
                    "-d",
                    "checks/mathlib",
                    "env",
                    "lean",
                    "--run",
                    "src/OmegaChecks/InitPort/ExportAxioms.lean",
                    "--check",
                    "product/lib",
                    "OmegaInit.Core",
                    "OmegaInit.Extra"
                ]
            );
            assert_eq!(
                &calls[2][5..],
                [
                    "--exact-roots",
                    "product/lib",
                    "OmegaInit.Core",
                    "OmegaInit.Extra",
                    "--",
                    "OmegaInit.Core",
                    "OmegaInit.Extra"
                ]
            );
            calls.clear();
        });
    }
}
#[test]
fn safety_signatures_and_specialized_gaps_stop_replay() {
    for field in [
        "strictUnsafe",
        "unsafe",
        "partial",
        "strictPartial",
        "strictNativeSignature",
    ] {
        let mut d = data(vec![row(
            "Init.Core",
            "found",
            json!({"matchingNameAndModule":true}),
        )]);
        d["declarations"][0][field] = json!(field != "strictNativeSignature");
        assert!(
            verify(&d)
                .unwrap_err()
                .to_string()
                .contains("Init.Core/found")
        );
    }
    let d = data(vec![row(
        "Init.Data.Erased",
        "Erased.out_mk",
        json!({"matchingNameAndModule":true,"originalTypeChecked":false,"originalTypeGap":"missing type dependencies: Omega.Erased.out"}),
    )]);
    assert_eq!(check(&d).unwrap().unresolved.len(), 1);
    assert!(verify(&d).is_err());
    CALLS.with_borrow(|calls| assert!(calls.is_empty()));
}
#[test]
fn requires_pinned_unsafe_cast_and_unsafe_is_never_safe_reduction() {
    let mut cast = row(
        "Init.Prelude",
        "unsafeCast",
        json!({"kind":"definition","unsafe":true,"impliesAxiom":"sorryAx","reductionWitness":"proof"}),
    );
    assert!(check(&data(vec![cast.clone()])).is_err());
    cast["kernelReductionAxiom"] = json!("lcProof");
    let mut x = row("Init.Core", "x", json!({"impliesAxiom":"sorryAx"}));
    assert!(check(&data(vec![x.clone()])).is_err());
    x["reductionWitness"] = json!("proof");
    x["unsafe"] = json!(true);
    let c = check(&data(vec![cast, x])).unwrap();
    assert_eq!(c.reductions, 0);
    assert_eq!(c.unresolved.len(), 2);
}
#[test]
fn strict_choice_requires_unimplemented_site_and_universe() {
    let mut d = data(vec![row(
        "Init.System.ST",
        "take",
        json!({"strictSelectionWitness":"OmegaStrictReference.take","strictImpliesAxiom":"Classical.choice.{1}"}),
    )]);
    assert_eq!(check(&d).unwrap().reductions, 1);
    for (k, v) in [
        ("strictSelectionWitness", json!("wrong")),
        ("strictImpliesAxiom", json!("Classical.choice")),
        ("matchingNameAndModule", json!(true)),
        ("kind", json!("axiom")),
    ] {
        let mut b = d.clone();
        b["declarations"][0][k] = v;
        assert!(check(&b).is_err());
    }
    d["declarations"][0]["unsafe"] = json!(true);
    assert_eq!(check(&d).unwrap().unresolved.len(), 1);
}
#[test]
fn requires_correct_observer_and_runtime_conflict() {
    for (owner, name, field, value) in [
        (
            "Init.Util",
            "ptrAddrUnsafe",
            "checkedUnsafeRuntime",
            json!("lean_ptr_addr"),
        ),
        (
            "Init.Util",
            "isExclusiveUnsafe",
            "checkedUnsafeRuntime",
            json!("lean_is_exclusive_obj"),
        ),
        (
            "Init.ShareCommon",
            "ShareCommon.Object.eq",
            "checkedUnsafeRuntime",
            json!("lean_sharecommon_eq"),
        ),
        (
            "Init.ShareCommon",
            "ShareCommon.Object.hash",
            "checkedUnsafeRuntime",
            json!("lean_sharecommon_hash"),
        ),
        (
            "Init.ShareCommon",
            "ShareCommon.Object.ptrHash",
            "checkedPointerHash",
            json!(true),
        ),
        (
            "Init.Util",
            "ptrEq",
            "checkedPointerComparison",
            json!(true),
        ),
        (
            "Init.System.IO",
            "unsafeIO",
            "checkedEffectRunner",
            json!(true),
        ),
    ] {
        let mut r = row(
            owner,
            name,
            json!({"matchingNameAndModule":true,"kind":if value.is_string(){"opaque"}else{"definition"},"unsafe":true,"requiredBehavior":"distinguish equal terms","runtimeConflictWitness":"identity","logicalConsequence":"False","logicalConsequenceWitness":"identity"}),
        );
        r[field] = value;
        assert!(check(&data(vec![r.clone()])).is_ok());
        for (k, v) in [
            (field, Value::Null),
            ("unsafe", json!(false)),
            ("logicalConsequence", json!("funext")),
            ("logicalConsequenceWitness", json!("other")),
            ("requiredBehavior", Value::Null),
            ("kind", json!("axiom")),
        ] {
            let mut bad = r.clone();
            bad[k] = v;
            assert!(check(&data(vec![bad])).is_err(), "{name} {k}");
        }
    }
}
#[test]
fn consequence_or_abstract_operand_alone_never_discharges_site() {
    for extra in [
        json!({"unsafePackedObservation":"runtime"}),
        json!({"strictLogicalConsequence":"em","strictLogicalConsequenceWitness":"proof"}),
        json!({"equationOperand":"Classical.choose","operandImpliesAxiom":"Classical.choice","operandReductionWitness":"proof"}),
        json!({"pinnedLiftCoherenceRefuter":"test"}),
    ] {
        assert_eq!(
            check(&data(vec![row("Init.Core", "x", extra)]))
                .unwrap()
                .unresolved
                .len(),
            1
        );
    }
}
#[test]
fn promise_certificates_require_exact_hidden_tokens_and_live_consumer() {
    for (name, kind) in [
        ("IO.Promise.rec", "recursor"),
        ("IO.Promise.recOn", "definition"),
        ("IO.Promise.casesOn", "definition"),
    ] {
        let r = row(
            coverage::PROMISE,
            name,
            json!({"kind":kind,"matchingNameAndModule":true,"originalTypeChecked":false,"originalTypeGap":format!("missing type dependencies: {}",coverage::TOKENS[1]),"importAllOriginalTypeChecked":true}),
        );
        let d = certified(r, "ImportAllOriginalTypes", json!(coverage::TOKENS));
        assert_cert(&d, "ImportAllOriginalTypes", 0);
        for (k, v) in [
            ("strictPartial", json!(true)),
            ("unsafe", json!(true)),
            ("kind", json!("opaque")),
            ("originalTypeChecked", json!(true)),
            ("originalTypeGap", json!("other token")),
        ] {
            let mut bad = d.clone();
            bad["declarations"][0][k] = v;
            assert!(check(&bad).is_err());
        }
        response(0, "");
        assert!(verify(&d).is_err());
        response(0, &d["certifiedImportAllOriginalTypes"][0].to_string());
        for _ in 0..3 {
            response(0, "");
        }
        verify(&d).unwrap();
    }
}
#[test]
fn pinned_order_requires_exact_type_and_callable_projection() {
    let (o, n, dep, w) = (
        coverage::ORDER,
        "Lean.Order.coind_not",
        "Lean.Order.ImplicationOrder.instOrder",
        "OmegaChecks.InitBoundaries.InternalOrder.propextOfImplicationOrder",
    );
    let mut r = row(
        o,
        n,
        json!({"matchingNameAndModule":true,"originalTypeChecked":false,"originalTypeGap":format!("missing type dependencies: Omega.{dep}. A definitionally equal reformulation checks in the public kernels.")}),
    );
    r["originalTypeOrderDependencies"][dep] = json!(w);
    let mut d = certified(r, "OrderTypeDependencies", json!([dep, w]));
    assert_cert(&d, "OrderTypeDependencies", 1);
    d["declarations"][0]["publicProjectionTypeChecked"] = json!(true);
    d["certifiedProjectionTypes"] = json!([[o, n]]);
    d["summary"]["publicProjectionTypesChecked"] = json!(1);
    assert_cert(&d, "ProjectionTypes", 0);
    assert!(verify(&d).is_err());
}
#[test]
fn quotient_orders_require_coherence_construction_and_own_module() {
    for (owner, scope, model, proof, suffixes) in [
        (
            "Init.Grind.Ring.Envelope",
            "Lean.Grind.Ring.OfSemiring",
            "Ring",
            "_proof_1",
            "instLEQOfOrderedAdd instLTQOfOrderedAdd instIsPreorderQ instOrderedAddQ",
        ),
        (
            coverage::MODULE,
            "Lean.Grind.IntModule.OfNatModule",
            "Module",
            "_proof_3",
            "instLEQOfOrderedAdd instLTQOfOrderedAdd instIsLinearPreorderQ",
        ),
        (
            "Init.Grind.Module.OfNatModule",
            "Lean.Grind.IntModule.OfNatModule",
            "Module",
            "_proof_3",
            "of_le of_not_le of_lt of_not_lt",
        ),
    ] {
        for suffix in suffixes.split_whitespace() {
            let name = format!("{scope}.{suffix}");
            let order = format!("{scope}.instLEQOfOrderedAdd");
            let (base, model) = if suffix == "instIsLinearPreorderQ" {
                ("OmegaChecks.InitBoundaries.LinearEnvelopeOrder.", "Linear")
            } else {
                ("OmegaChecks.InitBoundaries.EnvelopeOrder.", model)
            };
            let lower = model.to_lowercase();
            let mut fields = json!([
                order,
                format!("{order}.{proof}"),
                format!("{base}propextFrom{model}Lift"),
                format!("{base}{lower}LiftFromPropext")
            ]);
            let def = matches!(suffix, "instLEQOfOrderedAdd" | "instLTQOfOrderedAdd");
            if def {
                let strict = if suffix.starts_with("instLT") {
                    "Strict"
                } else {
                    ""
                };
                fields
                    .as_array_mut()
                    .unwrap()
                    .push(json!(format!("{base}{lower}{strict}OrderFromPropext")));
            }
            let d = certified(
                row(
                    owner,
                    &name,
                    json!({"kind":if def{"definition"}else{"theorem"},"quotientOrderFormation":order}),
                ),
                "EnvelopeOrderFormations",
                fields,
            );
            assert_cert(&d, "EnvelopeOrderFormations", 0);
            response(0, "");
            assert!(verify(&d).is_err());
        }
    }
}
#[test]
fn semiring_computations_require_matching_image() {
    for (suffix, lemma) in [
        ("eq_4", "addImage"),
        ("eq_5", "mulImage"),
        ("eq_6", "powImage"),
        ("eq_def", "casesEq"),
    ] {
        let witness = format!("OmegaChecks.InitPort.SemiringImage.{lemma}");
        let r = row(
            "Init.Grind.Ring.CommSemiringAdapter",
            &format!("Lean.Grind.CommRing.Expr.denoteSAsRing.{suffix}"),
            json!({"matchingNameAndModule":true,"originalTypeChecked":false,"originalTypeGap":"missing type dependencies: Omega.Lean.Grind.Ring.OfSemiring.ofSemiring","semiringImageEquation":witness}),
        );
        assert_cert(
            &certified(r, "SemiringEquations", json!([witness])),
            "SemiringEquations",
            0,
        );
    }
}
#[test]
fn specified_choice_requires_observed_operand() {
    let (owner, op, law, witness) = (
        "Init.Data.Option.Lemmas",
        "Option.choice",
        "Option.isSome_choice",
        "OmegaChecks.InitBoundaries.OptionSelector.fromSome",
    );
    let mut d = data(vec![
        row(
            owner,
            "Option.choice_eq_some",
            json!({"specifiedChoiceOperand":op,"specifiedChoiceObservation":law}),
        ),
        row(
            owner,
            op,
            json!({"kind":"definition","reductionWitness":witness,"impliesAxiom":"Classical.choice","requiredBehavior":"returns some"}),
        ),
    ]);
    d["certifiedSpecifiedChoice"] = json!([[owner, "Option.choice_eq_some", op, law, witness]]);
    assert_cert(&d, "SpecifiedChoice", 0);
    d["declarations"][1]["requiredBehavior"] = Value::Null;
    assert!(check(&d).is_err());
}
#[test]
fn quotient_consequences_require_their_instance_counterexample() {
    let proof = "OmegaChecks.InitBoundaries.RepresentativeQuotient.refuteEnvelopeCancellation";
    for (owner, instance, kind, op, field, matched) in [
        (
            coverage::MODULE,
            "Lean.Grind.IntModule.OfNatModule.ofNatModule",
            "EnvelopeTypeDependencies",
            "toQ_smul",
            "originalTypeEnvelopeInstance",
            true,
        ),
        (
            "Init.Grind.Module.OfNatModule",
            "Lean.Grind.IntModule.OfNatModule.ofNatModule",
            "EnvelopeTypeDependencies",
            "add_congr",
            "originalTypeEnvelopeInstance",
            false,
        ),
        (
            "Init.Grind.Ring.Envelope",
            "Lean.Grind.Ring.OfSemiring.ofSemiring",
            "RingInstanceFormations",
            "toQ_natCast",
            "quotientRingFormation",
            false,
        ),
    ] {
        let instance_owner = if kind == "RingInstanceFormations" {
            owner
        } else {
            coverage::MODULE
        };
        let name = format!("{}.{op}", instance.rsplit_once('.').unwrap().0);
        let mut r = row(
            owner,
            &name,
            json!({"matchingNameAndModule":matched,"originalTypeChecked":false,"strictUnsafe":matched.then_some(false),"strictPartial":matched.then_some(false),"originalTypeGap":matched.then(||format!("missing type dependencies: Omega.{instance}"))}),
        );
        r[field] = json!(instance);
        let mut d = data(vec![
            r,
            row(
                instance_owner,
                instance,
                json!({"kind":"definition","representativeRefuter":proof}),
            ),
        ]);
        d[format!("certified{kind}")] = json!([[owner, name, instance, proof]]);
        assert!(check(&d).is_err());
        d["certifiedRepresentativeRefutations"] =
            json!([[instance_owner, instance, instance, proof]]);
        assert_cert(&d, kind, 0);
        assert_cert(&d, "RepresentativeRefutations", 0);
    }
}
#[test]
fn quotient_comparison_binds_both_directions() {
    let prefix = "Lean.Grind.IntModule.OfNatModule";
    let order = format!("{prefix}.instLEQOfOrderedAdd");
    let d = certified(
        row(
            coverage::MODULE,
            &format!("{prefix}.toQ_le"),
            json!({"originalTypeEnvelopeOrderInstance":order,"matchingNameAndModule":true,"originalTypeChecked":false,"originalTypeGap":format!("missing type dependencies: Omega.{order}")}),
        ),
        "EnvelopeOrderCoherence",
        json!([
            order,
            format!("{order}._proof_3"),
            "OmegaChecks.InitBoundaries.EnvelopeOrder.propextFromModuleLift",
            "OmegaChecks.InitBoundaries.EnvelopeOrder.moduleLiftFromPropext"
        ]),
    );
    assert_cert(&d, "EnvelopeOrderCoherence", 0);
}
#[test]
fn strict_or_missing_choice_operands_require_exact_polymorphic_witness() {
    for (owner, n, op, w) in coverage::CHOICES {
        for matched in [false, true] {
            let r = row(
                owner,
                n,
                json!({"matchingNameAndModule":matched,"originalTypeChecked":false,"strictUnsafe":matched.then_some(false),"strictPartial":matched.then_some(false),"originalTypeGap":matched.then(||format!("missing type dependencies: Omega.{op}")),"originalTypeChoiceDependency":op}),
            );
            assert_cert(
                &certified(
                    r,
                    "ChoiceTypeDependencies",
                    json!([op, format!("OmegaChecks.InitBoundaries.{w}")]),
                ),
                "ChoiceTypeDependencies",
                0,
            );
        }
    }
}
#[test]
fn finite_projections_scopes_and_pointwise_require_complete_type_evidence() {
    let reform = ". A definitionally equal reformulation checks in the public kernels.";
    for (owner, name, cert, field, gap) in [
        (
            "Init.Data.List.Find",
            "List.findFinIdx?_eq_pmap_findIdx?",
            "FinBoundTypes",
            "finBoundProofReplacementChecked",
            format!("missing{reform}"),
        ),
        (
            coverage::ORDER,
            "Lean.Order.monotone_readerTRun",
            "PointwiseOrderTypes",
            "pointwiseOrderTypeChecked",
            format!("missing type dependencies: Omega.Lean.Order.instPartialOrderReaderT{reform}"),
        ),
        (
            "Init.Data.List",
            "t",
            "FiniteConsumerTypes",
            "finiteConsumerTypeChecked",
            "gap. The finite-iterator reformulation checks in both public kernels.".to_string(),
        ),
        (
            "Init.Grind.Ring.Envelope",
            "t",
            "ProjectionTypes",
            "publicProjectionTypeChecked",
            format!("gap{reform}"),
        ),
        (
            "Init.Data.Slice.Array.Lemmas",
            "t",
            "ModuleBodyTypes",
            "moduleBodyStrictImport",
            "The upstream public interface hides this statement".to_string(),
        ),
    ] {
        let mut r = row(
            owner,
            name,
            json!({"matchingNameAndModule":true,"originalTypeChecked":false,"originalTypeGap":gap,"unchangedTypeAxioms":["propext"]}),
        );
        let scoped = cert == "ModuleBodyTypes";
        r[field] = if scoped {
            json!("with-collect")
        } else {
            json!(true)
        };
        let mut d = certified(
            r,
            cert,
            if scoped {
                json!(["with-collect"])
            } else {
                json!([])
            },
        );
        assert_cert(&d, cert, usize::from(scoped));
        d["declarations"][0]["strictPartial"] = json!(true);
        assert!(check(&d).is_err());
    }
}
#[test]
fn specialized_endpoints_require_named_operand() {
    for (owner, name, operand) in [
        (
            "Init.Classical",
            "Classical.choose_spec",
            "Classical.choose",
        ),
        ("Init.Classical", "Exists.choose_spec", "Exists.choose"),
        (
            "Init.Classical",
            "Classical.epsilon_spec",
            "Classical.epsilon",
        ),
        (
            "Init.Classical",
            "Classical.epsilon_spec_aux",
            "Classical.epsilon",
        ),
        ("Init.Other", "foo.congr_simp", "foo"),
    ] {
        let r = row(
            owner,
            name,
            json!({"equationOperand":operand,"operandImpliesAxiom":"Classical.choice","operandReductionWitness":"proof","specializedEndpointType":"Classical.choice"}),
        );
        assert_cert(
            &certified(r, "ChoiceEndpoints", json!([operand, "proof"])),
            "ChoiceEndpoints",
            0,
        );
    }
}
#[test]
fn statement_formation_requires_certified_behavior_and_operator() {
    for (owner, name, operand, target, proof) in [
        (
            "Init.Core",
            "Quot.liftIndepPr1",
            "Quot.indepCoherent",
            "Quot.sound",
            "witness",
        ),
        (
            "Init.Internal.Order.While",
            "Lean.Loop.forIn.eq_1",
            "Lean.Loop.forIn",
            "Classical.choice",
            "proof",
        ),
        (
            "Init.WFExtrinsicFix",
            "WellFounded.partialExtrinsicFix₂_eq_apply_of_acc",
            "WellFounded.partialExtrinsicFix₂",
            "Classical.choice",
            "OmegaChecks.InitBoundaries.choiceFromFix₂",
        ),
    ] {
        let r = row(
            owner,
            name,
            json!({"equationOperand":operand,"operandImpliesAxiom":target,"operandReductionWitness":proof,"formationArgument":operand,"logicalConsequence":target,"logicalConsequenceWitness":proof,"requiredBehavior":"unfold"}),
        );
        let mut d = certified(r, "FormationArguments", json!([operand, target, proof]));
        assert_cert(&d, "FormationArguments", 0);
        d["declarations"][0]["requiredBehavior"] = Value::Null;
        assert!(check(&d).is_err());
    }
}
#[test]
fn transport_representation_and_decision_observations() {
    for carrier in ["Quot", "Quotient"] {
        let path = format!("{carrier}.sound");
        let name = format!("{carrier}.recOn");
        let mut d = certified(
            row(
                "Init.Core",
                &name,
                json!({"kind":"definition","transportPathType":path}),
            ),
            "TransportPaths",
            json!([path]),
        );
        assert_cert(&d, "TransportPaths", usize::from(carrier == "Quotient"));
        if carrier == "Quotient" {
            let proof = "OmegaChecks.InitBoundaries.RepresentativeQuotient.refuteSound";
            d["declarations"][0]["representativeRefuter"] = json!(proof);
            d["certifiedRepresentativeRefutations"] = json!([["Init.Core", name, path, proof]]);
            assert_cert(&d, "RepresentativeRefutations", 0);
        }
    }
    for (n, k, w) in [
        (
            "Quotient.decidableEq",
            "definition",
            "refutePositiveDecision",
        ),
        ("instSubsingletonSquash", "theorem", "refuteSquash"),
        ("Quotient.sound", "theorem", "refuteSound"),
    ] {
        let proof = format!("OmegaChecks.InitBoundaries.RepresentativeQuotient.{w}");
        let mut d = certified(
            row(
                "Init.Core",
                n,
                json!({"kind":k,"representativeRefuter":proof,"logicalConsequence":"funext","requiredBehavior":"compare"}),
            ),
            "RepresentativeRefutations",
            json!([n, proof]),
        );
        assert_cert(&d, "RepresentativeRefutations", 0);
        if n == "Quotient.decidableEq" {
            d["declarations"][0]["requiredBehavior"] = Value::Null;
            assert!(check(&d).is_err());
        }
    }
}

#[test]
fn snapshot_tracks_sources_and_rejects_stale_native_code() -> Result<()> {
    let root = tempfile::tempdir()?;
    let base = root.path();
    let source = base.join("strict");
    let cached = base.join("build/lib/lean");
    let detached = base.join("detached/lib/lean");
    let c = base.join("build/ir/OmegaInit.c");
    fs::create_dir_all(source.join("OmegaInit"))?;
    fs::create_dir_all(c.parent().unwrap())?;
    fs::write(source.join("OmegaInit/Present.lean"), "")?;
    fs::write(&c, "first")?;
    let parts = ["olean", "olean.server", "olean.private", "ir", "ir.sig"];
    for lib in [&cached, &detached] {
        fs::create_dir_all(lib.join("OmegaInit"))?;
        for module in ["OmegaInit", "OmegaInit/Deleted", "OmegaInit/Present"] {
            for suffix in parts {
                fs::write(lib.join(format!("{module}.{suffix}")), module)?;
            }
        }
    }
    build::snapshot_seed(&cached, &base.join("local"), Some(&source), &cached)?;
    build::snapshot_seed(&detached, &base.join("external"), None, &cached)?;
    fs::write(&c, "second")?;
    fs::write(cached.join("OmegaInit.ir"), "new")?;
    build::snapshot_seed(&detached, &base.join("stale"), None, &cached)?;
    build::snapshot_seed(&cached, &base.join("current"), None, &cached)?;
    for suffix in parts {
        assert!(
            base.join(format!("local/seed/OmegaInit/Present.{suffix}"))
                .is_file()
        );
        assert!(
            !base
                .join(format!("local/seed/OmegaInit/Deleted.{suffix}"))
                .exists()
        );
        assert!(
            base.join(format!("external/seed/OmegaInit/Deleted.{suffix}"))
                .is_file()
        );
    }
    for (stage, expected) in [
        ("local", "first"),
        ("external", "first"),
        ("current", "second"),
    ] {
        assert_eq!(
            fs::read_to_string(base.join(stage).join("seed-native/OmegaInit.c"))?,
            expected
        );
    }
    assert!(!base.join("stale/seed-native/OmegaInit.c").exists());
    Ok(())
}
#[test]
fn upstream_priority_survives_reverse_convenience_proofs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let path = tmp.path().join("edges");
    let rows = json!([
        ["Early", "", "[]", "[]"],
        ["Middle", "", "[]", "[\"Early\"]"],
        ["Late", "", "[]", "[\"Middle\"]"],
        ["Early", "p1", "[\"Late\"]"],
        ["Early", "p2", "[\"Late\"]"],
        ["Late", "matcher", "[\"Early\"]"]
    ]);
    fs::write(
        &path,
        rows.as_array()
            .unwrap()
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n"),
    )?;
    let (rejected, order) = build::cyclic_declarations(&path)?;
    assert_eq!(rejected.keys().collect::<Vec<_>>(), ["p1", "p2"]);
    assert!(order.iter().position(|x| x == "Early") < order.iter().position(|x| x == "Late"));
    fs::write(&path, r#"["A","","[\"A\"]","[]"]"#)?;
    assert!(build::cyclic_declarations(&path).is_err());
    assert!(!build::may_retry(2, 0));
    assert!(build::may_retry(2, 1));
    Ok(())
}
#[test]
fn native_symbols_require_one_definition() {
    for prefix in ["l_", "lp_omegamath_", "lp_external_package_"] {
        let symbol = format!("{prefix}Omega_Lean_Macro_getMethodsImp");
        let prototype = format!("LEAN_EXPORT lean_object* {symbol}(lean_object*, lean_object*);");
        let body = format!("LEAN_EXPORT lean_object* {symbol}(lean_object* ctx, lean_object* s){{");
        assert_eq!(
            native::macro_entry(&format!("{prototype}\n{body}"), "getMethodsImp").unwrap(),
            symbol
        );
        assert!(native::macro_entry(&prototype, "getMethodsImp").is_err());
        assert!(native::macro_entry(&format!("{body}\n{body}"), "getMethodsImp").is_err());
    }
}
#[test]
fn isolated_generation_cleans_up_failures_and_protects_existing_output() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let target = temp.path().join("target");
    let failure = staged(&target, |_, product| -> Result<()> {
        fs::write(product.join("draft"), "bad")?;
        bail!("audit failed")
    });
    assert_eq!(failure.unwrap_err().to_string(), "audit failed");
    assert!(fs::read_dir(temp.path())?.next().is_none());
    staged(&target, |_, product| {
        Ok(fs::write(product.join("good"), "verified")?)
    })?;
    assert!(staged::<()>(&target, |_, _| panic!("overwrote existing output")).is_err());
    assert_eq!(fs::read_to_string(target.join("good"))?, "verified");
    Ok(())
}
#[test]
fn public_rejections_require_every_original_diagnostic() -> Result<()> {
    let names = Set::from(["abc".into()]);
    for prefix in ["", "Omega."] {
        response(0, "");
        response(
            1,
            &json!({"severity":"error","data":format!("Type mismatch\n@{prefix}abc\nwrong")})
                .to_string(),
        );
    }
    consumers::public(Path::new("lib"), Path::new("tmp"), &names, "Changed", None)?;
    for (code, msg) in [
        (0, ""),
        (0, r#"{"severity":"error","data":"Type mismatch\n@abc"}"#),
        (1, ""),
        (
            1,
            r#"{"severity":"error","data":"Type mismatch\n@missing"}"#,
        ),
    ] {
        response(0, "");
        response(code, msg);
        assert!(
            consumers::public(Path::new("lib"), Path::new("tmp"), &names, "Changed", None).is_err()
        );
    }
    Ok(())
}
#[test]
fn interrupted_type_check_is_not_a_rejection() {
    response(0, "");
    response(1, r#"{"severity":"error","data":"Type mismatch\n@abc"}"#);
    response(0, "");
    RESULTS.with_borrow_mut(|results| {
        results.push_back(Ok(Output {
            status: ExitStatus::from_raw(9),
            stdout: br#"{"severity":"error","data":"Type mismatch\n@Omega.abc"}"#.to_vec(),
            stderr: b"interrupted".to_vec(),
        }));
    });
    let err = consumers::public(
        Path::new("lib"),
        Path::new("tmp"),
        &Set::from(["abc".into()]),
        "Changed",
        None,
    )
    .unwrap_err()
    .to_string();
    assert!(
        err.contains("StrictChanged.lean")
            && err.contains("signal")
            && err.contains("@Omega.abc")
            && err.contains("interrupted"),
        "{err}"
    );
}
#[test]
fn mock_timeout_and_nonzero_result_preserve_context() {
    let mut c = cmd!("lean", "--stdin");
    c.input("import OmegaInit\n").env("LEAN_PATH", "isolated");
    c.timeout = Some(30);
    assert_eq!(c.stdin.as_deref(), Some("import OmegaInit\n"));
    assert_eq!(c.command.get_envs().next().unwrap().1.unwrap(), "isolated");
    RESULTS.with_borrow_mut(|r| r.push_back(Err(anyhow::anyhow!("timeout after 30s"))));
    assert_eq!(c.run().unwrap_err().to_string(), "timeout after 30s");
    response(7, "bad olean");
    let failure = c.run().unwrap_err().to_string();
    assert!(
        failure.contains("bad olean") && failure.contains("diagnostic") && failure.contains("7")
    );
    assert!(!native::matching_observation(
        true, false, true, false, false, false
    ));
    assert!(!native::matching_observation(
        true, true, false, true, false, true
    ));
    assert!(native::matching_observation(
        true, true, false, true, true, true
    ));
}
#[test]
fn tsv_preserves_declaration_identity_dependency_paths_and_conflicts() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let rows = [
        row(
            "Init.B",
            "f",
            json!({"publicReductionBoundary":["wrapper","inner"],"officialReductionMechanism":"kernel",
                "publicLiftCoherencePath":"Omega.liftWitness","strictPatternSelectorConsequence":["selector.a"],
                "requiredBehavior":"identity-monad result","reductionRequiredBehavior":"parity fixed point"}),
        ),
        row("Init.A", "f", json!({})),
        row("Init.B", "other", json!({})),
        row("Init.B", "recursive", json!({})),
    ];
    let mut attempts = build::Inventory::new();
    attempts.insert(
        ("Init.B".into(), "other".into()),
        ("stuck".into(), "missing".into()),
    );
    attempts.insert(
        ("Init.B".into(), "recursive".into()),
        ("stuck".into(), "recursive".into()),
    );
    let rejected = Map::from([(
        "f".into(),
        "distinct official declarations under the same name".into(),
    )]);
    report::reports(tmp.path(), &rows, &attempts, &rejected)?;
    let gaps = fs::read_to_string(tmp.path().join("init-gaps.tsv"))?;
    assert_eq!(
        gaps.matches("Public Init definition sites: Init.A, Init.B")
            .count(),
        2
    );
    assert!(gaps.contains("other -> missing\tdependency missing from candidate inventory"));
    assert!(gaps.contains("dependency cycle through recursive"));
    let header: Vec<_> = gaps.lines().next().unwrap().split('\t').collect();
    let fields: Vec<_> = gaps
        .lines()
        .find(|l| l.starts_with("Init.B\tf\t"))
        .unwrap()
        .split('\t')
        .collect();
    for (key, expected) in [
        ("publicLiftCoherencePath", "Omega.liftWitness"),
        ("strictPatternSelectorConsequence", r#""[""selector.a""]""#),
        ("requiredBehavior", "identity-monad result"),
        ("reductionRequiredBehavior", "parity fixed point"),
    ] {
        assert_eq!(
            fields[header.iter().position(|s| *s == key).unwrap()],
            expected
        );
    }
    for line in gaps.lines() {
        assert_eq!(line.split('\t').count(), 59);
    }
    let unrelated = gaps.lines().find(|line| line.starts_with("Init.A\tf\t")).unwrap();
    assert!(unrelated.ends_with('\t'));
    assert!(
        fs::read_to_string(tmp.path().join("init-public-reductions.tsv"))?
            .contains("Init.B\tf\tinner\twrapper -> inner\tkernel")
    );
    Ok(())
}
#[test]
fn report_workload() -> Result<()> {
    let size = if cfg!(debug_assertions) { 100 } else { 10_000 };
    let rounds = if cfg!(debug_assertions) { 1 } else { 5 };
    let tmp = tempfile::tempdir()?;
    let fixture = data(
        (0..size)
            .map(|i| {
                row(
                    "Init.Core",
                    &format!("site{i}"),
                    json!({"matchingNameAndModule":i%2==0}),
                )
            })
            .collect(),
    );
    let raw = serde_json::to_vec(&fixture)?;
    for _ in 0..rounds {
        let start = std::time::Instant::now();
        let d: Value = serde_json::from_slice(&raw)?;
        let checked = check(&d)?;
        let parsed = start.elapsed();
        assert_eq!(checked.unresolved.len(), size / 2);
        assert_eq!(checked.totals["callableAtOriginalType"], size / 2);
        report::reports(
            tmp.path(),
            d["declarations"].as_array().unwrap(),
            &Map::new(),
            &Map::new(),
        )?;
        let elapsed = start.elapsed();
        let gaps = fs::read_to_string(tmp.path().join("init-gaps.tsv"))?;
        assert_eq!(gaps.lines().count(), size / 2 + 1);
        assert!(gaps.contains(&format!("Init.Core\tsite{}\t", size - 1)));
        eprintln!(
            "sites={size} input_bytes={} gap_bytes={} parse_check_us={} total_us={}",
            raw.len(),
            gaps.len(),
            parsed.as_micros(),
            elapsed.as_micros()
        );
    }
    Ok(())
}

#[test]
fn conditional_selector_requires_the_live_proof_but_leaves_the_prototype_open() {
    let model = "String.Slice.Pattern.Model.matchAt?";
    let target = "OmegaChecks.InitInventory.StringPatterns.WeakExcludedMiddle";
    let proof = "Omega.OmegaChecks.InitInventory.StringPatterns.weakExcludedMiddleOfForwardFailure";
    let evidence = json!([model, target, proof]);
    let r = row(
        "Init.Data.String.Lemmas.Pattern.Basic",
        &format!("{model}_eq_none_iff"),
        json!({"logicalConsequence":target,"strictPatternSelectorConsequence": evidence}),
    );
    let v = certified(r, "PatternSelectorConsequences", evidence);
    assert_cert(&v, "PatternSelectorConsequences", 1);
    let mut bad = v;
    bad["declarations"][0]["logicalConsequence"] = json!("Classical.em");
    assert!(check(&bad).is_err());
}

#[test]
fn take_decision_is_not_an_unconditional_reduction() {
    let decision = "Classical.propDecidable";
    let target = "OmegaChecks.InitBoundaries.TakeFiniteness.RelationDecision";
    let proof = "OmegaChecks.InitBoundaries.TakeFiniteness.decideRelation";
    let r = row(
        "Init.Data.Iterators.Combinators.Monadic.Take",
        "Std.Iterators.Types.Take.Rel.eq_1",
        json!({"formationArgument":decision,"logicalConsequence":target,"logicalConsequenceWitness":proof,"requiredBehavior":"decide finiteness"}),
    );
    let mut v = certified(r, "FormationArguments", json!([decision, target, proof]));
    assert_cert(&v, "FormationArguments", 1);
    let weaker = json!("OmegaChecks.InitBoundaries.TakeFiniteness.oppositeFiniteTags");
    v["certifiedFormationArguments"][0][4] = weaker.clone();
    v["declarations"][0]["logicalConsequenceWitness"] = weaker;
    assert!(check(&v).is_err());
}

#[test]
fn finite_search_notes_do_not_hide_the_checked_reformulation() {
    let r = row(
        "Init.Data.Iterators.Consumers.Access",
        "Std.Iter.atIdxSlow?",
        json!({"matchingNameAndModule":true,"originalTypeChecked":false,"finiteConsumerTypeChecked":true,
        "originalTypeGap":"missing type dependencies: Omega.Std.Iter.atIdxSlow?. The finite-iterator reformulation checks in both public kernels. With the default search loop supplied as an argument, the complete statement is well-typed"}),
    );
    assert_cert(
        &certified(r, "FiniteConsumerTypes", json!([])),
        "FiniteConsumerTypes",
        0,
    );
}

#[test]
fn public_lifts_bind_the_correct_operator_kind_and_model() {
    let ring = "Init.Grind.Ring.Envelope";
    let cancellation =
        "OmegaChecks.InitBoundaries.RepresentativeQuotient.refuteEnvelopeCancellation";
    let projection = "OmegaChecks.InitBoundaries.EnvelopeProjection.refuteProjection";
    for (name, kind, model) in [
        ("Lean.Grind.Ring.OfSemiring.add", "definition", cancellation),
        (
            "Lean.Grind.Ring.OfSemiring.add_comm",
            "theorem",
            cancellation,
        ),
        (
            "Lean.Grind.CommRing.OfCommSemiring.instSubQ",
            "definition",
            projection,
        ),
    ] {
        let r = row(
            ring,
            name,
            json!({"kind":kind,"publicQuotientLift":"Quot.lift",
            "pinnedLiftCoherenceRefuter":model,"representativeRefuter":model}),
        );
        let d = certified(r, "RepresentativeRefutations", json!([name, model]));
        assert_cert(&d, "RepresentativeRefutations", 0);
        assert_eq!(check(&d).unwrap().totals["certifiedExceptions"], 1);
        for (field, value) in [
            (
                "kind",
                json!(if kind == "theorem" {
                    "definition"
                } else {
                    "theorem"
                }),
            ),
            ("unsafe", json!(true)),
            ("publicQuotientLift", json!("Quot.ind")),
            ("pinnedLiftCoherenceRefuter", Value::Null),
        ] {
            let mut bad = d.clone();
            bad["declarations"][0][field] = value;
            assert!(check(&bad).is_err(), "{name} {field}");
        }
    }
    let r = row(
        "Init.Core",
        "Quotient.pliftOn",
        json!({"kind":"definition","publicLiftCoherencePath":"Quotient.sound"}),
    );
    let mut d = certified(r, "PublicLiftPaths", json!(["Quotient.sound"]));
    assert_cert(&d, "PublicLiftPaths", 0);
    d["declarations"][0]["publicLiftCoherencePath"] = json!("Quot.sound");
    d["certifiedPublicLiftPaths"][0][2] = json!("Quot.sound");
    assert!(check(&d).is_err());
}

#[test]
fn native_factory_and_safe_cast_require_their_own_premises() {
    let factory = row(
        "Init.ShareCommon",
        "ShareCommon.StateFactory.get",
        json!({"kind":"definition",
        "unsafe":true,"kernelReductionAxiom":"lcProof","logicalConsequence":"False",
        "logicalConsequenceWitness":"OmegaChecks.InitBoundaries.FactoryCarriers.noGetCast",
        "matchingNameAndModule":true,"checkedFactoryRead":true,"strictNativeSignature":true,"strictUnsafe":true}),
    );
    let d = data(vec![factory]);
    assert_eq!(check(&d).unwrap().totals["callableAtOriginalType"], 1);
    for key in [
        "checkedFactoryRead",
        "strictNativeSignature",
        "strictUnsafe",
        "originalTypeChecked",
    ] {
        let mut bad = d.clone();
        bad["declarations"][0][key] = json!(false);
        assert!(check(&bad).is_err());
    }
    let mut d = data(vec![row(
        "Init.Prelude",
        "unsafeCast",
        json!({"kind":"definition","unsafe":true,
        "impliesAxiom":"sorryAx","reductionWitness":"sorryAxFromUnsafeCast","kernelReductionAxiom":"lcProof",
        "safeCastRefuter":"OmegaChecks.InitBoundaries.noSafeCastAtProp"}),
    )]);
    assert_eq!(check(&d).unwrap().reductions, 1);
    d["declarations"][0]["safeCastRefuter"] = json!("wrong");
    assert!(check(&d).is_err());
}

#[test]
fn flat_order_empty_read_and_semiring_refutation_are_exceptions() {
    let proof = "OmegaChecks.InitBoundaries.RepresentativeQuotient.refuteEnvelopeCancellation";
    let cases = [
        (
            "FlatOrderIndices",
            row(
                "Init.Internal.Order.MonadTail",
                "Lean.Order.instMonadTailExcept",
                json!({"kind":"definition","publicFlatOrderIndexImplies":"Classical.choice"}),
            ),
            json!(["Classical.choice"]),
        ),
        (
            "EmptyReadMajors",
            row(
                "Init.Data.ByteArray.Basic",
                "ByteArray.forInUnsafe.loop",
                json!({"kind":"definition",
            "unsafe":true,"kernelReductionAxiom":"lcProof","logicalConsequence":"False","publicEmptyReadMajor":"False",
            "logicalConsequenceWitness":"OmegaChecks.InitBoundaries.ByteArrayReads.noForInBound"}),
            ),
            json!(["False"]),
        ),
        (
            "SemiringEquations",
            row(
                "Init.Grind.Ring.CommSemiringAdapter",
                "Lean.Grind.CommRing.Expr.denoteSAsRing.eq_6",
                json!({"matchingNameAndModule":true,"originalTypeChecked":false,"semiringEquationRefuter":proof,
            "originalTypeGap":"missing type dependencies: Omega.Lean.Grind.Ring.OfSemiring.ofSemiring"}),
            ),
            json!(["OmegaChecks.InitPort.SemiringImage.powImage", proof]),
        ),
    ];
    for (key, r, fields) in cases {
        let d = certified(r, key, fields);
        assert_cert(&d, key, 0);
        let totals = check(&d).unwrap().totals;
        assert_eq!(totals["callableAtOriginalType"], 0);
        assert_eq!(totals["certifiedExceptions"], 1);
    }
}

#[test]
fn exact_boolean_projection_does_not_admit_neighboring_conditionals() {
    let gap = "missing type dependencies: Omega.Classical.decidable_of_decidable_not. A definitionally equal reformulation checks in the public kernels.";
    for (name, valid) in [
        ("Classical.decide_not", true),
        ("Classical.ite_not", false),
        ("Classical.dite_not", false),
    ] {
        let r = row(
            "Init.Classical",
            name,
            json!({"matchingNameAndModule":true,"originalTypeChecked":false,
            "originalTypeGap":gap,"publicProjectionTypeChecked":true}),
        );
        let mut d = certified(r, "ProjectionTypes", json!([]));
        assert_eq!(check(&d).is_ok(), valid);
        d["declarations"][0]["originalTypeGap"] =
            json!(gap.replace("decidable_of_decidable_not", "propDecidable"));
        assert!(check(&d).is_err());
    }
    assert!(!consumers::strict_consequence(
        true, true, true, false, false
    ));
    assert!(!consumers::strict_consequence(
        true, false, true, true, false
    ));
    assert!(consumers::strict_consequence(true, false, true, true, true));
}

#[test]
fn generated_displays_and_iterator_use_exact_interfaces() -> Result<()> {
    let mut inv = build::Inventory::new();
    for (owner, names) in [
        (
            "Init.Data.Array.Perm",
            "Array.Perm Array.Perm.refl Array.Perm.symm Array.instTransPerm Array.«term_~_»",
        ),
        (
            "Init.Data.BitVec.Basic",
            "BitVec.unexpandBitVecOfNat BitVec.unexpandBitVecOfNatLt",
        ),
        ("Init.Data.Iterators.Combinators.Take", "Std.Iter.take"),
        (
            "Init.Data.Iterators.Combinators.Monadic.Take",
            "Std.Iterators.Types.Take.instIterator",
        ),
        (
            "Init.Data.String.Lemmas.Iterate",
            "String.Slice.forIn_eq_forIn_chars String.forIn_eq_forIn_chars",
        ),
    ] {
        for name in names.split_whitespace() {
            inv.insert(
                (owner.into(), name.into()),
                ("existing".into(), String::new()),
            );
        }
    }
    let tmp = tempfile::tempdir()?;
    for hosted in [false, true] {
        let ty = if hosted { "Omega.BitVec" } else { "BitVec" };
        response(0, &format!("7#3 : {ty} 3\n0#'⋯ : {ty} 1\n"));
        response(0, "xs ~ ys : Prop\nxs.Perm ys : Prop\n");
        response(1, "error: expected token");
        if hosted {
            response(0, "");
        }
        response(0, "");
        build::clients(tmp.path(), tmp.path(), tmp.path(), &inv, hosted, false)?;
        INPUTS.with_borrow_mut(|inputs| {
            assert!(
                inputs
                    .iter()
                    .all(|(path, _)| path.as_deref() == Some(tmp.path()))
            );
            let negative = inputs[2].1.as_ref().unwrap();
            assert!(negative.contains("xs ~ xs") && !negative.contains("open scoped"));
            assert!(inputs[3..].iter().all(|(_, input)| input.is_none()));
            inputs.clear();
        });
        CALLS.with_borrow_mut(|calls| {
            assert!(calls[0][1].ends_with("BitVecLiterals.lean"));
            assert!(calls[1][1].ends_with("ArrayPermutation.lean"));
            assert_eq!(calls[2][1], "--stdin");
            assert_eq!(calls.len(), if hosted { 5 } else { 4 });
            if hosted {
                assert_eq!(calls[3][..2], ["lean", "-c"]);
                assert_eq!(
                    Path::new(&calls[3][2]),
                    tmp.path().join("iterator-take-client.c")
                );
                assert_eq!(
                    Path::new(&calls[3][3]),
                    tmp.path().join("IteratorTakeConsumer.lean")
                );
            }
            assert!(calls.last().unwrap()[1].ends_with("StringCharTraversal.lean"));
            calls.clear();
        });
    }
    response(0, "7#3 : Omega.BitVec 3\n0#'⋯ : Omega.BitVec 1\n");
    response(0, "xs ~ ys : Prop\nxs.Perm ys : Prop\n");
    response(1, "error: expected token");
    response(1, "IteratorTakeConsumer.lean: unsolved goals\n⊢ 7 = 8");
    let failure =
        build::clients(tmp.path(), tmp.path(), tmp.path(), &inv, true, false).unwrap_err();
    assert!(failure.to_string().contains("⊢ 7 = 8"), "{failure}");
    CALLS.with_borrow(|calls| assert_eq!(calls.len(), 4));
    response(0, "7#3 : Nat\n");
    assert!(build::clients(tmp.path(), tmp.path(), tmp.path(), &inv, false, false).is_err());
    response(0, "7#3 : BitVec 3\n0#'⋯ : BitVec 1\n");
    response(0, "xs ~ ys : Prop\nxs.Perm ys : Prop\n");
    response(0, "");
    assert!(build::clients(tmp.path(), tmp.path(), tmp.path(), &inv, false, false).is_err());
    assert!(!build::take_client(true, true, false));
    let sym = "lp_omegamath___private_OmegaInit_Dynamic_0__Omega_TypeName_typeNameImpl";
    let source = format!("LEAN_EXPORT lean_obj_res {sym}(lean_obj_arg x) {{");
    assert_eq!(
        native::native_entry(
            &source,
            "__private_OmegaInit_Dynamic_0__Omega_TypeName_typeNameImpl"
        )?,
        sym
    );
    assert!(native::native_entry(&source, "Omega_TypeName_mk").is_err());
    Ok(())
}

#[test]
fn native_selection_requires_bridge_and_object_after_successful_children() -> Result<()> {
    let graph = omega_audit::Graph::from([("OmegaInit.Dynamic".into(), Set::new())]);
    let inv = ["TypeName.mk", "TypeName.typeName"]
        .map(|name| {
            (
                ("Init.Dynamic".into(), name.into()),
                ("existing".into(), String::new()),
            )
        })
        .into();
    for with_source in [false, true] {
        let tmp = tempfile::tempdir()?;
        if with_source {
            fs::write(tmp.path().join("type-name.c"), "/* generated adapter */")?;
            response(0, "");
        }
        response(0, "");
        let err = native::compile(tmp.path(), tmp.path(), &graph, &[], &inv)
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("Init.Dynamic") && err.contains("TypeName"),
            "{err}"
        );
        assert!(
            err.contains(if with_source {
                "type-name.o"
            } else {
                "type-name.c"
            }),
            "{err}"
        );
        CALLS.with_borrow_mut(|calls| {
            assert_eq!(calls.len(), if with_source { 2 } else { 1 });
            assert!(calls[0].iter().any(|s| s.ends_with("TypeNameNative.lean")));
            if with_source {
                assert_eq!(calls[1][0], "leanc");
            }
            calls.clear();
        });
    }
    Ok(())
}

#[test]
fn strict_producer_cannot_omit_pattern_rows_or_turn_supplied_orders_into_facts() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let lib = tmp.path().join("lib");
    fs::create_dir(&lib)?;
    fs::write(lib.join("OmegaInit.olean"), "")?;
    let owner = "Init.Internal.Order.Basic";
    let name = "Lean.Order.instMonoBindReaderT";
    let order = "Lean.Order.instPartialOrderReaderT";
    let proof = "Omega.OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedReader";
    let inv = build::Inventory::new();
    for (expected, values) in [
        (true, json!([owner, name, "funext", proof, order])),
        (false, json!([owner, name, "funext", proof])),
        (
            false,
            json!([
                owner,
                name,
                "funext",
                proof,
                "Lean.Order.instPartialOrderStateT"
            ]),
        ),
        (false, json!([owner, name, "funext", "other", order])),
    ] {
        let mut rows = [row(
            owner,
            name,
            json!({"logicalConsequence":"funext",
        "logicalConsequenceWitness":"OmegaChecks.InitBoundaries.TransformerBindOrder.pinnedReader"}),
        )];
        write_json(
            &tmp.path().join("strict-function-extensionality.json"),
            json!([values]),
        )?;
        response(0, "");
        let result = consumers::strict(&lib, tmp.path(), &inv, &mut rows);
        assert_eq!(result.is_ok(), expected);
        if expected {
            assert_eq!(
                rows[0]["strictOrderParameterizedConsequence"]["parameter"],
                order
            );
            assert!(rows[0]["strictLogicalConsequence"].is_null());
        }
    }
    let module = module(&lib, "OmegaInit.Data.String.Lemmas.Pattern.Basic", "olean");
    fs::create_dir_all(module.parent().unwrap())?;
    fs::write(module, "")?;
    write_json(
        &tmp.path().join("StringLongestCheck.json"),
        json!({"selectors":[],"statements":[]}),
    )?;
    response(0, "");
    response(0, "");
    assert!(consumers::strict(&lib, tmp.path(), &inv, &mut []).is_err());
    Ok(())
}
