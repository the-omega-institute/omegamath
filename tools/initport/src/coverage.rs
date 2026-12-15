#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use policy::Coverage;

#[cfg(not(verus_keep_ghost))]
pub type Site = (String, String);
#[cfg(not(verus_keep_ghost))]
pub const PROMISE: &str = "Init.System.Promise";
#[cfg(not(verus_keep_ghost))]
pub const TOKENS: [&str; 2] = [
    "_private.Init.System.Promise.0.IO.PromisePointed",
    "_private.OmegaInit.System.Promise.0.Omega.IO.PromisePointed",
];
#[cfg(not(verus_keep_ghost))]
pub const ORDER: &str = "Init.Internal.Order.Basic";
#[cfg(not(verus_keep_ghost))]
pub const MODULE: &str = "Init.Grind.Module.Envelope";
#[cfg(not(verus_keep_ghost))]
const CONGRUENCES: &str = "Init.Grind.Module.OfNatModule";
#[cfg(not(verus_keep_ghost))]
const RING: &str = "Init.Grind.Ring.Envelope";
#[cfg(not(verus_keep_ghost))]
const IMAGE: &str = "Init.Grind.Ring.CommSemiringAdapter";
#[cfg(not(verus_keep_ghost))]
const MOD_PREFIX: &str = "Lean.Grind.IntModule.OfNatModule";
#[cfg(not(verus_keep_ghost))]
const RING_PREFIX: &str = "Lean.Grind.Ring.OfSemiring";
#[cfg(not(verus_keep_ghost))]
const INSTANCE: &str = "Lean.Grind.IntModule.OfNatModule.ofNatModule";
#[cfg(not(verus_keep_ghost))]
const RING_INSTANCE: &str = "Lean.Grind.Ring.OfSemiring.ofSemiring";
#[cfg(not(verus_keep_ghost))]
const REFUTER: &str =
    "OmegaChecks.InitBoundaries.RepresentativeQuotient.refuteEnvelopeCancellation";
#[cfg(not(verus_keep_ghost))]
const DETAIL: &str = ". A definitionally equal reformulation checks in the public kernels.";

#[cfg(not(verus_keep_ghost))]
pub const CHOICES: [(&str, &str, &str, &str); 12] = [
    (
        "Init.Internal.Order.While",
        "repeatM.Internal.eq_of_monadTail",
        "repeatM",
        "choiceFromRepeatM",
    ),
    (
        "Init.Internal.Order.While",
        "Lean.Loop.forIn_eq_of_monadTail",
        "Lean.Loop.forIn",
        "WhileChoice.choiceFromLoop",
    ),
    (
        "Init.Grind.Injective",
        "Lean.Grind.leftInv_eq",
        "Lean.Grind.leftInv",
        "choiceFromLeftInv",
    ),
    (
        "Init.Control.Lawful.MonadAttach.Lemmas",
        "WeaklyLawfulMonadAttach.bind_attach_of_nonempty",
        "Classical.ofNonempty",
        "choiceFromOfNonempty",
    ),
    (
        "Init.Classical",
        "Classical.epsilon_singleton",
        "Classical.epsilon",
        "choiceFromEpsilon",
    ),
    (
        "Init.Data.Range.Polymorphic.RangeIterator",
        "Std.Rxc.Iterator.instIteratorLoop.loop.eq_1",
        "WellFounded.extrinsicFix₃",
        "choiceFromFix₃",
    ),
    (
        "Init.Data.Iterators.Consumers.Access",
        "Std.Iter.atIdxSlow?.eq_1",
        "WellFounded.extrinsicFix₂",
        "choiceFromFix₂",
    ),
    (
        "Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect",
        "Std.IterM.toListRev.go.eq_1",
        "WellFounded.extrinsicFix₂",
        "choiceFromFix₂",
    ),
    (
        "Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect",
        "Std.IterM.toArray.go.eq_1",
        "WellFounded.extrinsicFix₂",
        "choiceFromFix₂",
    ),
    (
        "Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop",
        "Std.IterM.DefaultConsumers.forIn'.eq_1",
        "WellFounded.extrinsicFix₃",
        "choiceFromFix₃",
    ),
    (
        "Init.Data.Range.Polymorphic.RangeIterator",
        "Std.Rxo.Iterator.instIteratorLoop.loop.eq_1",
        "WellFounded.extrinsicFix₃",
        "choiceFromFix₃",
    ),
    (
        "Init.Data.Range.Polymorphic.RangeIterator",
        "Std.Rxi.Iterator.instIteratorLoop.loop.eq_1",
        "WellFounded.extrinsicFix₃",
        "choiceFromFix₃",
    ),
];

#[cfg(not(verus_keep_ghost))]
// verus-boundary eec8f42f08fd995f76d4ae14586bad0ff190e2f2b978ae1b2094e52c9151cb3b Extract textual owner and declaration identifiers from Lean JSON
pub fn site(row: &Value) -> Result<Site> {
    Ok((
        row["module"].as_str().context("missing module")?.into(),
        row["name"].as_str().context("missing name")?.into(),
    ))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary caf06d1c529a485f1640df0d72e4cf1877d59b5f47c66763d162ed353f2bf716 Borrow nullable Lean JSON text fields
pub fn string<'a>(row: &'a Value, key: &str) -> &'a str {
    row[key].as_str().unwrap_or("")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c05c722ec67b9ffada9c73befd285135028fee916930cb625ad6c3d2e136a4b4 Decode optional flags and nonempty evidence in the Lean JSON protocol
pub fn enabled(row: &Value, k: &str) -> bool {
    match &row[k] {
        Value::Bool(b) => *b,
        Value::String(s) => !s.is_empty(),
        Value::Object(o) => !o.is_empty(),
        Value::Array(a) => !a.is_empty(),
        _ => false,
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fdc59b28f17084c4e1c372bfa1610ec981e965be779041ac9063d9ffa3b81925 Interpret Lean type-gap diagnostics for required_candidate
pub fn candidate(row: &Value, category: &str) -> bool {
    let gap = string(row, "originalTypeGap");
    let owner = string(row, "module");
    let matches = match category {
        "projection" => {
            row["kind"] == "theorem"
                && gap.ends_with(DETAIL)
                && (matches!(owner, RING | IMAGE)
                    || owner == ORDER
                        && gap
                            .split(". ")
                            .next()
                            .unwrap()
                            .contains("ImplicationOrder.instOrder"))
        }
        "scoped" => {
            row["kind"] == "theorem"
                && (slice(owner) && gap.contains("The upstream public interface hides")
                    || owner == MODULE && gap.contains("Public reduction of the pinned statement"))
        }
        _ => gap.ends_with(". The finite-iterator reformulation checks in both public kernels."),
    };
    required_candidate(
        row["matchingNameAndModule"] == true,
        row["originalTypeChecked"] == false,
        matches,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 29b2448b6b2e0bbab09a20279550c4cd3b382ec514491311151d7cf3d6bb5803 Match pinned Lean slice module identifiers from inventory text
fn slice(owner: &str) -> bool {
    matches!(
        owner,
        "Init.Data.Slice.Array.Lemmas"
            | "Init.Data.Slice.List.Lemmas"
            | "Init.Data.Slice.InternalLemmas"
            | "Init.Data.Slice.Lemmas"
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary bba20a42da8d5035bd7a8090f45db172a22900412c8ab4af08c9a6620f981e3b Validate UTF-8 module and declaration strings before writing compiler input files
pub fn valid_site(owner: &str, name: &str) -> bool {
    owner.starts_with("Init.")
        && owner.split('.').all(|s| {
            s.starts_with(|c: char| c.is_alphabetic() || c == '_')
                && s.chars().all(|c| c.is_alphanumeric() || c == '_')
        })
        && !name.is_empty()
        && !name.contains(['\r', '\n'])
}

#[cfg(not(verus_keep_ghost))]
pub const COUNTS: [(&str, &str); 6] = [
    ("ImportAllOriginalTypes", "importAllOriginalTypesChecked"),
    ("FinBoundTypes", "finBoundProofReplacementsChecked"),
    ("PointwiseOrderTypes", "pointwiseOrderTypesChecked"),
    ("FiniteConsumerTypes", "finiteConsumerTypesChecked"),
    ("ProjectionTypes", "publicProjectionTypesChecked"),
    ("ModuleBodyTypes", "moduleBodyTypesChecked"),
];
#[cfg(not(verus_keep_ghost))]
pub const CHECKS: [&str; 18] = [
    "ChoiceEndpoints",
    "FormationArguments",
    "TransportPaths",
    "RepresentativeRefutations",
    "ImportAllOriginalTypes",
    "OrderTypeDependencies",
    "ChoiceTypeDependencies",
    "EnvelopeTypeDependencies",
    "SemiringEquations",
    "SpecifiedChoice",
    "EnvelopeOrderFormations",
    "RingInstanceFormations",
    "EnvelopeOrderCoherence",
    "FinBoundTypes",
    "PointwiseOrderTypes",
    "FiniteConsumerTypes",
    "ProjectionTypes",
    "ModuleBodyTypes",
];
#[cfg(not(verus_keep_ghost))]
pub const ANNOTATIONS: [&str; 15] = [
    "importAllOriginalTypeChecked",
    "originalTypeOrderDependencies",
    "originalTypeChoiceDependency",
    "originalTypeEnvelopeInstance",
    "semiringImageEquation",
    "specifiedChoiceOperand",
    "specifiedChoiceObservation",
    "quotientOrderFormation",
    "quotientRingFormation",
    "originalTypeEnvelopeOrderInstance",
    "finBoundProofReplacementChecked",
    "pointwiseOrderTypeChecked",
    "finiteConsumerTypeChecked",
    "publicProjectionTypeChecked",
    "moduleBodyStrictImport",
];

#[cfg(not(verus_keep_ghost))]
// verus-boundary 00267d8ebb5948082504cf78ed9f5ed4235ffe30393a0999521fa1f9f6db3314 Decode module-qualified order witness names for certified_order
fn validate_order(owner: &str, name: &str, args: &[&str]) -> Result<()> {
    let (scope, suffix, model) = match owner {
        MODULE | CONGRUENCES => (MOD_PREFIX, "_proof_3", "Module"),
        RING => (RING_PREFIX, "_proof_1", "Ring"),
        _ => bail!("invalid quotient order owner {owner}"),
    };
    let order = format!("{scope}.instLEQOfOrderedAdd");
    let tail = name
        .strip_prefix(scope)
        .context("incorrect quotient owner")?;
    let linear = owner == MODULE && tail == ".instIsLinearPreorderQ";
    let expected = if owner == CONGRUENCES {
        matches!(tail, ".of_le" | ".of_not_le" | ".of_lt" | ".of_not_lt")
    } else {
        linear
            || matches!(
                tail,
                ".instLEQOfOrderedAdd"
                    | ".instLTQOfOrderedAdd"
                    | ".instIsPreorderQ"
                    | ".instOrderedAddQ"
            )
    };
    let base = "OmegaChecks.InitBoundaries.EnvelopeOrder.";
    let lower = model.to_lowercase();
    let mut fields = vec![
        order.clone(),
        format!("{order}.{suffix}"),
        format!("{base}propextFrom{model}Lift"),
        format!("{base}{lower}LiftFromPropext"),
    ];
    if linear {
        fields[2] = "OmegaChecks.InitBoundaries.LinearEnvelopeOrder.propextFromLinearLift".into();
        fields[3] = "OmegaChecks.InitBoundaries.LinearEnvelopeOrder.linearLiftFromPropext".into();
    }
    if name == order {
        fields.push(format!("{base}{lower}OrderFromPropext"));
    }
    if tail == ".instLTQOfOrderedAdd" {
        fields.push(format!("{base}{lower}StrictOrderFromPropext"));
    }
    ensure!(
        certified_order(expected, args == fields),
        "invalid quotient order formation dependency for {owner}/{name}"
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4d1fe83ff1d89bed5f180b9c6173021b23aeef40f2f3564e30c8c7ec465ecad6 Validate the pinned schema and witness strings of 18 compiler certificate streams
pub fn annotations(data: &Value) -> Result<Map<Site, Value>> {
    let mut result: Map<Site, Value> = Map::new();
    for kind in CHECKS {
        let key = format!("certified{kind}");
        let Some(rows) = data.get(&key) else { continue };
        for raw in rows.as_array().context("expected list of certificates")? {
            let fields = raw
                .as_array()
                .context("expected certificate fields")?
                .iter()
                .map(|v| v.as_str().context("expected string field"))
                .collect::<Result<Vec<_>>>()?;
            let &[owner, name, ref values @ ..] = fields.as_slice() else {
                bail!("truncated {key} certificate")
            };
            let entry = result
                .entry((owner.into(), name.into()))
                .or_insert_with(|| json!({}));
            let mut mark = |key: &str, value: Value| -> Result<()> {
                ensure!(
                    entry.get(key).is_none(),
                    "repeated {kind} certificate for {owner}/{name}"
                );
                entry[key] = value;
                Ok(())
            };
            match (kind, values) {
                ("ChoiceEndpoints", [a, b]) => mark("endpoint", json!([a, b]))?,
                ("FormationArguments", [a, b, c]) => mark("formation", json!([a, b, c]))?,
                ("TransportPaths", [a]) => mark("transport", json!(a))?,
                ("RepresentativeRefutations", [a, b]) => mark("refutation", json!([a, b]))?,
                ("ImportAllOriginalTypes", [a, b]) => {
                    ensure!([*a, *b] == TOKENS, "wrong Promise tokens");
                    mark("importAllOriginalTypeChecked", json!(true))?;
                }
                ("OrderTypeDependencies", [dep, proof]) => {
                    let lemma = match *dep {
                        "Lean.Order.ImplicationOrder.instOrder" => "propextOfImplicationOrder",
                        "Lean.Order.ReverseImplicationOrder.instOrder" => {
                            "propextOfReverseImplicationOrder"
                        }
                        _ => bail!("invalid pinned implication order certificate"),
                    };
                    ensure!(
                        owner == ORDER
                            && *proof
                                == format!("OmegaChecks.InitBoundaries.InternalOrder.{lemma}")
                            && entry["originalTypeOrderDependencies"].get(*dep).is_none(),
                        "invalid pinned implication order certificate"
                    );
                    entry["originalTypeOrderDependencies"][*dep] = json!(proof);
                }
                ("ChoiceTypeDependencies", [operand, proof]) => {
                    ensure!(
                        CHOICES
                            .iter()
                            .any(|(o, n, op, w)| (*o, *n, *op) == (owner, name, *operand)
                                && *proof == format!("OmegaChecks.InitBoundaries.{w}")),
                        "invalid choice operand certificate"
                    );
                    mark("originalTypeChoiceDependency", json!(operand))?;
                }
                ("RingInstanceFormations" | "EnvelopeTypeDependencies", [instance, refuter]) => {
                    let ring = kind == "RingInstanceFormations";
                    let tail = name
                        .strip_prefix(if ring { RING_PREFIX } else { MOD_PREFIX })
                        .context("invalid instance prefix")?;
                    let valid = match (owner, ring) {
                        (RING, true) => matches!(
                            tail,
                            ".toQ_natCast"
                                | ".toQ_pow"
                                | ".instNoNatZeroDivisorsQOfAddRightCancel"
                                | ".instIsCharPQOfAddRightCancel"
                                | ".instOrderedRingQOfLawfulOrderLTOfExistsAddOfLT"
                        ),
                        (MODULE, false) => matches!(
                            tail,
                            ".toQ_add"
                                | ".toQ_smul"
                                | ".toQ_zero"
                                | ".instNoNatZeroDivisorsQOfAddRightCancel"
                        ),
                        (CONGRUENCES, false) => matches!(tail, ".add_congr" | ".smul_congr"),
                        _ => false,
                    };
                    ensure!(
                        valid
                            && *instance == if ring { RING_INSTANCE } else { INSTANCE }
                            && *refuter == REFUTER,
                        "invalid envelope instance certificate"
                    );
                    mark(
                        if ring {
                            "quotientRingFormation"
                        } else {
                            "originalTypeEnvelopeInstance"
                        },
                        json!(instance),
                    )?;
                }
                ("SemiringEquations", [proof]) => {
                    let expected =
                        match name.strip_prefix("Lean.Grind.CommRing.Expr.denoteSAsRing.") {
                            Some("eq_4") => "addImage",
                            Some("eq_5") => "mulImage",
                            Some("eq_6") => "powImage",
                            Some("eq_def") => "casesEq",
                            _ => bail!("invalid semiring equation"),
                        };
                    ensure!(
                        owner == IMAGE
                            && *proof == format!("OmegaChecks.InitPort.SemiringImage.{expected}"),
                        "invalid semiring computation certificate"
                    );
                    mark("semiringImageEquation", json!(proof))?;
                }
                ("SpecifiedChoice", [operand, law, witness]) => {
                    let expected = match (owner, name) {
                        (
                            "Init.Data.Option.Lemmas",
                            "Option.choice_eq_some" | "Option.choice_eq_default",
                        ) => (
                            "Option.choice",
                            "Option.isSome_choice",
                            "OmegaChecks.InitBoundaries.OptionSelector.fromSome",
                        ),
                        (ORDER, "Lean.Order.flat_csup_eq" | "Lean.Order.flat_csup_is_sup") => (
                            "Lean.Order.flat_csup",
                            "OmegaChecks.InitBoundaries.InternalOrder.officialFlatPresence",
                            "OmegaChecks.InitBoundaries.InternalOrder.choiceFromFlatPresence",
                        ),
                        _ => bail!("unknown specified selector"),
                    };
                    ensure!(
                        expected == (*operand, *law, *witness)
                            && data["declarations"]
                                .as_array()
                                .context("declarations")?
                                .iter()
                                .any(|r| r["module"] == owner
                                    && r["name"] == *operand
                                    && r["impliesAxiom"] == "Classical.choice"
                                    && enabled(r, "requiredBehavior")
                                    && r["matchingNameAndModule"] == false
                                    && r["reductionWitness"] == *witness),
                        "invalid specified selector certificate"
                    );
                    mark("specifiedChoiceOperand", json!(operand))?;
                    mark("specifiedChoiceObservation", json!(law))?;
                }
                ("EnvelopeOrderFormations", args) => {
                    validate_order(owner, name, args)?;
                    mark("quotientOrderFormation", json!(args[0]))?;
                }
                ("EnvelopeOrderCoherence", [instance, coherence, forward, reverse]) => {
                    let order = match name.strip_prefix(MOD_PREFIX) {
                        Some(".mk_le_mk" | ".toQ_le") => "LE",
                        Some(".toQ_lt") => "LT",
                        _ => bail!("unknown comparison"),
                    };
                    ensure!(
                        owner == MODULE
                            && *instance == format!("{MOD_PREFIX}.inst{order}QOfOrderedAdd")
                            && *coherence == format!("{MOD_PREFIX}.instLEQOfOrderedAdd._proof_3")
                            && *forward
                                == "OmegaChecks.InitBoundaries.EnvelopeOrder.propextFromModuleLift"
                            && *reverse
                                == "OmegaChecks.InitBoundaries.EnvelopeOrder.moduleLiftFromPropext",
                        "invalid public envelope order coherence"
                    );
                    mark("originalTypeEnvelopeOrderInstance", json!(instance))?;
                }
                ("FinBoundTypes", []) => {
                    ensure!(
                        ["List", "Array"]
                            .iter()
                            .any(|c| owner == format!("Init.Data.{c}.Find")
                                && name == format!("{c}.findFinIdx?_eq_pmap_findIdx?")),
                        "invalid finite-index proof replacement certificate"
                    );
                    mark("finBoundProofReplacementChecked", json!(true))?;
                }
                ("PointwiseOrderTypes", []) => {
                    let parts = name.split('.').collect::<Vec<_>>();
                    ensure!(
                        match (owner, parts.as_slice()) {
                            (
                                "Init.Internal.Order.Lemmas",
                                ["Lean", "Order", "List" | "Array" | "Option", n],
                            ) => n.starts_with("monotone_"),
                            (
                                "Init.Internal.Order.MonadTail",
                                ["Lean", "Order", "MonadTail", "monotone_bind_right"],
                            ) => true,
                            (ORDER, ["Lean", "Order", n]) =>
                                n.starts_with("monotone_")
                                    || matches!(*n, "chain_apply" | "is_meet_pi"),
                            _ => false,
                        },
                        "invalid pointwise order certificate"
                    );
                    mark("pointwiseOrderTypeChecked", json!(true))?;
                }
                ("FiniteConsumerTypes" | "ProjectionTypes", []) => {
                    ensure!(valid_site(owner, name), "invalid public type site");
                    mark(
                        if kind == "ProjectionTypes" {
                            "publicProjectionTypeChecked"
                        } else {
                            "finiteConsumerTypeChecked"
                        },
                        json!(true),
                    )?;
                }
                ("ModuleBodyTypes", [mode]) => {
                    ensure!(
                        (slice(owner) || owner == MODULE)
                            && (matches!(*mode, "ordinary" | "all")
                                || *mode == "with-collect"
                                    && owner == "Init.Data.Slice.Array.Lemmas"),
                        "invalid module-body conversion certificate"
                    );
                    mark("moduleBodyStrictImport", json!(mode))?;
                }
                _ => bail!("bad {key} certificate at {owner}/{name}"),
            }
        }
    }
    for (k, o, n) in [
        ("EnvelopeTypeDependencies", MODULE, INSTANCE),
        ("RingInstanceFormations", RING, RING_INSTANCE),
    ] {
        if enabled(data, &format!("certified{k}")) {
            ensure!(
                result
                    .get(&(o.into(), n.into()))
                    .is_some_and(|v| v["refutation"] == json!([n, REFUTER])),
                "{k} certificates lack the counterexample for their instance"
            );
        }
    }
    Ok(result)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 11787286b0cbf72205e15db0bb10b33b05818647a69d41cac82fa689072ec7b6 Read Lean type, safety and witness fields for runtime_compatible
fn validate_boundary(r: &Value, e: &Value, o: &str, n: &str, port: bool) -> Result<()> {
    let kind = string(r, "kind");
    let axiom = kind == "axiom";
    let unsafe_site = enabled(r, "unsafe");
    let safe = !unsafe_site && !enabled(r, "partial");
    let target = string(r, "impliesAxiom");
    let witness = enabled(r, "reductionWitness");
    let strict = enabled(r, "strictSelectionWitness");
    let runtime = enabled(r, "runtimeConflictWitness");
    let endpoint = enabled(r, "specializedEndpointType");
    let operand = string(r, "equationOperand");
    let argument = string(r, "formationArgument");
    let consequence = string(r, "logicalConsequence");
    let proof = string(r, "logicalConsequenceWitness");
    let path = string(r, "transportPathType");
    ensure!(witness == !target.is_empty(), "incomplete axiom reduction");
    ensure!(
        strict == enabled(r, "strictImpliesAxiom")
            && (!strict
                || (r["strictImpliesAxiom"] == "Classical.choice.{1}"
                    && r["strictSelectionWitness"] == format!("OmegaStrictReference.{n}")
                    && !axiom
                    && !port
                    && !witness)),
        "inconsistent strict choice reduction"
    );
    let kernel = match (o, n) {
        ("Init.Prelude", "unsafeCast") => Some(target == "sorryAx"),
        ("Init.ShareCommon", "ShareCommon.StateFactory.get") => Some(
            consequence == "False"
                && proof == "OmegaChecks.InitBoundaries.FactoryCarriers.noGetCast",
        ),
        ("Init.Data.ByteArray.Basic", "ByteArray.forInUnsafe.loop") => Some(
            consequence == "False"
                && proof == "OmegaChecks.InitBoundaries.ByteArrayReads.noForInBound",
        ),
        ("Init.Data.ByteArray.Basic", "ByteArray.foldlMUnsafe.fold") => Some(
            consequence == "False"
                && proof == "OmegaChecks.InitBoundaries.ByteArrayReads.noFoldBranchBound",
        ),
        _ => None,
    };
    if let Some(valid) = kernel {
        ensure!(
            valid && r["kernelReductionAxiom"] == "lcProof" && !port && !axiom && unsafe_site,
            "invalid pinned reduction boundary"
        );
    } else {
        ensure!(
            !enabled(r, "kernelReductionAxiom"),
            "unexpected kernel reduction axiom"
        );
    }
    let plain = !port && !witness && !strict && !runtime;
    ensure!(
        endpoint == enabled(e, "endpoint"),
        "uncertified specialized equality endpoint"
    );
    if endpoint {
        let spec = match (o, n) {
            ("Init.Classical", "Classical.choose_spec") => "Classical.choose",
            ("Init.Classical", "Exists.choose_spec") => "Exists.choose",
            ("Init.Classical", "Classical.epsilon_spec" | "Classical.epsilon_spec_aux") => {
                "Classical.epsilon"
            }
            _ => "",
        };
        ensure!(
            e["endpoint"] == json!([operand, r["operandReductionWitness"]])
                && r["specializedEndpointType"] == "Classical.choice"
                && kind == "theorem"
                && !operand.is_empty()
                && (n == format!("{operand}.congr_simp") || operand == spec)
                && r["operandImpliesAxiom"] == "Classical.choice"
                && enabled(r, "operandReductionWitness")
                && plain,
            "inconsistent specialized equality endpoint"
        );
    }
    ensure!(
        argument.is_empty() == !enabled(e, "formation"),
        "uncertified statement formation argument"
    );
    if !argument.is_empty() {
        ensure!(
            e["formation"] == json!([argument, consequence, proof])
                && kind == "theorem"
                && safe
                && enabled(r, "requiredBehavior")
                && plain
                && !endpoint,
            "inconsistent statement formation argument"
        );
        let valid = match (o, n) {
            ("Init.Core", "Quot.liftIndepPr1") => {
                argument == "Quot.indepCoherent" && consequence == "Quot.sound"
            }
            ("Init.Internal.Order.While", "Lean.Loop.forIn.eq_1") => {
                argument == "Lean.Loop.forIn" && consequence == "Classical.choice"
            }
            ("Init.WFExtrinsicFix", _) => {
                let arity = if argument.ends_with('₂') {
                    "₂"
                } else if argument.ends_with('₃') {
                    "₃"
                } else {
                    ""
                };
                let partial = argument.starts_with("WellFounded.partialExtrinsicFix");
                let base = if partial {
                    "WellFounded.partialExtrinsicFix"
                } else {
                    "WellFounded.extrinsicFix"
                };
                let suffix = n.strip_prefix(argument).unwrap_or_default();
                argument == format!("{base}{arity}")
                    && (matches!(suffix, "_eq_fix" | "_eq_apply")
                        || !partial && arity.is_empty() && suffix == "_invImage"
                        || partial
                            && (suffix == "_eq_apply_of_acc"
                                || !arity.is_empty() && suffix == "_eq_partialExtrinsicFix"))
                    && proof == format!("OmegaChecks.InitBoundaries.choiceFromFix{arity}")
                    && operand == argument
                    && r["operandReductionWitness"] == proof
                    && r["operandImpliesAxiom"] == "Classical.choice"
                    && consequence == "Classical.choice"
            }
            _ => false,
        };
        ensure!(valid, "incorrect formation argument");
    }
    ensure!(
        r["transportPathType"] == e["transport"],
        "uncertified transport path"
    );
    if !path.is_empty() {
        let (carrier, suffix) = n.split_once('.').context("invalid transport name")?;
        ensure!(
            o == "Init.Core"
                && matches!(carrier, "Quot" | "Quotient")
                && matches!(suffix, "rec" | "recOn")
                && path == format!("{carrier}.sound")
                && kind == "definition"
                && plain
                && !endpoint
                && argument.is_empty(),
            "inconsistent transport path"
        );
    }
    let refuter = string(r, "representativeRefuter");
    ensure!(
        refuter.is_empty() == !enabled(e, "refutation"),
        "uncertified representative quotient counterexample"
    );
    if !refuter.is_empty() {
        let target = if path.is_empty() { n } else { path };
        let (lemma, expected) = match (o, target) {
            ("Init.Core", "Quotient.sound") => (
                "refuteSound",
                if path.is_empty() {
                    "theorem"
                } else {
                    "definition"
                },
            ),
            ("Init.Core", "instSubsingletonSquash") => ("refuteSquash", "theorem"),
            ("Init.Core", "Quotient.decidableEq")
                if consequence == "funext" && enabled(r, "requiredBehavior") =>
            {
                ("refutePositiveDecision", "definition")
            }
            (RING, RING_INSTANCE | "Lean.Grind.CommRing.OfCommSemiring.ofCommSemiring")
            | (MODULE, INSTANCE) => ("refuteEnvelopeCancellation", "definition"),
            (RING, _)
                if matches!(
                    n.strip_prefix(RING_PREFIX),
                    Some(".neg_add_cancel" | ".add.eq_1" | ".sub.eq_1" | ".mul.eq_1" | ".neg.eq_1")
                ) =>
            {
                ("refuteEnvelopeCancellation", "theorem")
            }
            (MODULE, _)
                if matches!(
                    n.strip_prefix(MOD_PREFIX),
                    Some(
                        ".neg_add_cancel"
                            | ".add_zsmul"
                            | ".instIsPartialOrderQ"
                            | ".instIsLinearOrderQ"
                    )
                ) =>
            {
                ("refuteEnvelopeCancellation", "theorem")
            }
            _ => bail!("unknown representative quotient counterexample"),
        };
        ensure!(
            refuter == format!("OmegaChecks.InitBoundaries.RepresentativeQuotient.{lemma}")
                && e["refutation"] == json!([target, refuter])
                && kind == expected
                && safe
                && plain
                && !endpoint
                && argument.is_empty(),
            "inconsistent representative quotient counterexample"
        );
    }
    ensure!(
        !runtime
            || (!axiom
                && !witness
                && unsafe_site
                && consequence == "False"
                && proof == r["runtimeConflictWitness"]
                && enabled(r, "requiredBehavior")),
        "inconsistent runtime conflict"
    );
    let observer = match (o, n) {
        ("Init.Util", "ptrAddrUnsafe") => Some("lean_ptr_addr"),
        ("Init.Util", "isExclusiveUnsafe") => Some("lean_is_exclusive_obj"),
        ("Init.ShareCommon", "ShareCommon.Object.eq") => Some("lean_sharecommon_eq"),
        ("Init.ShareCommon", "ShareCommon.Object.hash") => Some("lean_sharecommon_hash"),
        _ => None,
    }
    .filter(|_| port);
    ensure!(
        r["checkedUnsafeRuntime"] == json!(observer)
            && (observer.is_none()
                || kind == "opaque" && unsafe_site && (o != "Init.Util" || runtime)),
        "inconsistent checked unsafe runtime"
    );
    for (field, expected) in [
        (
            "checkedPointerComparison",
            matches!(
                (o, n),
                ("Init.Util", "ptrEq" | "withPtrEqUnsafe" | "ptrEqList")
                    | ("Init.ShareCommon", "ShareCommon.Object.ptrEq")
            ),
        ),
        (
            "checkedAddressCallback",
            o == "Init.Util" && n == "withPtrAddrUnsafe",
        ),
        (
            "checkedPointerHash",
            o == "Init.ShareCommon" && n == "ShareCommon.Object.ptrHash",
        ),
        (
            "checkedEffectRunner",
            o == "Init.System.IO" && matches!(n, "unsafeBaseIO" | "unsafeEIO" | "unsafeIO"),
        ),
    ] {
        ensure!(
            r.get(field).map_or(Some(false), Value::as_bool) == Some(port && expected)
                && (!enabled(r, field)
                    || kind == "definition"
                        && unsafe_site
                        && (runtime || field == "checkedAddressCallback")),
            "inconsistent {field}"
        );
    }
    let runtime_allowed = observer.is_some()
        || [
            "checkedEffectRunner",
            "checkedPointerComparison",
            "checkedPointerHash",
        ]
        .iter()
        .any(|k| enabled(r, k));
    ensure!(
        runtime_compatible(
            port,
            axiom,
            witness,
            runtime,
            runtime_allowed,
            r["strictModule"] == format!("Omega{o}")
        ),
        "inconsistent strict match"
    );
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d769d26e6436d6769a3b266f0e9ba63b900f6d0324f47d1f35a472407eba32de Match raw compiler signatures and evidence names for safe_alternative
fn validate_type(r: &Value, e: &Value, o: &str, n: &str, port: bool) -> Result<()> {
    for key in ANNOTATIONS {
        let ok = if key.ends_with("Checked") {
            r.get(key).map_or(Some(false), Value::as_bool) == Some(enabled(e, key))
        } else if key == "originalTypeOrderDependencies" && !enabled(e, key) {
            r.get(key)
                .is_none_or(|v| v.as_object().is_some_and(|m| m.is_empty()))
        } else {
            r[key] == e[key]
        };
        ensure!(ok, "uncertified {key}");
    }
    let gap = string(r, "originalTypeGap");
    let initial = gap.split(". ").next().unwrap();
    let safe = r["unsafe"] == false && r["partial"] == false;
    let both = safe && r["strictUnsafe"] == false && r["strictPartial"] == false;
    let flags = if port {
        both
    } else {
        safe && r["strictUnsafe"].is_null() && r["strictPartial"].is_null()
    };
    let theorem = r["kind"] == "theorem";
    let unchecked = r["originalTypeChecked"] == false;
    let private = enabled(e, "importAllOriginalTypeChecked");
    let order = enabled(e, "originalTypeOrderDependencies");
    let operand = string(e, "originalTypeChoiceDependency");
    let equivalent = enabled(e, "finBoundProofReplacementChecked");
    let pointwise = enabled(e, "pointwiseOrderTypeChecked");
    let finite = enabled(e, "finiteConsumerTypeChecked");
    let projection = enabled(e, "publicProjectionTypeChecked");
    let unported = !port && safe && unchecked && r["originalTypeGap"].is_null();
    if private {
        ensure!(
            o == PROMISE
                && matches!(
                    (n, string(r, "kind")),
                    ("IO.Promise.rec", "recursor")
                        | ("IO.Promise.recOn" | "IO.Promise.casesOn", "definition")
                )
                && port
                && unchecked
                && both
                && gap == format!("missing type dependencies: {}", TOKENS[1]),
            "invalid Promise original type"
        );
    }
    if order {
        let missing = initial
            .trim_start_matches("missing type dependencies: ")
            .split(", ")
            .collect::<Set<_>>();
        ensure!(
            port && theorem
                && unchecked
                && both
                && !private
                && e["originalTypeOrderDependencies"]
                    .as_object()
                    .unwrap()
                    .keys()
                    .all(|dep| missing.contains(format!("Omega.{dep}").as_str()))
                && gap.ends_with(DETAIL),
            "inconsistent pinned order type dependency"
        );
    }
    if !operand.is_empty() {
        ensure!(
            theorem
                && unchecked
                && flags
                && !private
                && !order
                && if port {
                    gap == format!("missing type dependencies: Omega.{operand}")
                } else {
                    r["originalTypeGap"].is_null()
                },
            "inconsistent choice dependency"
        );
    }
    for (field, target) in [
        ("semiringImageEquation", RING_INSTANCE),
        (
            "originalTypeEnvelopeOrderInstance",
            string(e, "originalTypeEnvelopeOrderInstance"),
        ),
    ] {
        ensure!(
            !enabled(e, field)
                || port
                    && theorem
                    && unchecked
                    && both
                    && initial == format!("missing type dependencies: Omega.{target}"),
            "invalid {field} evidence"
        );
    }
    if enabled(e, "specifiedChoiceOperand") || enabled(e, "quotientRingFormation") {
        ensure!(
            unported && theorem,
            "inconsistent selector or ring formation"
        );
    }
    if enabled(e, "quotientOrderFormation") {
        ensure!(
            unported && (theorem && e["quotientOrderFormation"] != n || r["kind"] == "definition"),
            "inconsistent quotient order formation"
        );
    }
    if enabled(e, "originalTypeEnvelopeInstance") {
        ensure!(
            port == (o == MODULE && !n.ends_with(".instNoNatZeroDivisorsQOfAddRightCancel"))
                && theorem
                && unchecked
                && flags
                && if port {
                    initial == format!("missing type dependencies: Omega.{INSTANCE}")
                } else {
                    initial.is_empty()
                },
            "inconsistent module instance"
        );
    }
    let common = safe_alternative(
        safe,
        r["strictUnsafe"] == false && r["strictPartial"] == false,
        port,
        unchecked,
        private,
        !operand.is_empty(),
    );
    if equivalent {
        ensure!(
            common
                && theorem
                && !order
                && r["unchangedTypeAxioms"] == json!(["propext"])
                && gap.ends_with(DETAIL),
            "invalid Fin bound proof replacement"
        );
    }
    if pointwise {
        let instance = match n {
            "Lean.Order.monotone_readerTRun" => "instPartialOrderReaderT",
            "Lean.Order.monotone_stateTRun" => "instPartialOrderStateT",
            "Lean.Order.monotone_stateRefT'Run" => "instPartialOrderStateRefT'",
            _ => "instOrderPi",
        };
        ensure!(
            common
                && theorem
                && !order
                && !equivalent
                && gap == format!("missing type dependencies: Omega.Lean.Order.{instance}{DETAIL}"),
            "invalid pointwise order proposition"
        );
    }
    if finite {
        ensure!(
            common
                && !order
                && !equivalent
                && !pointwise
                && candidate(r, "finite")
                && matches!(
                    string(r, "kind"),
                    "theorem" | "definition" | "constructor" | "recursor"
                ),
            "invalid finite consumer"
        );
    }
    if projection {
        ensure!(
            common
                && !finite
                && !equivalent
                && !pointwise
                && candidate(r, "projection")
                && (o != ORDER || order),
            "invalid public projection"
        );
    }
    if enabled(e, "moduleBodyStrictImport") {
        ensure!(
            common && !finite && !equivalent && !pointwise && !projection && candidate(r, "scoped"),
            "invalid module import scope"
        );
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub struct Checked {
    pub unresolved: Vec<Site>,
    pub reductions: usize,
    pub totals: Value,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 10f17134453e7c3c8566600ca9d5e78cc323edcb434a05e82b442455ab618573 Join compiler JSON records to certificates and compute totals using classify and validate_counts
pub fn check(data: &Value) -> Result<Checked> {
    let modules = data["modules"]
        .as_array()
        .context("missing modules")?
        .iter()
        .map(|v| v.as_str().context("invalid module"))
        .collect::<Result<Set<_>>>()?;
    let mut certs = annotations(data)?;
    let v5 = data["schemaVersion"].as_u64().unwrap_or(0) >= 5;
    let mut seen = Set::new();
    let (mut matched, mut direct, mut originals, mut reductions, mut callable) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut unresolved = vec![];
    for r in data["declarations"]
        .as_array()
        .context("missing declarations")?
    {
        let key = site(r)?;
        let (o, n) = (&key.0, &key.1);
        ensure!(
            modules.contains(o.as_str()) && seen.insert(key.clone()),
            "invalid or repeated official definition site {o}/{n}"
        );
        let e = certs.remove(&key).unwrap_or(Value::Null);
        let port = r["matchingNameAndModule"]
            .as_bool()
            .context("missing match flag")?;
        validate_boundary(r, &e, o, n, port).with_context(|| format!("{o}/{n}"))?;
        if !e.is_null() || ANNOTATIONS.iter().any(|k| r.get(*k).is_some()) {
            validate_type(r, &e, o, n, port).with_context(|| format!("{o}/{n}"))?;
        }
        let axiom = r["kind"] == "axiom";
        let original = r["originalTypeChecked"] == true;
        let alternate = [
            "importAllOriginalTypeChecked",
            "finBoundProofReplacementChecked",
            "pointwiseOrderTypeChecked",
            "finiteConsumerTypeChecked",
            "publicProjectionTypeChecked",
            "semiringImageEquation",
        ]
        .iter()
        .any(|k| enabled(&e, k));
        if !axiom && (original || alternate) {
            callable += 1;
        }
        if port {
            matched += 1;
            if v5 {
                ensure!(
                    checked_match(
                        port,
                        v5,
                        original,
                        r["originalTypeGap"].is_null(),
                        r["originalTypeChecked"] == false,
                        enabled(r, "originalTypeGap")
                    ),
                    "inconsistent original type check for {o}/{n}"
                );
                originals += usize::from(original);
            }
        }
        let exception = if port {
            alternate
                || enabled(&e, "originalTypeChoiceDependency")
                || enabled(&e, "originalTypeEnvelopeInstance")
                || enabled(&e, "originalTypeEnvelopeOrderInstance")
        } else {
            [
                "specifiedChoiceOperand",
                "originalTypeChoiceDependency",
                "endpoint",
                "formation",
                "refutation",
                "quotientOrderFormation",
                "quotientRingFormation",
                "originalTypeEnvelopeInstance",
            ]
            .iter()
            .any(|k| enabled(&e, k))
                || e["transport"] == "Quot.sound"
        };
        match policy::classify(
            port,
            axiom,
            enabled(r, "reductionWitness") || enabled(r, "strictSelectionWitness"),
            enabled(r, "unsafe"),
            exception,
            v5,
            original,
        ) {
            Coverage::Axiom => direct += 1,
            Coverage::Reduction => reductions += 1,
            Coverage::Unresolved => unresolved.push(key),
            _ => {}
        }
    }
    ensure!(
        certs.is_empty(),
        "certificate has no declaration: {:?}",
        certs.keys().next()
    );
    let summary = &data["summary"];
    let count = |k: &str| -> Result<usize> {
        Ok(summary[k]
            .as_u64()
            .with_context(|| format!("invalid count {k}"))?
            .try_into()?)
    };
    ensure!(
        validate_counts(
            seen.len(),
            count("declarations")?,
            matched,
            count("matchingNameAndModule")?,
            direct,
            count("directAxioms")?
        ),
        "official inventory counts do not agree with its definition sites"
    );
    if v5 {
        ensure!(
            originals == count("originalTypesChecked")?,
            "original type count does not agree with the checked sites"
        );
    }
    for (k, field) in COUNTS {
        let expected = data[format!("certified{k}")].as_array().map_or(0, Vec::len);
        ensure!(
            summary.get(field).map_or(Some(0), Value::as_u64) == Some(expected as u64),
            "inconsistent {field} count"
        );
    }
    let n = seen.len() - direct;
    let exceptions = n
        .checked_sub(callable + unresolved.len())
        .context("overlapping coverage categories")?;
    let totals = json!({"publicNonAxioms":n,"callableAtOriginalType":callable,"certifiedExceptions":exceptions,"unresolved":unresolved.len()});
    Ok(Checked {
        unresolved,
        reductions,
        totals,
    })
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn validate_counts(sites: usize, expected: usize, matched: usize, expected_matched: usize,
    direct: usize, expected_direct: usize) -> (valid: bool)
    ensures valid == (sites != 0 && sites == expected && matched == expected_matched &&
        direct == expected_direct),
{
    sites != 0 && sites == expected && matched == expected_matched && direct == expected_direct
}

pub fn required_candidate(matched: bool, unchecked: bool, category_matches: bool) -> (selected: bool)
    ensures selected == (matched && unchecked && category_matches),
{
    matched && unchecked && category_matches
}

pub fn runtime_compatible(port: bool, axiom: bool, reduction: bool, conflict: bool, observed: bool,
    correct_owner: bool) -> (ok: bool)
    ensures ok == (!port || !axiom && !reduction && (!conflict || observed) && correct_owner),
{
    !port || !axiom && !reduction && (!conflict || observed) && correct_owner
}

pub fn checked_match(matched: bool, v5: bool, original: bool, gap_missing: bool,
    not_checked: bool, gap_nonempty: bool) -> (ok: bool)
    ensures ok == (!matched || !v5 || (original && gap_missing) || (not_checked && gap_nonempty)),
{
    !matched || !v5 || original && gap_missing || not_checked && gap_nonempty
}

pub fn safe_alternative(safe: bool, strict_safe: bool,
    matched: bool, unchecked: bool, private_type: bool, choice: bool) -> (ok: bool)
    ensures ok == (matched && unchecked && safe && strict_safe && !private_type && !choice),
{
    matched && unchecked && safe && strict_safe && !private_type && !choice
}

pub fn certified_order(name_allowed: bool, expected_witnesses: bool) -> (ok: bool)
    ensures ok == (name_allowed && expected_witnesses),
{
    name_allowed && expected_witnesses
}
}
