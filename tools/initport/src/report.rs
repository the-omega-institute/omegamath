use super::*;
use build::{Inventory, inventory, pairs};
use consumers::certificates;
use coverage::{ANNOTATIONS, CHECKS, COUNTS, Checked, annotations, check, enabled, site, string};

const FIELDS: &[&str] = &[
    "module",
    "declaration",
    "kind",
    "unsafe",
    "partial",
    "upstreamAxioms",
    "impliesAxiom",
    "firstDependencyPath",
    "reason",
    "reductionWitness",
    "logicalConsequence",
    "logicalConsequenceWitness",
    "requiredBehavior",
    "abstractedDependency",
    "runtimeConflictWitness",
    "equationOperand",
    "operandImpliesAxiom",
    "operandReductionWitness",
    "unchangedTypeAxioms",
    "unsafePackedObservation",
    "strictImpliesAxiom",
    "strictSelectionWitness",
    "unconditionalLogicalConsequence",
    "unconditionalLogicalConsequenceWitness",
    "specializedEndpointType",
    "strictConstructorIff",
    "formationArgument",
    "transportPathType",
    "pinnedLiftCoherenceRefuter",
    "strictLogicalConsequence",
    "strictLogicalConsequenceWitness",
    "strictEquivalenceWitness",
    "representativeRefuter",
    "refinedQuotientConsequence",
    "originalTypeGap",
    "importAllOriginalTypeChecked",
    "originalTypeOrderDependencies",
    "originalTypeChoiceDependency",
    "finBoundProofReplacementChecked",
    "pointwiseOrderTypeChecked",
    "finiteConsumerTypeChecked",
    "publicProjectionTypeChecked",
    "moduleBodyStrictImport",
    "originalTypeEnvelopeInstance",
    "originalTypeEnvelopeOrderInstance",
    "quotientOrderFormation",
    "quotientRingFormation",
    "specifiedChoiceOperand",
    "specifiedChoiceObservation",
    "semiringImageEquation",
];

// verus-boundary a0e9b027df8f9487afd5d401435fad22500ec2252a6331c88acc693cdff21b62 Recompute live compiler certificates and run exact-root replay on the product
pub fn verify(data: &Value, product: &Path, checked: &Checked) -> Result<()> {
    let rows = data["declarations"]
        .as_array()
        .context("missing declarations")?;
    let matched = rows.iter().filter(|r| r["matchingNameAndModule"] == true);
    let missing = matched
        .clone()
        .filter(|r| r["strictNativeSignature"] == false)
        .collect::<Vec<_>>();
    let unsafe_sites = matched
        .clone()
        .filter(|r| r["strictUnsafe"] != r["unsafe"] || r["strictPartial"] != r["partial"])
        .collect::<Vec<_>>();
    let fresh = matched.clone().all(|r| {
        r["originalTypeChecked"] == true
            || [
                "originalTypeChoiceDependency",
                "originalTypeEnvelopeInstance",
                "semiringImageEquation",
                "originalTypeEnvelopeOrderInstance",
                "finBoundProofReplacementChecked",
                "pointwiseOrderTypeChecked",
                "finiteConsumerTypeChecked",
                "publicProjectionTypeChecked",
                "importAllOriginalTypeChecked",
            ]
            .iter()
            .any(|k| enabled(r, k))
    });
    if !policy::ready_for_replay(
        checked.unresolved.len(),
        missing.len(),
        unsafe_sites.len(),
        fresh,
    ) {
        if !checked.unresolved.is_empty() {
            let examples = checked
                .unresolved
                .iter()
                .take(3)
                .map(|(o, n)| format!("{o}/{n}"))
                .collect::<Vec<_>>()
                .join(", ");
            let count = |field: &str| rows.iter().filter(|r| enabled(r, field)).count();
            bail!(
                "{} unresolved public non-axiom definition sites; {} checked safe reductions; {} runtime conflicts, {} specialized endpoints, {} formation boundaries, {} representative models and {} embedding equations. Examples: {examples}. See init-gaps.tsv.",
                checked.unresolved.len(),
                checked.reductions,
                rows.iter()
                    .filter(|r| enabled(r, "runtimeConflictWitness")
                        && r["matchingNameAndModule"] != true)
                    .count(),
                count("specializedEndpointType"),
                rows.iter()
                    .filter(|r| enabled(r, "formationArgument")
                        || r["transportPathType"] == "Quot.sound")
                    .count(),
                count("representativeRefuter"),
                count("originalTypeEnvelopeInstance")
            );
        }
        ensure!(
            fresh,
            "matched declarations require a fresh strict check of each original type"
        );
        let (sites, reason) = if !missing.is_empty() {
            (missing, "lack their official native signatures")
        } else {
            (unsafe_sites, "differ in safety or partiality")
        };
        let examples = sites
            .iter()
            .take(3)
            .map(|r| format!("{}/{}", string(r, "module"), string(r, "name")))
            .collect::<Vec<_>>()
            .join(", ");
        bail!(
            "{} matched definitions {reason}. Examples: {examples}. See init-inventory.json.",
            sites.len()
        );
    }
    for kind in &CHECKS[4..] {
        let key = format!("certified{kind}");
        if enabled(data, &key) {
            ensure!(
                json!(certificates(product, rows, kind)?) == data[&key],
                "live {kind} certificates differ from inventory"
            );
        }
    }
    let roots = data["modules"]
        .as_array()
        .context("missing module list")?
        .iter()
        .map(|v| {
            Ok(format!(
                "Omega{}",
                v.as_str().context("invalid module name")?
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let lib = product.join("lib");
    lake(true)
        .args(["build", "omegaAudit", "+OmegaChecks.Interface.Equations"])
        .run()?;
    helper(true, "ExportAxioms")
        .arg("--check")
        .arg(&lib)
        .args(&roots)
        .run()?;
    lake(true)
        .args([
            "env",
            "checks/mathlib/.lake/build/bin/omegaAudit",
            "--exact-roots",
        ])
        .arg(lib)
        .args(&roots)
        .arg("--")
        .args(&roots)
        .run()
}

// verus-boundary 1a8adc6054120eb7a8dcc5a76514498eb073c366dc4826d71d28ecbde58678ea Encode a TSV record with escaped field delimiters and quotes
fn record(writer: &mut impl std::io::Write, row: &[String]) -> Result<()> {
    for (i, value) in row.iter().enumerate() {
        if i > 0 {
            write!(writer, "\t")?;
        }
        if value.contains(['\t', '\n', '"']) {
            write!(writer, "\"{}\"", value.replace('"', "\"\""))?;
        } else {
            write!(writer, "{value}")?;
        }
    }
    writeln!(writer)?;
    Ok(())
}

// verus-boundary 99322b5e9f8f9de76742e867a8b7dea48032584631786d29daab3066c265a30e Resolve compiler inventory references and write gap and reduction TSV files
pub fn reports(
    stage: &Path,
    rows: &[Value],
    attempts: &Inventory,
    rejected: &Map<String, String>,
) -> Result<()> {
    use std::io::{BufWriter, Write};
    let mut gaps = BufWriter::new(fs::File::create(stage.join("init-gaps.tsv"))?);
    let mut reductions =
        BufWriter::new(fs::File::create(stage.join("init-public-reductions.tsv"))?);
    writeln!(gaps, "{}", FIELDS.join("\t"))?;
    writeln!(
        reductions,
        "module\tdeclaration\tsealedDefinition\tstrictDependencyPath\tofficialReductionMechanism"
    )?;
    let mut owners: Map<&str, Vec<&str>> = Map::new();
    for (o, n) in attempts.keys() {
        owners.entry(n).or_default().push(o);
    }
    let mut conflicts: Map<&str, Vec<&str>> = Map::new();
    for r in rows {
        let n = string(r, "name");
        if rejected.get(n).is_some_and(|reason| {
            reason.starts_with("distinct official declarations under the same name")
        }) {
            conflicts.entry(n).or_default().push(string(r, "module"));
        }
    }
    for sites in conflicts.values_mut() {
        sites.sort();
    }
    for r in rows {
        let key = site(r)?;
        let (o, n) = (&key.0, &key.1);
        if let Some(path) = r["publicReductionBoundary"]
            .as_array()
            .filter(|p| !p.is_empty())
        {
            let names = path
                .iter()
                .map(|v| v.as_str().context("invalid reduction path"))
                .collect::<Result<Vec<_>>>()?;
            record(
                &mut reductions,
                &[
                    o.clone(),
                    n.clone(),
                    names.last().unwrap().to_string(),
                    names.join(" -> "),
                    string(r, "officialReductionMechanism").into(),
                ],
            )?;
        }
        if r["originalTypeChecked"] == true || r["kind"] == "axiom" {
            continue;
        }
        let mut path = vec![n.clone()];
        let (mut reason, mut dep) = if let Some(v) = attempts.get(&key) {
            v.clone()
        } else if let Some(sites) = owners.get(n.as_str()) {
            (
                format!(
                    "no candidate at this defining module (attempted in {})",
                    sites.join(", ")
                ),
                String::new(),
            )
        } else {
            ("outside selected roots".into(), String::new())
        };
        while !dep.is_empty() && !path.contains(&dep) {
            path.push(dep.clone());
            let owner = match owners.get(dep.as_str()).map(Vec::as_slice) {
                Some([single]) => *single,
                sites => {
                    reason = if sites.is_some() {
                        "ambiguous candidate dependency owner"
                    } else {
                        "dependency missing from candidate inventory"
                    }
                    .into();
                    dep.clear();
                    break;
                }
            };
            (reason, dep) = attempts[&(owner.to_owned(), dep)].clone();
        }
        let last = path.last().unwrap();
        if reason == "no computation correspondence"
            && let Some(rejection) = rejected.get(last)
        {
            reason = rejection.clone();
        }
        if let Some(sites) = conflicts.get(last.as_str()) {
            reason = format!(
                "{}. Public Init definition sites: {}",
                rejected[last],
                sites.join(", ")
            );
        }
        if path.contains(&dep) {
            reason = format!("dependency cycle through {dep}");
        }
        if r["matchingNameAndModule"] == true {
            reason = string(r, "originalTypeGap").into();
        }
        let mut values = Vec::new();
        for &k in FIELDS {
            let text = match k {
                "declaration" => n.clone(),
                "firstDependencyPath" => path.join(" -> "),
                "reason" => reason.lines().collect::<Vec<_>>().join(" "),
                "upstreamAxioms" | "unchangedTypeAxioms" => r
                    [if k == "upstreamAxioms" { "axioms" } else { k }]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str)
                .collect::<Vec<_>>()
                .join(","),
                "originalTypeOrderDependencies" if enabled(r, k) => format!(
                    "{{{}}}",
                    r[k].as_object()
                        .unwrap()
                        .iter()
                        .map(|(key, v)| format!("{}: {v}", json!(key)))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                "unsafe" | "partial" => r[k].to_string(),
                _ => match &r[k] {
                    Value::Bool(true) => "true".into(),
                    Value::String(s) => s.clone(),
                    _ => String::new(),
                },
            };
            values.push(text);
        }
        record(&mut gaps, &values)?;
    }
    reductions.flush()?;
    gaps.flush()?;
    Ok(())
}

// verus-boundary 6c3ffaf280cccf4d45c157f34a0725b3a2a5e748b95b8fa631c45dbee8b294fb Refresh Lean certificates and publish checked inventory and TSV files
pub fn report(product: &Path, require_complete: bool) -> Result<()> {
    let temp = tempfile::tempdir_in(product)?;
    let stage = temp.path();
    let lib = product.join("lib");
    let path = stage.join("init-inventory.json");
    lake(true)
        .args([
            "build",
            "+OmegaChecks.InitInventory",
            "+OmegaChecks.InitInventory.LinearEnvelopeOrder",
            "+OmegaChecks.InitPort.Translation",
            "+OmegaChecks.InitPort.StrictReplay",
            "+OmegaChecks.InitPort.PublicTypeClient",
            "+OmegaChecks.InitPort.SemiringImage",
            "+OmegaChecks.InitPort.Alternatives.InternalOrder",
        ])
        .run()?;
    helper(true, "../InitInventory")
        .arg(&lib)
        .arg(&path)
        .run()?;
    let mut data = read_json(&path)?;
    let attempts = inventory(product)?;
    for kind in &CHECKS[4..] {
        let checked = certificates(
            product,
            data["declarations"]
                .as_array()
                .context("missing declarations")?,
            kind,
        )?;
        if let Some((_, field)) = COUNTS.iter().find(|(k, _)| k == kind) {
            data["summary"][*field] = json!(checked.len());
        }
        data[format!("certified{kind}")] = json!(checked);
    }
    let certs = annotations(&data)?;
    let rows = data["declarations"]
        .as_array_mut()
        .context("missing declarations")?;
    for row in &mut *rows {
        if let Some(e) = certs.get(&site(row)?) {
            for key in ANNOTATIONS {
                if let Some(v) = e.get(key) {
                    row[key] = v.clone();
                }
            }
        }
    }
    consumers::strict(&lib, stage, &attempts, rows)?;
    let checked = check(&data)?;
    data["summary"]["coverage"] = checked.totals.clone();
    reports(
        stage,
        data["declarations"].as_array().unwrap(),
        &attempts,
        &pairs(&product.join("interface-rejections.jsonl"))?,
    )?;
    fs::write(&path, format!("{data}\n"))?;
    for file in [
        "init-public-reductions.tsv",
        "init-inventory.json",
        "init-gaps.tsv",
    ] {
        fs::rename(stage.join(file), product.join(file))?;
    }
    println!("{}", checked.totals);
    if require_complete {
        verify(&data, product, &checked)?;
    }
    Ok(())
}
