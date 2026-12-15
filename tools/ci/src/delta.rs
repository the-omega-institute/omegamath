use super::*;

// verus-boundary 7dc622f6e7c7f7042a64b523b7df8a5dc04b6248b1fa5e020706da7f28e469a2 Parses an event commit ID and reports a diagnostic for bytes rejected by hex.
fn oid(value: &str) -> Result<&str> {
    ensure!(
        policy::hex(value.as_bytes(), 40),
        "expected a full Git commit ID, got {value:?}"
    );
    Ok(value)
}

// verus-boundary be8e7478a47396e256d94dfa700e9da7f0aaded64b8e6e50a37239bd1f244899 Runs Git on the checkout and event endpoints, retaining the raw NUL-delimited diff.
pub(super) fn scope(
    run: &mut Run<'_>,
    event: &str,
    payload: &Value,
    candidate: &str,
) -> Result<(Option<String>, Vec<u8>)> {
    oid(candidate)?;
    ensure!(
        capture(run, "git", &["rev-parse", "--verify", "HEAD"])? == candidate,
        "checked out HEAD differs from the GitHub candidate"
    );
    let base = match event {
        "workflow_dispatch" => return Ok((None, vec![])),
        "pull_request" => {
            let ancestry = capture(run, "git", &["rev-list", "--parents", "-n", "1", candidate])?;
            let parents: Vec<_> = ancestry.split_whitespace().collect();
            let head = oid(payload["pull_request"]["head"]["sha"]
                .as_str()
                .context("missing event PR head")?)?;
            ensure!(
                policy::merge_valid(
                    parents.len().saturating_sub(1),
                    parents.first() == Some(&candidate),
                    parents.get(2) == Some(&head)
                ),
                "candidate must be a two-parent merge with the event PR head as second parent"
            );
            oid(parents[1])?.to_owned()
        }
        "push" => {
            ensure!(
                payload["after"] == candidate,
                "checked out candidate differs from push after"
            );
            let base = oid(payload["before"].as_str().context("missing push before")?)?;
            if base == "0".repeat(40) {
                return Ok((None, vec![]));
            }
            if !run(
                Command::new("git").args(["cat-file", "-e", &format!("{base}^{{commit}}")]),
                b"",
            )?
            .status
            .success()
            {
                capture(
                    run,
                    "git",
                    &[
                        "fetch",
                        "--no-tags",
                        "--no-write-fetch-head",
                        "origin",
                        base,
                    ],
                )?;
            }
            base.into()
        }
        _ => bail!("unsupported check event {event:?}"),
    };
    let changed = checked(
        run,
        Command::new("git").args([
            "diff",
            "--no-renames",
            "--name-only",
            "-z",
            &base,
            candidate,
            "--",
        ]),
        b"",
    )?;
    ensure!(
        changed.is_empty() || changed.ends_with(&[0]),
        "unterminated git diff"
    );
    Ok((Some(base), changed))
}

// verus-boundary a4ace0f902df7cc64b77d3a4d72eed92cea1a7403fedb45966e16fc9949815af Reads Git tree membership and decodes changed path records for policy selection.
pub(super) fn select(
    run: &mut Run<'_>,
    base: Option<&str>,
    changed: &[u8],
) -> Result<policy::Selection> {
    let mut ci = false;
    let mut comparison = false;
    let mut lean = false;
    let mut public = false;
    let mut tests = false;
    for path in std::str::from_utf8(changed)?.split_terminator('\0') {
        let shared = matches!(
            path,
            "lean-toolchain" | "lake-manifest.json" | "lakefile.toml"
        );
        let release = matches!(
            path,
            ".github/workflows/release.yml" | "tools/ci/src/build.rs"
        );
        ci |= matches!(
            path,
            ".github/workflows/check.yml"
                | "tools/ci/src/delta.rs"
                | "tools/ci/src/main.rs"
                | "tools/ci/src/policy.rs"
                | "tools/ci/src/workflow.rs"
                | "tools/ci/Cargo.toml"
                | "tools/ci/Cargo.lock"
        );
        tests |= release || path.starts_with("tools/ci/");
        comparison |= path.strip_prefix("checks/mathlib/").is_some_and(|p| {
            p.ends_with(".lean")
                || matches!(p, "lean-toolchain" | "lake-manifest.json" | "lakefile.toml")
        });
        lean |= shared
            || (path.ends_with(".lean")
                && (path.starts_with("strict/") || path.starts_with("src/")));
        comparison |= path.starts_with("tools/audit/") || path.starts_with("tools/initport/");
        public |= shared
            || release
            || (path.ends_with(".lean")
                && matches!(
                    path.strip_prefix("src/")
                        .and_then(|s| s.split('/').next())
                        .map(|s| s.trim_end_matches(".lean")),
                    Some("OmegaInit" | "OmegaMathlib" | "OmegaMath" | "OmegaBuild")
                ));
    }
    let initial = match base {
        Some(base) if !ci => capture(
            run,
            "git",
            &["ls-tree", base, "--", "tools/audit/src/main.rs"],
        )?
        .is_empty(),
        _ => true,
    };
    Ok(policy::select(initial, ci, comparison, lean, public, tests))
}

// verus-boundary d5fdcc8d662357d358269e5f578149955e5be3c9ac8afc9dc0ac707f8add5b61 Parses the event file and emits the changed path file and GitHub outputs.
pub fn write(run: &mut Run<'_>, env: &Env, path: &Path) -> Result<()> {
    let payload: Value = serde_json::from_slice(&fs::read(required(env, "GITHUB_EVENT_PATH")?)?)?;
    let candidate = required(env, "GITHUB_SHA")?;
    let (base, changed) = scope(
        run,
        required(env, "GITHUB_EVENT_NAME")?,
        &payload,
        candidate,
    )?;
    let selected = select(run, base.as_deref(), &changed)?;
    fs::write(path, changed)?;
    println!(
        "Omega CI candidate {candidate}, base {}",
        base.as_deref().unwrap_or("initial")
    );
    for (name, flag) in [
        ("full", selected.full),
        ("lean", selected.lean),
        ("public", selected.public),
        ("ci-tests", selected.ci_tests),
    ] {
        println!("{name}={flag}");
        append(env, "GITHUB_OUTPUT", &format!("{name}={flag}"))?;
    }
    Ok(())
}
