#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub struct Selection {
    pub full: bool,
    pub lean: bool,
    pub public: bool,
    pub ci_tests: bool,
    pub cache_check: bool,
    pub audit_tests: bool,
    pub initport_tests: bool,
}

pub fn selection(initial: bool, cache_check: bool, comparison: bool, lean: bool,
              public: bool, tests: bool, audit_tests: bool, initport_tests: bool) -> (s: Selection)
    ensures
        s.full == (initial || comparison),
        s.lean == (s.full || lean),
        s.public == (initial || public),
        s.ci_tests == (initial || cache_check || tests),
        s.cache_check == cache_check,
        s.audit_tests == (s.lean || audit_tests),
        s.initport_tests == (s.lean || initport_tests),
{
    let full = initial || comparison;
    let lean = full || lean;
    Selection { full, lean, public: initial || public,
                ci_tests: initial || cache_check || tests, cache_check,
                audit_tests: lean || audit_tests, initport_tests: lean || initport_tests }
}

pub fn merge_valid(count: usize, candidate: bool, head: bool) -> (valid: bool)
    ensures valid == (count == 2 && candidate && head),
{
    count == 2 && candidate && head
}

pub fn can_scope_version(pr: bool, push: bool, branch: bool) -> (ok: bool)
    ensures ok == (pr || (push && branch)),
{
    pr || (push && branch)
}

pub fn initport_guide(record: &str) -> (is_guide: bool)
    ensures is_guide == (record@ == "src/OmegaChecks/InitPort/README.md\0"@
        || record@ == "src/OmegaChecks/InitPort/README.zh-CN.md\0"@),
{
    record == "src/OmegaChecks/InitPort/README.md\0"
        || record == "src/OmegaChecks/InitPort/README.zh-CN.md\0"
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use super::version_scope::audit_paths;

// verus-boundary 21af48fa21db5e5fd4bc2193ee7a6e95c6a186466dcf37e460e2ebedd5499124 Runs Git on the checkout and event endpoints, retaining the raw NUL-delimited diff.
#[cfg(not(verus_keep_ghost))]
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
                merge_valid(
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
                let branch = payload["ref"]
                    .as_str()
                    .and_then(|r| r.strip_prefix("refs/heads/"));
                if payload["created"] != true
                    || !branch.is_some_and(|b| !matches!(b, "" | "dev" | "main"))
                {
                    return Ok((None, vec![]));
                }
                // Use the locally fetched dev history for a newly created work branch.
                let reference = "refs/remotes/origin/dev";
                let tip = run(
                    Command::new("git").args(["show-ref", "--verify", "--quiet", reference]),
                    b"",
                )?;
                if tip.status.code() == Some(1) {
                    return Ok((None, vec![]));
                }
                ensure!(
                    tip.status.success(),
                    "cannot resolve the branch creation baseline"
                );
                let common = run(
                    Command::new("git")
                        .args(["merge-base", "--all", reference, candidate])
                        .stdout(Stdio::piped()),
                    b"",
                )?;
                if common.status.code() == Some(1) {
                    return Ok((None, vec![]));
                }
                ensure!(
                    common.status.success(),
                    "cannot find the branch creation merge base"
                );
                let bases = std::str::from_utf8(&common.stdout)?
                    .lines()
                    .collect::<Vec<_>>();
                let [base] = bases.as_slice() else {
                    return Ok((None, vec![]));
                };
                oid(base)?.to_owned()
            } else {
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

// verus-boundary e355204930a5a7c69bd14c2cfb2b9919e4ee2fecd20013e41b1982a9b0f233d9 Reads Git tree membership and decodes changed path records for policy selection.
#[cfg(not(verus_keep_ghost))]
pub(super) fn select(
    run: &mut Run<'_>,
    base: Option<&str>,
    changed: &[u8],
    version_changed: bool,
) -> Result<Selection> {
    let mut cache_check = false;
    let mut comparison = false;
    let mut lean = false;
    let mut public = version_changed;
    let mut tests = false;
    let mut audit_tests = false;
    let mut initport_tests = false;
    for path in std::str::from_utf8(changed)?.split_terminator('\0') {
        let shared = matches!(
            path,
            "lean-toolchain" | "lake-manifest.json" | "lakefile.toml"
        );
        let release = matches!(
            path,
            ".github/workflows/check.yml"
                | ".github/workflows/release.yml"
                | "tools/ci/src/build.rs"
                | "tools/ci/src/main.rs"
                | "tools/ci/Cargo.toml"
                | "tools/ci/Cargo.lock"
        );
        cache_check |= matches!(
            path,
            ".github/workflows/check.yml"
                | ".github/actions/compiler-tools/action.yml"
                | ".github/workflows/cache-release-publish.yml"
                | ".github/workflows/ci-compiler-release-writer.yml"
                | ".github/workflows/ci-lean-generation-compile.yml"
                | ".github/workflows/ci-lean-module-publication.yml"
                | ".github/workflows/ci-lean-module-verify.yml"
                | "tools/ci/src/main.rs"
                | "tools/ci/src/snapshot.rs"
                | "tools/ci/src/workflow.rs"
                | "tools/ci/src/build.rs"
                | "tools/ci/Cargo.toml"
                | "tools/ci/Cargo.lock"
        );
        tests |= release || path.starts_with("tools/ci/");
        audit_tests |= path == "tools/audit/src/tests.rs";
        initport_tests |= path == "tools/initport/src/tests.rs";
        let scoped = path == "checks/mathlib/ProductCorrespondence.lean"
            || path == "checks/mathlib/src/OmegaMathlib.lean"
            || (path.starts_with("checks/mathlib/src/OmegaMathlib/") && path.ends_with(".lean"));
        comparison |= !scoped
            && path.strip_prefix("checks/mathlib/").is_some_and(|p| {
                p.ends_with(".lean")
                    || matches!(p, "lean-toolchain" | "lake-manifest.json" | "lakefile.toml")
            });
        lean |= shared
            || scoped
            || (path.ends_with(".lean")
                && (path.starts_with("strict/") || path.starts_with("src/")));
        comparison |= (path.starts_with("tools/audit/") || path.starts_with("tools/initport/"))
            && !matches!(
                path,
                "tools/audit/src/tests.rs"
                    | "tools/initport/src/tests.rs"
                    | "tools/initport/README.md"
            );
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
        Some(base) => capture(
            run,
            "git",
            &["ls-tree", base, "--", "tools/audit/src/main.rs"],
        )?
        .is_empty(),
        _ => true,
    };
    Ok(selection(
        initial,
        cache_check,
        comparison,
        lean,
        public,
        tests,
        audit_tests,
        initport_tests,
    ))
}

// verus-boundary 265f62a3d66a0823061a9306931935ecad893fd8746ffcab1d8390a18219a6c6 Parses the event file and emits the changed path file and GitHub outputs.
#[cfg(not(verus_keep_ghost))]
pub fn write(run: &mut Run<'_>, env: &Env, path: &Path) -> Result<()> {
    let payload: Value = serde_json::from_slice(&fs::read(required(env, "GITHUB_EVENT_PATH")?)?)?;
    let candidate = required(env, "GITHUB_SHA")?;
    let event = required(env, "GITHUB_EVENT_NAME")?;
    let (base, changed) = scope(run, event, &payload, candidate)?;
    let branch = payload["ref"]
        .as_str()
        .and_then(|r| r.strip_prefix("refs/heads/"))
        .is_some_and(|b| !b.is_empty());
    let scoped = match base.as_deref() {
        Some(base) if can_scope_version(event == "pull_request", event == "push", branch) => {
            audit_paths(run, base, candidate, &changed)?
        }
        _ => changed.clone(),
    };
    let version_changed = scoped != changed;
    if version_changed {
        println!(
            "Root package version changed; retaining public package checks and scoping the audit to other changes."
        );
    }
    let selected = select(run, base.as_deref(), &scoped, version_changed)?;
    let audit_manifest = std::str::from_utf8(&scoped)?
        .split_inclusive('\0')
        .filter(|record| !initport_guide(record))
        .collect::<String>();
    fs::write(path, audit_manifest)?;
    println!(
        "Omega CI candidate {candidate}, base {}",
        base.as_deref().unwrap_or("initial")
    );
    for (name, flag) in [
        ("full", selected.full),
        ("lean", selected.lean),
        ("public", selected.public),
        ("ci-tests", selected.ci_tests),
        ("cache-check", selected.cache_check),
        ("audit-tests", selected.audit_tests),
        ("initport-tests", selected.initport_tests),
    ] {
        println!("{name}={flag}");
        append(env, "GITHUB_OUTPUT", &format!("{name}={flag}"))?;
    }
    Ok(())
}
