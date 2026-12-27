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
}

pub fn selection(initial: bool, ci: bool, comparison: bool, lean: bool,
              public: bool, tests: bool) -> (s: Selection)
    ensures
        s.full == (initial || ci || comparison),
        s.lean == (s.full || lean),
        s.public == (initial || ci || public),
        s.ci_tests == (initial || ci || tests),
{
    let full = initial || ci || comparison;
    Selection { full, lean: full || lean, public: initial || ci || public,
                ci_tests: initial || ci || tests }
}

pub fn merge_valid(count: usize, candidate: bool, head: bool) -> (valid: bool)
    ensures valid == (count == 2 && candidate && head),
{
    count == 2 && candidate && head
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;

// verus-boundary bf8153d01e1ba7c4cff793ad258f85ad333f22927485e657fd2fcb2f130abc65 Parses an event commit ID and reports a diagnostic for bytes rejected by hex.
#[cfg(not(verus_keep_ghost))]
fn oid(value: &str) -> Result<&str> {
    ensure!(
        policy::hex(value.as_bytes(), 40),
        "expected a full Git commit ID, got {value:?}"
    );
    Ok(value)
}

// verus-boundary 30c3f4a86a8a47336d644168133bacdaf83c30b840907562627a3ba78ec96dea Runs Git on the checkout and event endpoints, retaining the raw NUL-delimited diff.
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

// verus-boundary 1443f19b29a7424cf8bce73338c712750608172682b1cef54fe4b6014975a757 Reads Git tree membership and decodes changed path records for policy selection.
#[cfg(not(verus_keep_ghost))]
pub(super) fn select(run: &mut Run<'_>, base: Option<&str>, changed: &[u8]) -> Result<Selection> {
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
                | "tools/ci/src/snapshot.rs"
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
    Ok(selection(initial, ci, comparison, lean, public, tests))
}

// verus-boundary 8f5c523c5f36b8eb6da0613011ca27793fa603a4178a69d7ce11338715ceabd9 Parses the event file and emits the changed path file and GitHub outputs.
#[cfg(not(verus_keep_ghost))]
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
