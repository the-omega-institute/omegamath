#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn capacity_boundaries() -> (ok: bool)
    ensures ok,
{
    let mib = 1024u64 * 1024;
    !crate::cache::fits(3, u64::MAX, u64::MAX, u64::MAX)
        && !crate::cache::fits(0, 33 * mib, 32 * mib, 128 * mib)
        && crate::cache::fits(96 * mib, 32 * mib, 32 * mib, 128 * mib)
}
}

#[cfg(test)]
use super::*;

#[test]
fn protected_push_uses_the_push_job() {
    // GitHub run 48872318665 on dev. "check" is the job name on PRs.
    assert_eq!(cache::JOB, "Omega check (push)");
}

#[cfg(test)]
use release::{ARCHIVE, MANIFEST, REPO};
#[cfg(test)]
use std::{io::Cursor, os::unix::process::ExitStatusExt, process::ExitStatus};

#[cfg(test)]
const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
#[cfg(test)]
const HEAD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
#[cfg(test)]
const BASE: &str = "cccccccccccccccccccccccccccccccccccccccc";
#[cfg(test)]
const RC: &str = "v0.2.1-rc.1";
#[cfg(test)]
const RENAMED: &str = "src/OmegaMath/New.lean\0src/OmegaMath/Old.lean\0";

#[cfg(test)]
fn vars(values: &[(&str, &str)]) -> Env {
    values
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}
#[cfg(test)]
fn ok(bytes: impl AsRef<[u8]>) -> Output {
    Output {
        status: ExitStatus::from_raw(0),
        stdout: bytes.as_ref().to_vec(),
        stderr: vec![],
    }
}
#[cfg(test)]
fn failure() -> Output {
    Output {
        status: ExitStatus::from_raw(2 << 8),
        stdout: vec![],
        stderr: b"command failed".to_vec(),
    }
}
#[cfg(test)]
fn args(cmd: &Command) -> Vec<String> {
    std::iter::once(cmd.get_program())
        .chain(cmd.get_args())
        .map(|s| s.to_string_lossy().into_owned())
        .collect()
}

#[test]
fn pr_uses_two_parents_and_preserves_both_rename_paths() {
    for parents in [
        format!("{SHA} {BASE} {HEAD}"),
        format!("{SHA} {BASE}"),
        format!("{SHA} {BASE} {SHA}"),
        format!("{SHA} {BASE} {HEAD} {HEAD}"),
    ] {
        let mut calls = vec![];
        let result = delta::scope(
            &mut |cmd, input| {
                assert!(input.is_empty());
                calls.push(args(cmd));
                Ok(ok([SHA, &parents, RENAMED][calls.len() - 1]))
            },
            "pull_request",
            &json!({"pull_request":{"head":{"sha":HEAD}}}),
            SHA,
        );
        assert_eq!(calls[0], ["git", "rev-parse", "--verify", "HEAD"]);
        assert_eq!(calls[1], ["git", "rev-list", "--parents", "-n", "1", SHA]);
        if parents == format!("{SHA} {BASE} {HEAD}") {
            assert_eq!(
                result.unwrap(),
                (Some(BASE.into()), RENAMED.as_bytes().to_vec())
            );
            assert_eq!(
                calls[2],
                [
                    "git",
                    "diff",
                    "--no-renames",
                    "--name-only",
                    "-z",
                    BASE,
                    SHA,
                    "--"
                ]
            );
        } else {
            assert!(result.is_err());
            assert_eq!(calls.len(), 2);
        }
    }
}

#[test]
fn push_uses_before_and_after_fetching_unreachable_oid_only() {
    for missing in [true, false] {
        let mut calls = vec![];
        let result = delta::scope(
            &mut |cmd, _| {
                calls.push(args(cmd));
                Ok(match calls.last().unwrap()[1].as_str() {
                    "rev-parse" => ok(SHA),
                    "cat-file" if missing => failure(),
                    "cat-file" | "fetch" => ok(""),
                    "diff" => ok(RENAMED),
                    _ => panic!(),
                })
            },
            "push",
            &json!({"before":BASE,"after":SHA}),
            SHA,
        )
        .unwrap();
        assert_eq!(result, (Some(BASE.into()), RENAMED.as_bytes().to_vec()));
        if missing {
            assert_eq!(
                calls[2],
                [
                    "git",
                    "fetch",
                    "--no-tags",
                    "--no-write-fetch-head",
                    "origin",
                    BASE
                ]
            );
        }
        assert_eq!(calls.len(), if missing { 4 } else { 3 });
        assert_eq!(&calls.last().unwrap()[5..], [BASE, SHA, "--"]);
    }
}
#[test]
fn first_push_selects_the_unique_dev_merge_base_for_work_branches() {
    for (reference, answer, expected) in [
        (
            "refs/heads/integration/checks",
            ok(format!("{BASE}\n")),
            Some(BASE),
        ),
        (
            "refs/heads/feature/checks",
            ok(format!("{BASE}\n{HEAD}\n")),
            None,
        ),
        (
            "refs/heads/feature/checks",
            Output {
                status: ExitStatus::from_raw(1 << 8),
                ..ok("")
            },
            None,
        ),
        ("refs/heads/dev", ok(""), None),
        ("refs/heads/main", ok(""), None),
    ] {
        let mut calls = vec![];
        let result = delta::scope(
            &mut |cmd, _| {
                calls.push(args(cmd));
                Ok(match calls.last().unwrap()[1].as_str() {
                    "rev-parse" => ok(SHA),
                    "show-ref" => ok(""),
                    "merge-base" => answer.clone(),
                    "diff" => ok(RENAMED),
                    _ => panic!(),
                })
            },
            "push",
            &json!({"before":"0".repeat(40),"after":SHA,"ref":reference,"created":true}),
            SHA,
        )
        .unwrap();
        assert_eq!(result.0.as_deref(), expected);
        if matches!(reference, "refs/heads/dev" | "refs/heads/main") {
            assert_eq!(calls.len(), 1);
        } else {
            assert_eq!(
                calls[1],
                [
                    "git",
                    "show-ref",
                    "--verify",
                    "--quiet",
                    "refs/remotes/origin/dev"
                ]
            );
            assert_eq!(
                calls[2],
                ["git", "merge-base", "--all", "refs/remotes/origin/dev", SHA]
            );
            assert_eq!(calls.len(), if expected.is_some() { 4 } else { 3 });
        }
        if expected.is_some() {
            assert_eq!(&calls[3][5..], [BASE, SHA, "--"]);
            assert_eq!(result.1, RENAMED.as_bytes());
        } else {
            assert!(result.1.is_empty());
        }
    }
}

#[test]
fn range_validates_sha_and_checkout_before_diff() {
    let mut git = |cmd: &mut Command, _: &[u8]| {
        assert_eq!(args(cmd), ["git", "rev-parse", "--verify", "HEAD"]);
        Ok(ok(SHA))
    };
    for (event, payload, head) in [
        ("push", json!({"after":HEAD,"before":BASE}), SHA),
        ("push", json!({"after":SHA,"before":"origin/dev"}), SHA),
        ("workflow_dispatch", json!({}), HEAD),
        ("workflow_dispatch", json!({}), "head"),
        ("push", json!({"after":SHA,"before":"A".repeat(40)}), SHA),
        ("unknown", json!({}), SHA),
    ] {
        assert!(delta::scope(&mut git, event, &payload, head).is_err());
    }
    for (event, payload) in [
        ("workflow_dispatch", json!({})),
        ("push", json!({"after":SHA,"before":"0".repeat(40)})),
    ] {
        assert_eq!(
            delta::scope(&mut git, event, &payload, SHA).unwrap(),
            (None, vec![])
        );
    }
}

#[test]
fn ci_selection_covers_public_comparison_and_non_lean_paths() {
    for (path, expected) in [
        (RENAMED, "01100"),
        ("strict/OmegaInit/Prelude.lean", "01000"),
        ("tools/initport/src/main.rs", "11000"),
        ("tools/audit/src/policy.rs", "11000"),
        ("tools/audit/src/tests.rs", "00000"),
        ("tools/initport/src/tests.rs", "00000"),
        ("lake-manifest.json", "01100"),
        ("checks/mathlib/lakefile.toml", "11000"),
        ("checks/mathlib/lean-toolchain", "11000"),
        ("checks/mathlib/src/OmegaMathlib.lean", "01000"),
        (
            "checks/mathlib/src/OmegaMathlib/Data/Nat/Fib/Basic.lean",
            "01000",
        ),
        ("checks/mathlib/ProductCorrespondence.lean", "01000"),
        ("checks/mathlib/fixtures/defeq-sites/Check.lean", "11000"),
        ("checks/mathlib/lake-manifest.json", "11000"),
        ("tools/ci/src/cache.rs", "00010"),
        ("tools/ci/src/release.rs", "00010"),
        ("tools/ci/src/build.rs", "00111"),
        (".github/workflows/release.yml", "00110"),
        ("README.md", "00000"),
        ("checks/mathlib/README.md", "00000"),
        ("", "00000"),
        (".github/workflows/check.yml", "00111"),
        (".github/actions/compiler-tools/action.yml", "00011"),
        (".github/workflows/cache-release-publish.yml", "00011"),
        (".github/workflows/ci-compiler-release-writer.yml", "00011"),
        (".github/workflows/ci-lean-generation-compile.yml", "00011"),
        (".github/workflows/ci-lean-module-publication.yml", "00011"),
        (".github/workflows/ci-lean-module-verify.yml", "00011"),
        ("tools/ci/Cargo.lock", "00111"),
        ("tools/ci/src/delta.rs", "00010"),
        ("tools/ci/src/snapshot.rs", "00011"),
    ] {
        let mut git = |cmd: &mut Command, _: &[u8]| {
            assert_eq!(
                args(cmd),
                ["git", "ls-tree", BASE, "--", "tools/audit/src/main.rs"]
            );
            Ok(ok("present"))
        };
        let s = delta::select(&mut git, Some(BASE), path.as_bytes(), false).unwrap();
        assert_eq!(
            [s.full, s.lean, s.public, s.ci_tests, s.cache_check].map(u8::from),
            expected.bytes().map(|b| b - b'0').collect::<Vec<_>>()[..],
            "{path}"
        );
        assert_eq!(s.audit_tests, s.lean || path == "tools/audit/src/tests.rs");
        assert_eq!(
            s.initport_tests,
            s.lean || path == "tools/initport/src/tests.rs"
        );
    }
    for base in [None, Some(BASE)] {
        let s = delta::select(&mut |_, _| Ok(ok("")), base, b"", false).unwrap();
        assert!(s.full && s.lean && s.public && s.ci_tests);
    }
}

#[test]
fn package_version_changes_keep_the_public_check_and_scope_the_audit() {
    let tmp = tempfile::tempdir().unwrap();
    let event_file = tmp.path().join("event.json");
    let outputs = tmp.path().join("output");
    let changes = tmp.path().join("changes");
    let original = "name = \"omegamath\"\nversion = \"0.6.0\"\ndefaultTargets = [\"OmegaMath\"]\n";
    let version = original.replace("0.6.0", "0.7.0");
    let other_option = version.replace("OmegaMath", "OmegaInit");
    let escaped_version = version.replace("0.7.0", "\\x30.7.0");
    let invalid_version = version.replace("0.7.0", "0.7");
    let renamed = format!("lakefile.toml\0{RENAMED}");
    let version_and_guide = "lakefile.toml\0src/OmegaChecks/InitPort/README.md\0";
    let cases = [
        (
            "pull_request",
            "refs/pull/308/merge",
            &version,
            true,
            "lakefile.toml\0",
            "",
        ),
        (
            "pull_request",
            "refs/pull/308/merge",
            &version,
            true,
            renamed.as_str(),
            RENAMED,
        ),
        (
            "push",
            "refs/heads/feature/version",
            &version,
            true,
            "lakefile.toml\0",
            "",
        ),
        (
            "push",
            "refs/heads/dev",
            &version,
            true,
            "lakefile.toml\0",
            "",
        ),
        (
            "push",
            "refs/heads/dev",
            &version,
            true,
            version_and_guide,
            "",
        ),
        (
            "push",
            "refs/heads/dev",
            &version,
            true,
            renamed.as_str(),
            RENAMED,
        ),
        (
            "push",
            "refs/heads/main",
            &version,
            true,
            "lakefile.toml\0",
            "",
        ),
        (
            "push",
            "refs/tags/v0.7.0",
            &version,
            true,
            "lakefile.toml\0",
            "lakefile.toml\0",
        ),
        (
            "push",
            "refs/heads/main",
            &other_option,
            true,
            renamed.as_str(),
            renamed.as_str(),
        ),
        (
            "pull_request",
            "refs/pull/308/merge",
            &escaped_version,
            true,
            "lakefile.toml\0",
            "lakefile.toml\0",
        ),
        (
            "pull_request",
            "refs/pull/308/merge",
            &invalid_version,
            true,
            "lakefile.toml\0",
            "lakefile.toml\0",
        ),
        (
            "pull_request",
            "refs/pull/308/merge",
            &version,
            false,
            "lakefile.toml\0",
            "lakefile.toml\0",
        ),
    ];
    for (event, reference, new_config, regular, input_paths, expected) in cases {
        fs::write(
            &event_file,
            json!({"pull_request":{"head":{"sha":HEAD}},"before":BASE,"after":SHA,"ref":reference})
                .to_string(),
        )
        .unwrap();
        fs::write(&outputs, "").unwrap();
        let env = vars(&[
            ("GITHUB_EVENT_PATH", event_file.to_str().unwrap()),
            ("GITHUB_OUTPUT", outputs.to_str().unwrap()),
            ("GITHUB_SHA", SHA),
            ("GITHUB_EVENT_NAME", event),
        ]);
        let mut endpoint_reads = 0;
        let mut git = |cmd: &mut Command, _: &[u8]| {
            let call = args(cmd);
            let argv: Vec<_> = call.iter().map(String::as_str).collect();
            Ok(match argv.as_slice() {
                ["git", "rev-parse", "--verify", "HEAD"] => ok(SHA),
                ["git", "rev-list", "--parents", "-n", "1", SHA] => {
                    ok(format!("{SHA} {BASE} {HEAD}"))
                }
                ["git", "cat-file", "-e", _] => ok(""),
                [
                    "git",
                    "diff",
                    "--no-renames",
                    "--name-only",
                    "-z",
                    BASE,
                    SHA,
                    "--",
                ] => ok(input_paths),
                ["git", "ls-tree", BASE, "--", "tools/audit/src/main.rs"] => ok("present"),
                ["git", "ls-tree", "-z", rev, "--", "lakefile.toml"] => {
                    assert!(matches!(*rev, BASE | SHA));
                    endpoint_reads += 1;
                    let mode = if *rev == SHA && !regular {
                        "120000"
                    } else {
                        "100644"
                    };
                    ok(format!("{mode} blob {HEAD}\tlakefile.toml\0"))
                }
                ["git", "show", spec] => {
                    let (rev, path) = spec.split_once(':').unwrap();
                    assert_eq!(path, "lakefile.toml");
                    match rev {
                        BASE => ok(original),
                        SHA if regular => ok(new_config),
                        _ => panic!("unrecognized blob {spec}"),
                    }
                }
                _ => panic!("unexpected git call {argv:?}"),
            })
        };
        delta::write(&mut git, &env, &changes).unwrap();
        assert_eq!(
            fs::read(&changes).unwrap(),
            expected.as_bytes(),
            "{reference}"
        );
        let lean = !expected.is_empty();
        assert_eq!(
            fs::read_to_string(&outputs).unwrap(),
            format!("full=false\nlean={lean}\npublic=true\nci-tests=false\ncache-check=false\naudit-tests={lean}\ninitport-tests={lean}\n"),
        );
        assert_eq!(
            endpoint_reads,
            if reference.starts_with("refs/tags/") { 0 } else { 2 }
        );
    }
}

#[test]
fn library_scope_reuses_version_comparison_on_fixed_clean_endpoints() {
    for (changed, clean, new, expected) in [
        ("lakefile.toml\0", "", "0.7.0", "package-version-only"),
        ("lakefile.toml\0", " M lakefile.toml", "0.7.0", "library"),
        ("lakefile.toml\0", "", "0.6.0", "library"),
        ("lakefile.toml\0src/OmegaMath.lean\0", "", "0.7.0", "library"),
    ] {
        let mut git = |cmd: &mut Command, _: &[u8]| {
            let call = args(cmd);
            let argv: Vec<_> = call.iter().map(String::as_str).collect();
            Ok(match argv.as_slice() {
                ["git", "rev-parse", "--verify", "HEAD"] => ok(SHA),
                ["git", "status", "--porcelain=v1", "--untracked-files=normal"] => ok(clean),
                ["git", "diff", "--no-renames", "--name-only", "-z", BASE, SHA, "--"] => ok(changed),
                ["git", "ls-tree", "-z", rev, "--", "lakefile.toml"] if matches!(*rev, BASE | SHA) => {
                    ok(format!("100644 blob {HEAD}\tlakefile.toml\0"))
                }
                ["git", "show", spec] if *spec == format!("{BASE}:lakefile.toml") => {
                    ok("name = \"omegamath\"\nversion = \"0.6.0\"\n")
                }
                ["git", "show", spec] if *spec == format!("{SHA}:lakefile.toml") => {
                    ok(format!("name = \"omegamath\"\nversion = \"{new}\"\n"))
                }
                _ => panic!("unexpected git call {argv:?}"),
            })
        };
        assert_eq!(version_scope::library_scope(&mut git, BASE, SHA).unwrap(), expected);
    }
    assert_eq!(version_scope::library_scope(&mut |_, _| panic!(), "", SHA).unwrap(), "library");
    assert!(version_scope::library_scope(&mut |_, _| panic!(), "invalid", SHA).is_err());
}

#[test]
fn delta_and_workflow_scope_write_github_output() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().to_str().unwrap();
    let mut env = vars(&[
        ("GITHUB_EVENT_PATH", &format!("{path}/event")),
        ("GITHUB_OUTPUT", &format!("{path}/output")),
        ("GITHUB_SHA", SHA),
        ("GITHUB_EVENT_NAME", "workflow_dispatch"),
        ("RUNNER_TEMP", path),
        ("FULL", "true"),
        ("OMEGA_AUDIT", "audit"),
    ]);
    fs::write(&env["GITHUB_EVENT_PATH"], "{}").unwrap();
    dispatch(
        &mut |_, _| Ok(ok(SHA)),
        &env,
        &["delta", &format!("{path}/changes")],
    )
    .unwrap();
    workflow::scope(&mut |_, _| panic!(), &env).unwrap();
    assert_eq!(
        fs::read_to_string(&env["GITHUB_OUTPUT"]).unwrap(),
        "full=true\nlean=true\npublic=true\nci-tests=true\ncache-check=false\naudit-tests=true\ninitport-tests=true\nreport-file=.lake/build/omega-checks/official-axioms.json\nmode=full\nneeds-build=true\n"
    );
    env.insert("FULL".into(), "false".into());
    for (shared, library, targets, expected) in [
        (json!([]), json!([]), "", "mode=delta\n"),
        (json!([]), json!([]), "x", "mode=delta\nneeds-build=true\n"),
        (json!([]), json!(["OmegaMath"]), "x", "root-auditor=true\nmode=delta\nneeds-build=true\n"),
        (json!(["x"]), json!(["OmegaMath"]), "x", "mode=full\nneeds-build=true\n"),
    ] {
        fs::write(&env["GITHUB_OUTPUT"], "").unwrap();
        workflow::scope(
            &mut |cmd, _| {
                let a = args(cmd);
                assert_eq!(&a[..3], ["audit", "check", "--changed"]);
                fs::write(&a[5], json!({"shared":shared, "library":library}).to_string())?;
                fs::write(&a[7], targets)?;
                Ok(ok(""))
            },
            &env,
        )
        .unwrap();
        assert_eq!(fs::read_to_string(&env["GITHUB_OUTPUT"]).unwrap(), expected);
    }
}

#[test]
fn ordinary_delta_omits_only_initport_guides_from_the_audit_input() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let event = tmp.path().join("event.json");
    let outputs = tmp.path().join("output");
    let changes = tmp.path().join("changes");
    fs::write(
        &event,
        json!({"before": BASE, "after": SHA, "ref": "refs/heads/dev"}).to_string(),
    )?;
    let env = vars(&[
        ("GITHUB_EVENT_PATH", event.to_str().unwrap()),
        ("GITHUB_OUTPUT", outputs.to_str().unwrap()),
        ("GITHUB_SHA", SHA),
        ("GITHUB_EVENT_NAME", "push"),
    ]);
    let guides = concat!(
        "src/OmegaChecks/InitPort/README.md\0",
        "src/OmegaChecks/InitPort/README.zh-CN.md\0",
    );
    let shared_runtime = "src/OmegaChecks/InitPort/consumers/arrayset_consumer.c\0";
    let remaining_shared = format!(
        "strict/OmegaInit/Prelude.lean\0{shared_runtime}src/OmegaChecks/InitPort/README.md.c\0"
    );
    for (paths, expected, lean, public) in [
        (guides.to_owned(), "", false, false),
        (format!("{guides}{RENAMED}"), RENAMED, true, true),
        (
            format!("{guides}{remaining_shared}"),
            remaining_shared.as_str(),
            true,
            false,
        ),
    ] {
        fs::write(&outputs, "")?;
        delta::write(
            &mut |cmd, stdin| {
                assert!(stdin.is_empty());
                let argv = args(cmd);
                let argv: Vec<_> = argv.iter().map(String::as_str).collect();
                Ok(match argv.as_slice() {
                    ["git", "rev-parse", "--verify", "HEAD"] => ok(SHA),
                    ["git", "cat-file", "-e", rev] if *rev == format!("{BASE}^{{commit}}") => {
                        ok("")
                    }
                    ["git", "diff", "--no-renames", "--name-only", "-z", BASE, SHA, "--"] => {
                        ok(&paths)
                    }
                    ["git", "ls-tree", BASE, "--", "tools/audit/src/main.rs"] => ok("present"),
                    _ => panic!("unexpected Git call: {argv:?}"),
                })
            },
            &env,
            &changes,
        )?;
        assert_eq!(fs::read_to_string(&changes)?, expected);
        assert_eq!(
            fs::read_to_string(&outputs)?,
            format!("full=false\nlean={lean}\npublic={public}\nci-tests=false\ncache-check=false\naudit-tests={lean}\ninitport-tests={lean}\n"),
        );
    }
    Ok(())
}

#[test]
fn shared_compiler_reader_uses_the_affected_public_roots_and_checks_lake() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let tag = format!("lean-modules-{BASE}");
    let env = vars(&[
        ("PUBLISHER", "publisher"),
        ("RUNNER_TEMP", root.to_str().unwrap()),
        ("OMEGA_ROOT_RESTORE", "true"),
        ("OMEGA_ROOT_SCOPE", "delta"),
    ]);
    fs::write(
        root.join("omega-cache-targets"),
        "OmegaMath.A\nOmegaChecks.Audit\n",
    )?;
    let keys =
        json!({"roots":["OmegaInit", "OmegaMath.A"], "targets":{"OmegaInit":{},"OmegaMath.A":{}}});
    for (status, succeeds, count) in [(2, true, 2), (1, false, 2), (0, true, 4)] {
        let mut calls = 0;
        let result = workflow::restore_compiler(
            &mut |command, input| {
                assert!(input.is_empty());
                assert_eq!(command.get_current_dir(), Some(root));
                let a = args(command);
                if a[0] == "publisher" {
                    let envs = command
                        .get_envs()
                        .collect::<std::collections::BTreeMap<_, _>>();
                    assert_eq!(
                        envs[std::ffi::OsStr::new("ACTIONS_CACHE_MODE")],
                        Some(std::ffi::OsStr::new("read"))
                    );
                    assert_eq!(
                        envs[std::ffi::OsStr::new("STRATALINT_CACHE_WRITES")],
                        Some(std::ffi::OsStr::new("false"))
                    );
                    assert_eq!(
                        envs[std::ffi::OsStr::new("LEAN_MODULE_ACTIONS_CACHE")],
                        Some(std::ffi::OsStr::new("1"))
                    );
                }
                calls += 1;
                match a.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
                    ["publisher", "compiler-source-keys"] => Ok(ok(keys.to_string())),
                    ["publisher", "read-published-index", "compiler"] => Ok(Output {
                        status: ExitStatus::from_raw(status << 8),
                        ..ok(json!({"version":tag}).to_string())
                    }),
                    ["publisher", "restore-published-compiler", version, targets] => {
                        assert_eq!(*version, tag);
                        assert_eq!(fs::read_to_string(targets)?, "OmegaMath.A\n");
                        Ok(ok(json!({"version":tag,"restored":["OmegaMath.A"],"seeded":[],"conflicts":[]}).to_string()))
                    }
                    [
                        "lake",
                        "--no-cache",
                        "--no-build",
                        "build",
                        "+OmegaMath.A:olean",
                    ] => Ok(ok("")),
                    _ => panic!("unexpected command: {a:?}"),
                }
            },
            &env,
            root,
        );
        assert_eq!(result.is_ok(), succeeds);
        assert_eq!(calls, count);
    }
    Ok(())
}

#[test]
fn selected_file_build_reads_the_release_without_actions_or_credentials() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let tag = format!("lean-modules-{BASE}");
    let env = vars(&[
        ("PUBLISHER", "publisher"),
        ("RUNNER_TEMP", root.to_str().unwrap()),
        ("OMEGA_ROOT_RESTORE", "true"),
        ("OMEGA_ROOT_SCOPE", "full"),
        ("OMEGA_COMPILER_RELEASE_ONLY", "true"),
    ]);
    let keys = json!({"roots":["OmegaInit.Prelude"], "targets":{"OmegaInit.Prelude":{}}});
    for (index_status, restore_status, version_ok, succeeds, count) in [
        (1 << 8, 0, true, true, 2),
        (15, 0, true, false, 2),
        (2 << 8, 0, true, true, 2),
        (0, 2 << 8, true, true, 3),
        (0, 15, true, false, 3),
        (0, 0, false, false, 3),
        (0, 0, true, true, 4),
    ] {
        let mut calls = 0;
        let result = workflow::restore_compiler(
            &mut |command, input| {
                assert!(input.is_empty());
                assert_eq!(command.get_current_dir(), Some(root));
                calls += 1;
                if command.get_program() == "publisher" {
                    let vars: BTreeMap<_, _> = command.get_envs().collect();
                    assert_eq!(vars[std::ffi::OsStr::new("ACTIONS_CACHE_MODE")], Some("none".as_ref()));
                    assert_eq!(vars[std::ffi::OsStr::new("LEAN_MODULE_ACTIONS_CACHE")], Some("0".as_ref()));
                    assert_eq!(vars[std::ffi::OsStr::new("STRATALINT_CACHE_WRITES")], Some("false".as_ref()));
                    assert_eq!(vars[std::ffi::OsStr::new("GH_TOKEN")], None);
                    assert_eq!(vars[std::ffi::OsStr::new("GITHUB_TOKEN")], None);
                }
                match args(command).iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
                    ["publisher", "compiler-source-keys"] => Ok(ok(keys.to_string())),
                    ["publisher", "read-published-index", "compiler"] => Ok(Output {
                        status: ExitStatus::from_raw(index_status),
                        ..ok(json!({"version":tag}).to_string())
                    }),
                    ["publisher", "restore-published-compiler", version, targets] => {
                        assert_eq!(*version, tag);
                        assert_eq!(fs::read_to_string(targets)?, "OmegaInit.Prelude\n");
                        let reported = if version_ok { &tag } else { HEAD };
                        Ok(Output {
                            status: ExitStatus::from_raw(restore_status),
                            ..ok(json!({"version":reported,"restored":["OmegaInit.Prelude"],"seeded":[],"conflicts":[]}).to_string())
                        })
                    }
                    ["lake", "--no-cache", "--no-build", "build", "+OmegaInit.Prelude:olean"] => Ok(ok("")),
                    other => panic!("unexpected command: {other:?}"),
                }
            },
            &env,
            root,
        );
        assert_eq!(result.is_ok(), succeeds);
        assert_eq!(calls, count);
    }
    Ok(())
}

#[test]
fn files_preparation_installs_the_fixed_reader_without_mutating_the_job_cache() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let state = root.join(".chrono-harness/state");
    fs::create_dir_all(&state)?;
    let mut command_count = 0;
    let mut scratch = None;
    workflow::restore_files_compiler(
        &mut |cmd, stdin| {
            assert!(stdin.is_empty());
            command_count += 1;
            let a = args(cmd);
            match a.as_slice() {
                [cmd_name, install, crate_name, git, repository, rev, commit, locked, bin, reader, install_root, path]
                    if cmd_name == "cargo" =>
                {
                    assert_eq!(install, "install");
                    assert_eq!(crate_name, "trureturing-compiler-cache");
                    assert_eq!(git, "--git");
                    assert_eq!(repository, "https://github.com/the-omega-institute/lean-build-cache.git");
                    assert_eq!((rev.as_str(), commit.as_str()), ("--rev", BASE));
                    assert_eq!((locked.as_str(), bin.as_str()), ("--locked", "--bin"));
                    assert_eq!(reader, "trureturing-compiler-publication");
                    assert_eq!(install_root, "--root");
                    let path = Path::new(path);
                    assert_eq!(path.parent(), Some(state.as_path()));
                    let vars: BTreeMap<_, _> = cmd.get_envs().collect();
                    assert_eq!(vars[std::ffi::OsStr::new("CARGO_HOME")], Some(path.join("cargo").as_os_str()));
                    assert_eq!(vars[std::ffi::OsStr::new("LEAN_CACHE_REPOSITORY")], Some(REPO.as_ref()));
                    assert_eq!(vars[std::ffi::OsStr::new("LEAN_CACHE_BRANCH")], Some("dev".as_ref()));
                    scratch = Some(path.to_owned());
                    Ok(ok(""))
                }
                [_, keys] if keys == "compiler-source-keys" => {
                    assert_eq!(cmd.get_program(), scratch.as_ref().unwrap().join("bin/trureturing-compiler-publication"));
                    Ok(ok(r#"{"roots":["OmegaInit.Prelude"],"targets":{"OmegaInit.Prelude":{}}}"#))
                }
                [_, command, kind] if command == "read-published-index" && kind == "compiler" => {
                    Ok(Output {status: ExitStatus::from_raw(2 << 8), ..ok("")})
                }
                other => panic!("unexpected command: {other:?}"),
            }
        },
        root,
        BASE,
    )?;
    assert_eq!(command_count, 3);
    assert!(!scratch.unwrap().exists());
    assert!(!root.join(".lake/build").exists());
    let reject = &mut |_: &mut Command, _: &[u8]| panic!("invalid pin ran a command");
    assert!(workflow::restore_files_compiler(reject, root, "main").is_err());
    for (status, can_build) in [(1 << 8, true), (15, false)] {
        let mut calls = 0;
        let outcome = workflow::restore_files_compiler(&mut |cmd, _| {
            calls += 1;
            assert_eq!(cmd.get_program(), "cargo");
            Ok(Output {
                status: ExitStatus::from_raw(status),
                stderr: b"original source install diagnostic\n".to_vec(),
                ..ok("")
            })
        }, root, BASE);
        assert_eq!(outcome.is_ok(), can_build);
        assert_eq!(calls, 1);
        assert!(!root.join(".lake/build").exists());
    }
    Ok(())
}

#[cfg(test)]
fn release_env(stable: bool) -> Env {
    let mut env = vars(&[
        ("RELEASE_TAG", RC),
        ("SOURCE_SHA", SHA),
        ("CI_RUN", "45"),
        ("CI_ATTEMPT", "2"),
        ("GITHUB_REF", "refs/heads/dev"),
        ("GITHUB_SHA", SHA),
        ("GITHUB_REPOSITORY", REPO),
    ]);
    if stable {
        env.extend(vars(&[
            ("RELEASE_TAG", "v0.2.1"),
            ("CANDIDATE_TAG", RC),
            ("GITHUB_REF", "refs/heads/main"),
        ]));
    }
    env
}

#[cfg(test)]
fn git(a: &[String], head: &str) -> Output {
    match a[1].as_str() {
        "rev-parse" => ok(head),
        "fetch" => {
            assert_eq!(a, ["git", "fetch", "--no-tags", "--depth=1", "origin", SHA]);
            ok("")
        }
        "show" if a[2] == format!("{SHA}:lakefile.toml") => ok("version = \"0.2.1\""),
        "show" if a[2] == format!("{SHA}:lean-toolchain") => ok("leanprover/lean4:v4.35.0"),
        _ => panic!("{a:?}"),
    }
}

#[test]
fn admission_requires_the_exact_completed_full_job() {
    for event in ["push", "workflow_dispatch", "pull_request"] {
        for change in [
            "valid",
            "test build",
            "stable",
            "wrong SHA",
            "wrong repository",
            "fork",
            "other job",
            "PR job",
            "wrong attempt",
            "skipped",
            "duplicate job",
            "duplicate step",
            "missing cache",
            "skipped cache",
            "duplicate cache",
            "wrong branch",
            "affected check",
            "affected artifact",
            "failed run",
        ] {
            let stable = change == "stable";
            let mut env = release_env(stable);
            if change == "test build" {
                env.insert("RELEASE_TAG".into(), "v0.2.1-test.1".into());
            }
            if !stable {
                env.insert("GITHUB_SHA".into(), HEAD.into());
            }
            let temp = tempfile::tempdir().unwrap();
            let output = temp.path().join("output");
            env.insert("GITHUB_OUTPUT".into(), output.display().to_string());
            let artifact = format!("omega-ci-build-2-{}", "c".repeat(64));
            let mut run = json!({"id":45,"run_attempt":2,"path":".github/workflows/check.yml","head_branch":"dev","head_sha":SHA,"status":"completed","conclusion":"success","event":event,"repository":{"full_name":REPO},"head_repository":{"full_name":REPO}});
            let step =
                json!({"name":"Run full Omega check","status":"completed","conclusion":"success"});
            let cache = json!({"name":"Stage Omega CI build for release","status":"completed","conclusion":"success"});
            let mut job = json!({"name":format!("Omega check ({event})"),"run_id":45,"run_attempt":2,"head_sha":SHA,"status":"completed","conclusion":"success","steps":[step,cache]});
            match change {
                "wrong SHA" => run["head_sha"] = json!(HEAD),
                "wrong repository" => run["repository"]["full_name"] = json!("another/repo"),
                "fork" => run["head_repository"]["full_name"] = json!("another/fork"),
                "wrong branch" => run["head_branch"] = json!("feature"),
                "other job" => job["head_sha"] = json!(HEAD),
                "PR job" => job["name"] = json!("check"),
                "wrong attempt" => job["run_attempt"] = json!(3),
                "skipped" => job["steps"][0]["conclusion"] = json!("skipped"),
                "duplicate step" => job["steps"] = json!([step, step, cache]),
                "missing cache" => job["steps"] = json!([step]),
                "skipped cache" => job["steps"][1]["conclusion"] = json!("skipped"),
                "duplicate cache" => job["steps"] = json!([step, cache, cache]),
                "affected check" => {
                    for (i, name) in release::AFFECTED.steps.into_iter().enumerate() {
                        job["steps"][i]["name"] = json!(name);
                    }
                }
                "failed run" => run["conclusion"] = json!("failure"),
                _ => (),
            }
            let jobs = if change == "duplicate job" {
                json!([job, job])
            } else {
                json!([job])
            };
            let mut fetched = false;
            let result = release::gate(
                &mut |cmd, stdin| {
                    assert!(stdin.is_empty());
                    let a = args(cmd);
                    if a[0] == "git" {
                        fetched |= a[1] == "fetch";
                        return Ok(git(&a, &env["GITHUB_SHA"]));
                    }
                    let path = format!("repos/{REPO}/actions/runs/45/attempts/2");
                    if a[2] == path {
                        return Ok(ok(run.to_string()));
                    }
                    if a[2] == format!("repos/{REPO}/actions/runs/45/artifacts?per_page=100") {
                        let name = match change {
                            "valid" | "test build" => artifact.clone(),
                            "affected artifact" => artifact.replace("-build-", "-affected-"),
                            _ => panic!("{change}"),
                        };
                        assert_eq!(&a[3..], ["--paginate", "--slurp"]);
                        return Ok(ok(
                            json!([{"artifacts":[{"name":name,"expired":false}]}]).to_string(),
                        ));
                    }
                    assert_eq!(
                        a,
                        [
                            "gh",
                            "api",
                            &format!("{path}/jobs?per_page=100"),
                            "--paginate",
                            "--slurp"
                        ]
                    );
                    Ok(ok(json!([{"jobs":jobs}]).to_string()))
                },
                &env,
            );
            assert_eq!(fetched, !stable);
            if result.is_ok() && !stable {
                assert_eq!(
                    fs::read_to_string(&output).unwrap(),
                    format!("cache={artifact}\n")
                );
            } else {
                assert!(!output.exists());
            }
            assert_eq!(
                result.is_ok(),
                event != "pull_request" && (matches!(change, "valid" | "test build") || stable),
                "{event} {change} {result:?}"
            );
        }
    }
}

#[test]
fn ci_artifact_selects_one_live_digest_from_the_requested_attempt() {
    let valid = format!("omega-ci-build-2-{}", "a".repeat(64));
    let other = format!("omega-ci-build-20-{}", "b".repeat(64));
    let row = json!({"name":valid,"expired":false});
    for (matches, expected) in [
        (json!([row]), true),
        (json!([]), false),
        (json!([row, row]), false),
        (json!([{"name":valid,"expired":true}]), false),
        (
            json!([{"name":"omega-ci-build-2-bad","expired":false}]),
            false,
        ),
        // A build of an affected check cannot supply a release.
        (
            json!([{"name":format!("omega-ci-affected-2-{}", "a".repeat(64)),"expired":false}]),
            false,
        ),
    ] {
        let pages = json!([{"artifacts":[{"name":other,"expired":false}]},{"artifacts":matches}]);
        let result = release::cache_artifact(
            &mut |cmd, stdin| {
                assert!(stdin.is_empty());
                assert_eq!(
                    args(cmd),
                    [
                        "gh",
                        "api",
                        &format!("repos/{REPO}/actions/runs/45/artifacts?per_page=100"),
                        "--paginate",
                        "--slurp"
                    ]
                );
                Ok(ok(pages.to_string()))
            },
            45,
            2,
            &[&release::FULL],
        );
        let name = result.ok().map(|(_, name)| name);
        assert_eq!(name.as_ref(), expected.then_some(&valid));
    }
}

#[test]
fn bad_dispatch_identity_fails_before_network() {
    for (stable, key, value) in [
        (true, "GITHUB_SHA", HEAD),
        (true, "RELEASE_TAG", "v0.2.2"),
        (true, "GITHUB_REF", "refs/heads/dev"),
        (true, "GITHUB_REF", "refs/tags/v0.2.1-rc.1"),
        (true, "CANDIDATE_TAG", "v0.2.1-test.1"),
        (false, "GITHUB_REF", "refs/heads/main"),
        (false, "GITHUB_REF", "refs/tags/v0.2.1-rc.1"),
        (false, "RELEASE_TAG", "v0.2.1-test.0"),
        (false, "RELEASE_TAG", "v0.2.1-test.01"),
        (false, "RELEASE_TAG", "v0.2.1"),
        (false, "RELEASE_TAG", "v0.2.1-rc.0"),
        (false, "CI_ATTEMPT", "0"),
        (false, "SOURCE_SHA", "short"),
        (false, "GITHUB_REPOSITORY", "other/fork"),
    ] {
        let mut env = release_env(stable);
        env.insert(key.into(), value.into());
        assert!(
            release::gate(
                &mut |cmd, _| {
                    let a = args(cmd);
                    assert_eq!(a[0], "git");
                    assert_ne!(a[1], "fetch");
                    Ok(git(&a, &env["GITHUB_SHA"]))
                },
                &env
            )
            .is_err()
        );
    }
}

#[cfg(test)]
fn release_refs(tag: &str) -> Value {
    json!([{"ref":format!("refs/tags/{tag}"),"object":{"type":"tag","sha":BASE}}])
}

#[cfg(test)]
fn remote_release(dir: &Path, tag: &str, draft: bool) -> Value {
    let files = [ARCHIVE, MANIFEST, snapshot::ARCHIVE].map(|name| {
        let data = fs::read(dir.join(name)).unwrap();
        json!({"name":name,"digest":format!("sha256:{:x}",Sha256::digest(&data))})
    });
    json!({"tag_name":tag,"target_commitish":SHA,"prerelease":tag==RC,"draft":draft,"id":17,"html_url":"example","assets":files})
}

#[test]
fn complete_draft_retry_and_immutable_promotion() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("rc");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join(ARCHIVE), b"linux archive").unwrap();
    let cache = dir.join(snapshot::ARCHIVE);
    snapshot::fixture(&cache, SHA, 45, 2, &"d".repeat(64)).unwrap();
    let digest = format!("{:x}", Sha256::digest(fs::read(&cache).unwrap()));
    for scenario in [
        "new",
        "resume",
        "changed draft",
        "published",
        "stable",
        "corrupt",
        "corrupt cache",
        "missing cache",
        "wrong attempt",
    ] {
        let stable = matches!(
            scenario,
            "stable" | "corrupt" | "corrupt cache" | "missing cache" | "wrong attempt"
        );
        let mut env = release_env(stable);
        if !stable {
            env.insert("CI_ARTIFACT".into(), format!("omega-ci-build-2-{digest}"));
        }
        if scenario == "wrong attempt" {
            env.insert("CI_ATTEMPT".into(), "3".into());
        }
        let target = if stable {
            tmp.path().join(scenario)
        } else {
            dir.clone()
        };
        let tag = &env["RELEASE_TAG"];
        let (mut uploaded, mut patched) = (false, false);
        let result = release::publish(
            &mut |cmd, input| {
                assert!(input.is_empty());
                let a = args(cmd);
                if a[0] == "git" {
                    return Ok(git(&a, SHA));
                }
                if a[1] == "release" {
                    if a[2] == "download" {
                        assert_eq!(
                            a,
                            [
                                "gh",
                                "release",
                                "download",
                                RC,
                                "--repo",
                                REPO,
                                "--dir",
                                target.to_str().unwrap()
                            ]
                        );
                        assert_ne!(scenario, "missing cache");
                        for name in [ARCHIVE, MANIFEST, snapshot::ARCHIVE] {
                            fs::copy(dir.join(name), target.join(name))?;
                        }
                        if scenario == "corrupt" {
                            fs::write(target.join(ARCHIVE), "bad bytes")?;
                        }
                    } else {
                        assert_eq!(a[2], "upload");
                        assert_eq!(&a[3], tag);
                        assert_eq!(a.len(), if scenario == "resume" { 7 } else { 9 });
                        assert!(
                            a[6..].contains(&target.join(snapshot::ARCHIVE).display().to_string())
                        );
                        uploaded = true;
                    }
                    return Ok(ok(""));
                }
                let path = a[2].strip_prefix(&format!("repos/{REPO}/")).unwrap();
                let answer = match path {
                    p if p.starts_with("git/matching-refs/tags/") => {
                        let name = p.trim_start_matches("git/matching-refs/tags/");
                        if name != tag || patched || scenario == "published" {
                            release_refs(name)
                        } else {
                            json!([])
                        }
                    }
                    p if p == format!("git/tags/{BASE}") => {
                        json!({"object":{"type":"commit","sha":SHA}})
                    }
                    p if p == format!("releases/tags/{RC}") => {
                        let mut r = remote_release(&dir, RC, false);
                        if scenario == "missing cache" {
                            r["assets"].as_array_mut().unwrap().pop();
                        } else if scenario == "corrupt cache" {
                            r["assets"][2]["digest"] = json!(format!("sha256:{}", "0".repeat(64)));
                        }
                        r
                    }
                    "releases?per_page=100" => {
                        assert_eq!(&a[3..], ["--paginate", "--slurp"]);
                        if scenario == "published" {
                            json!([[remote_release(&target, tag, false)]])
                        } else if scenario == "resume" {
                            let mut r = remote_release(&target, tag, true);
                            r["assets"].as_array_mut().unwrap().pop();
                            json!([[r]])
                        } else {
                            json!([[]])
                        }
                    }
                    "releases" => {
                        assert_eq!(&a[3..5], ["--method", "POST"]);
                        let mut r = remote_release(&target, tag, true);
                        r["assets"] = json!([]);
                        r
                    }
                    "releases/17" if a.len() > 3 => {
                        assert_eq!(&a[3..], ["--method", "PATCH", "-F", "draft=false"]);
                        assert!(uploaded);
                        patched = true;
                        json!({})
                    }
                    "releases/17" => {
                        let mut r = remote_release(&target, tag, !patched);
                        if scenario == "changed draft" {
                            r["assets"][2]["digest"] = json!("different");
                        }
                        r
                    }
                    _ => panic!("{a:?}"),
                };
                Ok(ok(answer.to_string()))
            },
            &env,
            &target,
        );
        assert_eq!(
            result.is_ok(),
            matches!(scenario, "new" | "resume" | "published" | "stable"),
            "{scenario} {result:?}"
        );
        assert_eq!(patched, matches!(scenario, "new" | "resume" | "stable"));
        if scenario == "new" {
            let manifest: Value =
                serde_json::from_slice(&fs::read(dir.join(MANIFEST)).unwrap()).unwrap();
            assert_eq!(manifest["ci_cache_key"], "d".repeat(64));
            assert_eq!(
                manifest["assets"][snapshot::ARCHIVE],
                format!("sha256:{digest}")
            );
            assert_eq!(
                manifest["assets"][ARCHIVE],
                format!("sha256:{:x}", Sha256::digest(b"linux archive"))
            );
        } else if scenario == "stable" {
            for name in [ARCHIVE, MANIFEST, snapshot::ARCHIVE] {
                assert_eq!(
                    fs::read(target.join(name)).unwrap(),
                    fs::read(dir.join(name)).unwrap()
                );
            }
        }
    }
}

#[test]
fn release_requires_a_separate_ci_cache_and_no_extra_archives() {
    for defect in ["missing Lake", "missing cache", "extra archive"] {
        let tmp = tempfile::tempdir().unwrap();
        let mut env = release_env(false);
        if defect != "missing Lake" {
            fs::write(tmp.path().join(ARCHIVE), "archive").unwrap();
        }
        if defect != "missing cache" {
            let cache = tmp.path().join(snapshot::ARCHIVE);
            snapshot::fixture(&cache, SHA, 45, 2, &"d".repeat(64)).unwrap();
            let hash = Sha256::digest(fs::read(cache).unwrap());
            env.insert("CI_ARTIFACT".into(), format!("omega-ci-build-2-{hash:x}"));
        }
        if defect == "extra archive" {
            fs::write(tmp.path().join("macos.tar.gz"), "archive").unwrap();
        }
        assert!(
            release::publish(
                &mut |cmd, _| {
                    let a = args(cmd);
                    if a[0] == "git" {
                        Ok(git(&a, SHA))
                    } else {
                        assert!(a[2].contains("matching-refs"));
                        Ok(ok("[]"))
                    }
                },
                &env,
                tmp.path()
            )
            .is_err()
        );
    }
}

#[test]
fn rc_rejects_a_cache_from_a_different_source_run_attempt_or_digest_before_staging() {
    for (source, run, attempt, tamper) in [
        (HEAD, 45, 2, false),
        (SHA, 46, 2, false),
        (SHA, 45, 1, false),
        (SHA, 45, 2, true),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        fs::write(tmp.path().join(ARCHIVE), b"arm").unwrap();
        let file = tmp.path().join(snapshot::ARCHIVE);
        snapshot::fixture(&file, source, run, attempt, &"d".repeat(64)).unwrap();
        let digest = if tamper {
            "0".repeat(64)
        } else {
            format!("{:x}", Sha256::digest(fs::read(file).unwrap()))
        };
        let mut env = release_env(false);
        env.insert("CI_ARTIFACT".into(), format!("omega-ci-build-2-{digest}"));
        let result = release::publish(
            &mut |cmd, _| {
                let a = args(cmd);
                if a[0] == "git" {
                    return Ok(git(&a, SHA));
                }
                assert!(a[2].contains("matching-refs"));
                Ok(ok("[]"))
            },
            &env,
            tmp.path(),
        );
        assert!(result.is_err(), "{source} {run} {attempt} {tamper}");
        assert!(!tmp.path().join(MANIFEST).exists());
    }
}

#[cfg(test)]
fn archive(producer: &Value, rows: &[(&str, &[u8])]) -> Vec<u8> {
    let mut zip = zip::ZipWriter::new(Cursor::new(vec![]));
    let options = zip::write::SimpleFileOptions::default()
        .compression_method(zip::CompressionMethod::Deflated);
    zip.start_file("producer.json", options).unwrap();
    zip.write_all(&serde_json::to_vec(producer).unwrap())
        .unwrap();
    for (name, data) in rows {
        if *data == b"symlink" {
            zip.add_symlink(*name, "producer.json", options).unwrap();
        } else {
            zip.start_file(*name, options).unwrap();
            zip.write_all(data).unwrap();
        }
    }
    zip.finish().unwrap().into_inner()
}
#[cfg(test)]
fn key(digit: usize) -> String {
    format!("{digit:064x}.json")
}

#[test]
fn zip_rejects_traversal_symlinks_empty_records_and_capacity_overruns() {
    let producer = json!({"run_id":45});
    for bad in ["../x", "/tmp/x", "subdir/", "bad.json", ""] {
        let raw = archive(&producer, &[(&key(1), b"first"), (bad, b"bad")]);
        assert!(cache::unpack(&raw, &producer, 100, 3).is_err());
    }
    for data in [b"symlink".as_slice(), b""] {
        let raw = archive(&producer, &[(&key(1), data)]);
        assert!(cache::unpack(&raw, &producer, 100, 3).is_err());
    }
    let raw = archive(&producer, &[(&key(1), b"ok")]);
    assert!(cache::unpack(&raw, &producer, 1, 1).is_err());
    assert!(cache::unpack(&raw, &producer, 2, 0).is_err());
    assert!(cache::unpack(&raw, &json!({}), 2, 1).is_err());
    assert_eq!(
        cache::unpack(&raw, &producer, 2, 1).unwrap()[&key(1)],
        b"ok"
    );
    assert!(capacity_boundaries());
    // Replace both appearances in a second filename to create duplicate headers.
    let mut dup = archive(&producer, &[(&key(1), b"ok"), (&key(2), b"bad")]);
    let k = key(2);
    while let Some(pos) = dup.windows(k.len()).position(|s| s == k.as_bytes()) {
        dup[pos..pos + k.len()].copy_from_slice(key(1).as_bytes());
    }
    assert!(cache::unpack(&dup, &producer, 100, 3).is_err());
}

#[cfg(test)]
fn cache_env(tmp: &Path) -> Env {
    vars(&[
        ("OMEGA_AUDIT_CACHE", tmp.to_str().unwrap()),
        ("GITHUB_API_URL", "https://api.github.com"),
        ("GITHUB_REPOSITORY", REPO),
        ("GITHUB_REPOSITORY_ID", "42"),
        ("GH_TOKEN", "test-credential"),
        ("GITHUB_REF_NAME", "dev"),
        ("GITHUB_EVENT_NAME", "push"),
        ("GITHUB_REF_PROTECTED", "true"),
        ("GITHUB_REF_TYPE", "branch"),
        ("GITHUB_RUN_ID", "1"),
        ("GITHUB_RUN_ATTEMPT", "2"),
        ("GITHUB_SHA", SHA),
        ("GITHUB_OUTPUT", tmp.join("output").to_str().unwrap()),
    ])
}

#[test]
fn a_current_root_planner_skips_the_protected_download() -> Result<()> {
    let root = tempfile::tempdir()?;
    let env = vars(&[
        ("OMEGA_ROOT_NATIVE_PROFILE", "planner"),
        ("GITHUB_OUTPUT", root.path().join("output").to_str().unwrap()),
    ]);
    let binaries = root.path().join(".lake/build/bin");
    fs::create_dir_all(&binaries)?;
    fs::write(binaries.join("omegaBackendPlan"), b"from earlier build")?;
    for (current, expected) in [(true, true), (false, false)] {
        let mut calls = 0;
        let result = cache::restore_native(
            &mut |command, input| {
                assert!(input.is_empty());
                assert_eq!(command.get_current_dir(), Some(root.path()));
                assert_eq!(args(command), ["lake", "--no-cache", "--no-build", "build", "omegaBackendPlan:exe"]);
                calls += 1;
                Ok(if current { ok("") } else { failure() })
            },
            &env,
            root.path(),
        );
        assert_eq!(result.is_ok(), expected);
        assert_eq!(calls, 1);
    }
    assert_eq!(fs::read_to_string(root.path().join("output"))?, "hit=true\n");
    Ok(())
}

#[test]
fn native_cache_uses_exact_protected_facet_and_only_adopts_verified_replay() {
    let tool = "/pinned/trureturing-compiler-publication";
    let module = "OmegaChecks.Audit";
    let producer = json!({"repository_id":42,"branch":"dev","run_id":1,"attempt":2,"sha":format!("{:040x}", 1)});
    let receipt = json!({"request":{"files":["artifact-facets.json","outputs.jsonl"]}});
    for (change, replay, expected) in [
        ("", true, true),
        ("", false, false),
        ("PR", true, false),
        ("bad digest", true, false),
        ("stale", true, false),
        ("extra", true, false),
        ("wrong platform", true, false),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"];
        for file in files {
            fs::write(root.join(file), file).unwrap();
        }
        let module_key = "4".repeat(64);
        let graph = json!({"targets":{module:{"key":module_key}}});
        let key = format!("{:x}", Sha256::digest(serde_json::to_vec(&json!({
            "facet":"omegaAudit:exe", "module":module_key,
            "descriptors":files.map(|file| format!("{:x}", Sha256::digest(file))),
            "platform":["Linux", "X64", "ubuntu24", "20261231.1"],
        })).unwrap()));
        let name = format!("omega-root-auditor-v1-{key}");
        let mut service = Service::default();
        let mut rows = vec![("receipt.json", b"" as &[u8]), ("payload.tar.gz", b"payload")];
        let receipt_bytes = serde_json::to_vec(&receipt).unwrap();
        rows[0].1 = &receipt_bytes;
        if change == "extra" {
            rows.push(("../extra", b"x"));
        }
        service.batch("dev", &rows, change);
        service.artifacts[0]["name"] = json!(name);
        let jobs = &mut service.replies.get_mut("actions/runs/1/attempts/2/jobs?per_page=100").unwrap();
        let mut job: Value = serde_json::from_slice(jobs).unwrap();
        job["jobs"][0]["steps"][0]["name"] = json!("Upload the Omega root auditor cache");
        **jobs = serde_json::to_vec(&job).unwrap();
        let mut env = cache_env(root);
        env.extend(vars(&[
            ("OMEGA_NATIVE_PUBLISHER", tool), ("RUNNER_OS", "Linux"), ("RUNNER_ARCH", "X64"),
            ("OMEGA_ROOT_NATIVE_PROFILE", "auditor"),
            ("ImageOS", "ubuntu24"),
            ("ImageVersion", if change == "wrong platform" { "20261231.2" } else { "20261231.1" }),
            ("RUNNER_TEMP", root.to_str().unwrap()),
            ("GITHUB_ENV", root.join("environment").to_str().unwrap()),
        ]));
        let (mut downloads, mut checked_bundle) = (0, 0);
        cache::restore_native(
            &mut |cmd, stdin| {
                let a = args(cmd);
                match a[0].as_str() {
                    "curl" => {
                        assert_eq!(stdin, b"Authorization: Bearer test-credential\n");
                        let path = a.last().unwrap().strip_prefix(&format!("https://api.github.com/repos/{REPO}/")).unwrap();
                        if path.starts_with("actions/artifacts?name=") {
                            return Ok(ok(json!({"artifacts":service.artifacts}).to_string()));
                        }
                        downloads += usize::from(path.ends_with("/zip"));
                        Ok(service.replies.get(path).map_or_else(failure, ok))
                    }
                    program if program == tool && a[1] == "compiler-source-keys" => {
                        assert_eq!(a[2], module);
                        Ok(ok(graph.to_string()))
                    }
                    "cp" => {
                        assert_eq!(&a[1..6], ["-R", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "src"]);
                        Ok(ok(""))
                    }
                    program if program == tool && a[1] == "restore-generated-product" => {
                        checked_bundle += 1;
                        assert_eq!(a[4], format!("{:x}", Sha256::digest(&receipt_bytes)));
                        assert_eq!(serde_json::from_slice::<Value>(&fs::read(&a[2])?)?,
                                   json!({"source":producer["sha"],"input_sha256":key,"files":receipt["request"]["files"]}));
                        assert_eq!(fs::read(Path::new(&a[3]).join("payload.tar.gz"))?, b"payload");
                        assert_eq!(a[6], "--");
                        assert_eq!(&a[8..11], ["accept-native", "auditor", tool]);
                        Ok(if replay { ok("") } else { failure() })
                    }
                    _ => panic!("unexpected native cache subprocess {a:?}"),
                }
            },
            &env,
            root,
        ).unwrap();
        assert_eq!(root.join("environment").exists(), expected, "{change} {replay}");
        if expected {
            let environment = fs::read_to_string(root.join("environment")).unwrap();
            let cache = environment.strip_prefix("OMEGA_ROOT_AUDITOR_CACHE=").unwrap();
            assert!(Path::new(cache.trim_end()).starts_with(root));
        }
        assert_eq!(root.join("output").exists(), expected, "{change} {replay}");
        assert_eq!(checked_bundle, usize::from(change.is_empty()), "{change}");
        assert_eq!(downloads, usize::from(!matches!(change,"PR"|"wrong platform")), "{change}");
    }
}

#[cfg(test)]
const ROOT_CONFIG: &str = "name = \"omegamath\"\nversion = \"0.8.0\"\n\
    [leanOptions]\nmaxSynthPendingDepth = 3\n\
    [[lean_lib]]\nname = \"OmegaMath\"\nversion = \"1\"\n";
#[cfg(test)]
const NEW_VERSION: (&str, &str) = ("0.8.0", "0.9.0");
#[cfg(test)]
const NEW_SETTINGS: [(&str, &str); 3] = [
    ("Depth = 3", "Depth = 4"),
    ("\"OmegaMath\"", "\"OmegaInit\""),
    ("version = \"1\"", "version = \"2\""),
];

#[test]
fn a_new_package_version_asks_for_the_same_native_product() -> Result<()> {
    let tool = "/pinned/trureturing-compiler-publication";
    let module = "OmegaChecks.Audit";
    let name = |config: &str| -> Result<String> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::write(root.join("lakefile.toml"), config)?;
        for file in ["lake-manifest.json", "lean-toolchain"] {
            fs::write(root.join(file), file)?;
        }
        let mut env = cache_env(root);
        env.extend(vars(&[
            ("OMEGA_NATIVE_PUBLISHER", tool), ("RUNNER_OS", "Linux"), ("RUNNER_ARCH", "X64"),
            ("OMEGA_ROOT_NATIVE_PROFILE", "auditor"),
            ("ImageOS", "ubuntu24"), ("ImageVersion", "20261231.1"),
            ("RUNNER_TEMP", root.to_str().unwrap()),
            ("GITHUB_ENV", root.join("environment").to_str().unwrap()),
        ]));
        let mut requested = String::new();
        cache::restore_native(
            &mut |cmd, _| {
                let a = args(cmd);
                if a[0] == "curl" {
                    let (_, query) = a.last().unwrap().split_once("actions/artifacts?name=").unwrap();
                    requested = query.split('&').next().unwrap().into();
                    return Ok(ok(json!({"artifacts":[]}).to_string()));
                }
                assert_eq!(&a[..3], [tool, "compiler-source-keys", module]);
                Ok(ok(json!({"targets":{module:{"key":"4".repeat(64)}}}).to_string()))
            },
            &env,
            root,
        )?;
        Ok(requested)
    };
    let first = name(ROOT_CONFIG)?;
    assert!(first.starts_with("omega-root-auditor-v1-"));
    let changed = |(old, new)| name(&ROOT_CONFIG.replace(old, new));
    assert_eq!(first, changed(NEW_VERSION)?);
    for setting in NEW_SETTINGS {
        assert_ne!(first, changed(setting)?);
    }
    Ok(())
}

#[test]
fn only_fresh_records_from_protected_pushes_are_staged() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let produced = dir.join("produced");
    fs::create_dir(&produced).unwrap();
    fs::create_dir(dir.join("restored")).unwrap();
    fs::write(dir.join("restored").join(key(1)), "old").unwrap();
    cache::prepare(&cache_env(dir)).unwrap();
    assert!(!dir.join("output").exists());
    fs::write(produced.join(key(2)), "fresh").unwrap();
    for (name, value) in [
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_REF_PROTECTED", "false"),
        ("GITHUB_REF_TYPE", "tag"),
        ("GITHUB_REF_NAME", "feature"),
    ] {
        let mut env = cache_env(dir);
        env.insert(name.into(), value.into());
        cache::prepare(&env).unwrap();
        assert!(!dir.join("output").exists());
    }
    for branch in ["dev", "integration-omega", "integration/omega"] {
        let mut env = cache_env(dir);
        env.insert("GITHUB_REF_NAME".into(), branch.into());
        cache::prepare(&env).unwrap();
        let outputs = fs::read_to_string(dir.join("output")).unwrap();
        let stage = Path::new(
            outputs
                .lines()
                .last()
                .unwrap()
                .strip_prefix("path=")
                .unwrap(),
        );
        assert_eq!(fs::read(stage.join(key(2))).unwrap(), b"fresh");
        assert!(!stage.join(key(1)).exists());
        let producer: Value =
            serde_json::from_slice(&fs::read(stage.join("producer.json")).unwrap()).unwrap();
        assert_eq!(
            producer,
            json!({"repository_id":42,"branch":branch,"run_id":1,"attempt":2,"sha":SHA})
        );
    }
    std::os::unix::fs::symlink(dir.join("restored").join(key(1)), produced.join(key(1))).unwrap();
    assert!(cache::prepare(&cache_env(dir)).is_err());
}

#[test]
fn initport_native_payload_has_capacity_for_the_full_generated_consumer() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let env = cache_env(tmp.path());
    let key = "9".repeat(64);
    let bundle = tmp.path().join("bundle");
    fs::create_dir(&bundle)?;
    fs::write(bundle.join("receipt.json"), serde_json::to_vec(&json!({
        "request":{"source":SHA,"input_sha256":key}
    }))?)?;
    let payload = fs::File::create(bundle.join("payload.tar.gz"))?;
    payload.set_len(230 * 1024 * 1024)?;
    assert!(cache::prepare_product(&env, "comparison", &key, &bundle).is_err());
    assert!(!bundle.join("producer.json").exists());
    payload.set_len(385 * 1024 * 1024)?;
    assert!(cache::prepare_product(&env, "initport", &key, &bundle).is_err());
    assert!(!bundle.join("producer.json").exists());
    payload.set_len(230 * 1024 * 1024)?;
    cache::prepare_product(&env, "initport", &key, &bundle)?;
    assert!(fs::read_to_string(tmp.path().join("output"))?.contains("name=omega-compiler-initport-v1-"));
    Ok(())
}

#[test]
fn hosted_sibling_requires_a_supported_parent_and_the_same_producer() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let producer = json!({"sha":SHA});
    let receipt = serde_json::to_vec(&json!({"request":{"source":SHA}}))?;
    let wrong = serde_json::to_vec(&json!({"request":{"source":HEAD}}))?;
    for (name, sibling, payload, accepted) in [
        ("verified", &receipt, b"hosted".as_slice(), true),
        ("wrong source", &wrong, b"hosted".as_slice(), false),
        ("symlink", &receipt, b"symlink".as_slice(), false),
    ] {
        let raw = archive(&producer, &[
            ("receipt.json", &receipt),
            ("payload.tar.gz", b"comparison"),
            ("hosted/receipt.json", sibling),
            ("hosted/payload.tar.gz", payload),
        ]);
        assert!(cache::extract_product_bundle(&raw, &producer, &tmp.path().join("denied"), "native").is_err());
        for profile in ["comparison", "strict-isolated"] {
            let path = tmp.path().join(format!("{profile}-{name}"));
            let ((_, root), hosted) = cache::extract_product_bundle(&raw, &producer, &path, profile)?;
            assert_eq!(root["request"]["source"], SHA);
            assert_eq!(fs::read(path.join("payload.tar.gz"))?, b"comparison");
            assert_eq!(hosted.is_some(), accepted, "{profile} {name}");
            if let Some(hosted) = hosted {
                assert_eq!(hosted["source"], SHA);
                assert_eq!(hosted["receipt_sha256"], format!("{:x}", Sha256::digest(&receipt)));
                assert_eq!(fs::read(path.join("hosted/payload.tar.gz"))?, b"hosted");
            }
        }
        assert!(cache::extract_product_bundle(&raw, &producer, &tmp.path().join("denied-prelude"), "strict").is_err());
    }
    let missing = archive(&producer, &[
        ("receipt.json", &receipt),
        ("payload.tar.gz", b"strict"),
        ("hosted/receipt.json", &receipt),
    ]);
    let path = tmp.path().join("strict-with-incomplete-hosted-child");
    let ((_, root), hosted) = cache::extract_product_bundle(&missing, &producer, &path, "strict-isolated")?;
    assert_eq!(root["request"]["source"], SHA);
    assert_eq!(fs::read(path.join("payload.tar.gz"))?, b"strict");
    assert!(hosted.is_none());
    let unknown = archive(&producer, &[
        ("receipt.json", &receipt),
        ("payload.tar.gz", b"strict"),
        ("hosted/unrecognized", b"unrecognized"),
    ]);
    assert!(cache::extract_product_bundle(&unknown, &producer, &tmp.path().join("unknown"), "strict-isolated").is_err());
    Ok(())
}

#[test]
fn strict_hosted_publication_preserves_the_parent_when_the_child_is_unavailable() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let env = cache_env(tmp.path());
    let key = "9".repeat(64);
    let bundle = tmp.path().join("strict-isolated");
    let child = bundle.join("hosted");
    fs::create_dir_all(&child)?;
    fs::write(bundle.join("receipt.json"), json!({
        "request": {"source": SHA, "input_sha256": key},
    }).to_string())?;
    fs::write(bundle.join("payload.tar.gz"), b"parent payload")?;
    fs::write(child.join("payload.tar.gz"), b"child payload")?;
    let child_receipt = child.join("receipt.json");
    fs::write(&child_receipt, json!({
        "request": {"source": HEAD, "input_sha256": "7".repeat(64)},
    }).to_string())?;

    cache::prepare_product(&env, "strict-isolated", &key, &bundle)?;
    assert!(!bundle.join("producer.json").exists());
    let announced = fs::read_to_string(tmp.path().join("output"))?;
    let parent_only = announced.lines().find_map(|line| line.strip_prefix("path=")).unwrap();
    let parent_only = Path::new(parent_only);
    assert_ne!(parent_only, bundle);
    assert_eq!(fs::read(parent_only.join("payload.tar.gz"))?, b"parent payload");
    assert!(!parent_only.join("hosted").exists());
    assert!(child_receipt.is_file());

    fs::write(&child_receipt, json!({
        "request": {"source": SHA, "input_sha256": "7".repeat(64)},
    }).to_string())?;
    cache::prepare_product(&env, "strict-isolated", &key, &bundle)?;
    assert!(fs::read_to_string(tmp.path().join("output"))?
        .contains(&format!("name=omega-compiler-strict-isolated-v1-{key}")));
    assert_eq!(fs::read(child.join("payload.tar.gz"))?, b"child payload");
    Ok(())
}

#[test]
fn cache_curl_failure_keeps_a_bounded_diagnostic() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut stderr = b"curl: (18) end of response with 41 bytes missing\n".to_vec();
    stderr.extend_from_slice(&[b'x'; 4096]);
    stderr.extend_from_slice(b"unretained diagnostic tail");
    let error = cache::fetch_product(
        &mut |command, input| {
            assert_eq!(command.get_program(), "curl");
            assert_eq!(input, b"Authorization: Bearer test-credential\n");
            Ok(Output {
                status: ExitStatus::from_raw(18 << 8),
                stdout: b"cache-response-body-must-stay-private".to_vec(),
                stderr: stderr.clone(),
            })
        },
        &cache_env(tmp.path()),
        "comparison",
        &"7".repeat(64),
        tmp.path(),
    )
    .unwrap_err();
    let diagnostic = format!("{error:#}");
    assert!(diagnostic.contains("exit status: 18"));
    assert!(diagnostic.contains("curl: (18) end of response with 41 bytes missing"));
    assert!(diagnostic.len() < 1300, "curl diagnostic exceeds the log bound");
    assert!(diagnostic.contains("after receiving 37 response bytes"));
    assert!(diagnostic.contains("retaining 1024 of "));
    assert!(!diagnostic.contains("unretained diagnostic tail"));
    assert!(!diagnostic.contains("cache-response-body-must-stay-private"));
    assert!(fs::read_dir(tmp.path())?.next().is_none());
    Ok(())
}

#[test]
fn compiler_product_requires_the_protected_source_and_exact_input_before_handoff() {
    let module_key = "7".repeat(64);
    let sha = format!("{:040x}", 1);
    let producer = json!({"repository_id":42,"branch":"dev","run_id":1,"attempt":2,"sha":sha});
    let mut service = Service::default();
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let mut env = cache_env(root);
    env.insert("GITHUB_SHA".into(), sha.clone());
    env.remove("GH_TOKEN");
    env.insert("OMEGA_COMPILER_PRODUCT_TOKEN".into(), "artifact-credential".into());
    let bundle = root.join("bundle");
    fs::create_dir(&bundle).unwrap();
    let receipt = json!({"request":{"files":["outputs.jsonl"], "source":sha, "input_sha256":module_key}});
    let receipt_bytes = serde_json::to_vec(&receipt).unwrap();
    fs::write(bundle.join("receipt.json"), &receipt_bytes).unwrap();
    fs::write(bundle.join("payload.tar.gz"), b"payload").unwrap();
    env.insert("GITHUB_REF_PROTECTED".into(), "false".into());
    cache::prepare_product(&env, "comparison", &module_key, &bundle).unwrap();
    assert!(!bundle.join("producer.json").exists());
    env.insert("GITHUB_REF_PROTECTED".into(), "true".into());
    assert!(cache::prepare_product(&env, "comparison", &"8".repeat(64), &bundle).is_err());
    assert!(cache::prepare_product(&env, "unknown", &module_key, &bundle).is_err());
    assert!(!bundle.join("producer.json").exists());
    cache::prepare_product(&env, "comparison", &module_key, &bundle).unwrap();
    let name = format!("omega-compiler-comparison-v1-{module_key}");
    assert_eq!(fs::read_to_string(root.join("output")).unwrap(),
               format!("name={name}\npath={}\n", bundle.display()));
    assert_eq!(serde_json::from_slice::<Value>(&fs::read(bundle.join("producer.json")).unwrap()).unwrap(), producer);
    service.batch("dev", &[("receipt.json", &receipt_bytes), ("payload.tar.gz", b"interrupted")], "");
    let wrong_receipt = json!({"request":{"files":["outputs.jsonl"], "source":HEAD, "input_sha256":module_key}});
    let wrong_bytes = serde_json::to_vec(&wrong_receipt).unwrap();
    service.batch("dev", &[("receipt.json", &wrong_bytes), ("payload.tar.gz", b"wrong")], "");
    let accepted_receipt = json!({"request":{"files":["outputs.jsonl"], "source":format!("{:040x}", 3), "input_sha256":module_key}});
    let accepted_bytes = serde_json::to_vec(&accepted_receipt).unwrap();
    service.batch("dev", &[("receipt.json", &accepted_bytes), ("payload.tar.gz", b"right")], "");
    for (i, artifact) in service.artifacts.iter_mut().enumerate() {
        artifact["name"] = json!(name);
        let jobs = service.replies.get_mut(&format!("actions/runs/{}/attempts/2/jobs?per_page=100", i+1)).unwrap();
        let mut job: Value = serde_json::from_slice(jobs).unwrap();
        job["jobs"][0]["steps"][0]["name"] = json!("Upload the Omega comparison compiler cache");
        *jobs = serde_json::to_vec(&job).unwrap();
    }
    let intake = root.join("private-intake");
    fs::create_dir(&intake).unwrap();
    let mut downloads = 0;
    cache::fetch_product(
        &mut |command, stdin| {
            let a = args(command);
            assert_eq!(stdin, b"Authorization: Bearer artifact-credential\n");
            let path = a.last().unwrap().strip_prefix(&format!("https://api.github.com/repos/{REPO}/")).unwrap();
            if path == format!("actions/artifacts?name={name}&per_page=10") {
                return Ok(ok(json!({"artifacts":service.artifacts}).to_string()));
            }
            downloads += usize::from(path.ends_with("/zip"));
            if path == "actions/artifacts/1/zip" {
                assert!(a.windows(2).any(|pair| pair == ["--max-filesize", &service.artifacts[0]["size_in_bytes"].to_string()]));
                return Ok(Output {
                    status: ExitStatus::from_raw(18 << 8),
                    stdout: b"partial-zip-bytes-must-stay-private".to_vec(),
                    stderr: b"curl: (18) end of response with 41 bytes missing".to_vec(),
                });
            }
            if path == "actions/artifacts/2/zip" {
                assert!(fs::read_dir(&intake)?.next().is_none());
            }
            Ok(service.replies.get(path).map_or_else(failure, ok))
        },
        &env,
        "comparison",
        &module_key,
        &intake,
    ).unwrap();
    assert_eq!(downloads, 3);
    let entries = fs::read_dir(intake).unwrap().collect::<std::io::Result<Vec<_>>>().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(fs::read(entries[0].path().join("bundle/payload.tar.gz")).unwrap(), b"right");
}

#[cfg(test)]
#[derive(Default)]
struct Service {
    artifacts: Vec<Value>,
    replies: BTreeMap<String, Vec<u8>>,
    downloads: usize,
    lists: usize,
}
#[cfg(test)]
impl Service {
    fn batch(&mut self, branch: &str, rows: &[(&str, &[u8])], change: &str) {
        let id = self.artifacts.len() + 1;
        let sha = format!("{id:040x}");
        let mut producer =
            json!({"repository_id":42,"branch":branch,"run_id":id,"attempt":2,"sha":sha});
        if change == "stale" {
            producer["attempt"] = json!(1);
        }
        let raw = archive(&producer, rows);
        let mut artifact = json!({"id":id,"name":"omega-audit-results-v1","expired":false,"size_in_bytes":raw.len(),
            "workflow_run":{"id":id,"repository_id":42,"head_repository_id":42,"head_branch":branch,"head_sha":sha},
            "digest":format!("sha256:{:x}",Sha256::digest(&raw))});
        let mut run = json!({"id":id,"repository":{"id":42},"head_repository":{"id":42},"path":".github/workflows/check.yml","head_branch":branch,
            "head_sha":sha,"event":"push","status":"completed","conclusion":"success","run_attempt":2});
        let mut job = json!({"name":"Omega check (push)","run_id":id,"run_attempt":2,"head_sha":sha,"status":"completed","conclusion":"success",
            "steps":[{"name":"Upload fresh Omega audit records","conclusion":"success"}]});
        match change {
            "other name" => artifact["name"] = json!("other"),
            "expired" => artifact["expired"] = json!(true),
            "no digest" => artifact["digest"] = json!(""),
            "bad digest" => artifact["digest"] = json!(format!("sha256:{}", "0".repeat(64))),
            "large" => artifact["size_in_bytes"] = json!(64 * 1024 * 1024 + 1),
            "short" => artifact["size_in_bytes"] = json!(raw.len() + 1),
            "fork" => artifact["workflow_run"]["head_repository_id"] = json!(7),
            "other repo" => artifact["workflow_run"]["repository_id"] = json!(7),
            "run id" => run["id"] = json!(7),
            "run repo" => run["repository"]["id"] = json!(7),
            "run head repo" => run["head_repository"]["id"] = json!(7),
            "PR" => run["event"] = json!("pull_request"),
            "status" => run["status"] = json!("in_progress"),
            "conclusion" => run["conclusion"] = json!("failure"),
            "path" => run["path"] = json!("other"),
            "sha" => run["head_sha"] = json!(HEAD),
            "branch" => run["head_branch"] = json!("other"),
            "attempt" => run["run_attempt"] = json!(3),
            "job" => job["name"] = json!("check"),
            "job id" => job["run_id"] = json!(7),
            "job attempt" => job["run_attempt"] = json!(3),
            "job head" => job["head_sha"] = json!(HEAD),
            "skipped" => job["conclusion"] = json!("skipped"),
            "no upload" => job["steps"] = json!([]),
            "failed upload" => job["steps"][0]["conclusion"] = json!("failure"),
            _ => (),
        }
        self.artifacts.push(artifact);
        for (path, data) in [
            (
                format!("branches/{}", branch.replace('/', "%2F")),
                json!({"name":branch,"protected":change!="unprotected","commit":{"sha":HEAD}}),
            ),
            (
                format!("compare/{sha}...{HEAD}?per_page=1&page=2"),
                json!({"status":if change=="diverged"{"diverged"}else{"ahead"}}),
            ),
            (format!("actions/runs/{id}"), run),
            (
                format!("actions/runs/{id}/attempts/2/jobs?per_page=100"),
                json!({"jobs":[job]}),
            ),
        ] {
            self.replies
                .insert(path, serde_json::to_vec(&data).unwrap());
        }
        if change != "network" {
            self.replies
                .insert(format!("actions/artifacts/{id}/zip"), raw);
        }
    }

    fn restore(&mut self, base: &str) -> BTreeMap<String, Vec<u8>> {
        let tmp = tempfile::tempdir().unwrap();
        let mut env = cache_env(tmp.path());
        env.insert("GITHUB_BASE_REF".into(), base.into());
        cache::restore(
            &mut |cmd, input| {
                let a = args(cmd);
                assert_eq!(a[0], "curl");
                assert_eq!(input, b"Authorization: Bearer test-credential\n");
                assert!(!a.join(" ").contains("test-credential"));
                assert!(a.contains(&"--max-time".to_string()));
                let path = a
                    .last()
                    .unwrap()
                    .strip_prefix(&format!("https://api.github.com/repos/{REPO}/"))
                    .unwrap();
                if path == "actions/artifacts?name=omega-audit-results-v1&per_page=100" {
                    self.lists += 1;
                    return Ok(ok(json!({"artifacts":self.artifacts}).to_string()));
                }
                if path.ends_with("/zip") {
                    self.downloads += 1;
                }
                Ok(self.replies.get(path).map_or_else(failure, ok))
            },
            &env,
        )
        .unwrap();
        fs::read_dir(tmp.path().join("restored"))
            .unwrap()
            .map(|entry| {
                let path = entry.unwrap().path();
                (
                    path.file_name().unwrap().to_string_lossy().into_owned(),
                    fs::read(path).unwrap(),
                )
            })
            .collect()
    }
}

#[test]
fn rejects_untrusted_artifacts_before_download() {
    for change in [
        "other name",
        "expired",
        "no digest",
        "large",
        "fork",
        "other repo",
        "run id",
        "run repo",
        "run head repo",
        "PR",
        "status",
        "conclusion",
        "path",
        "sha",
        "branch",
        "attempt",
        "job",
        "job id",
        "job attempt",
        "job head",
        "skipped",
        "no upload",
        "failed upload",
        "diverged",
        "unprotected",
    ] {
        let mut service = Service::default();
        service.batch("dev", &[(&key(1), b"bad")], change);
        assert!(service.restore("dev").is_empty(), "{change}");
        assert_eq!(service.downloads, 0, "{change}");
    }
}
#[test]
fn combines_dev_and_the_current_integration_only() {
    for branch in ["integration-omega", "integration/omega"] {
        let mut service = Service::default();
        service.batch("dev", &[(&key(1), b"one")], "");
        service.batch(branch, &[(&key(2), b"two")], "");
        service.batch("integration-other", &[(&key(3), b"three")], "");
        assert_eq!(
            service.restore(branch),
            BTreeMap::from([(key(1), b"one".to_vec()), (key(2), b"two".to_vec())])
        );
        assert_eq!((service.downloads, service.lists), (2, 1));
        assert_eq!(
            service.restore("dev"),
            BTreeMap::from([(key(1), b"one".to_vec())])
        );
    }
}

#[test]
fn conflicts_stay_missing_and_damaged_batches_never_publish_partial_rows() {
    let mut service = Service::default();
    for change in ["stale", "short", "network", "bad digest"] {
        service.batch("dev", &[(&key(3), b"bad")], change);
    }
    service.batch("dev", &[(&key(3), b"bad"), ("../bad", b"invalid")], "");
    service.batch("dev", &[(&key(1), b"one")], "");
    service.batch("dev", &[(&key(1), b"conflict"), (&key(2), b"good")], "");
    service.batch("dev", &[(&key(1), b"one"), (&key(2), b"good")], "");
    assert_eq!(
        service.restore("dev"),
        BTreeMap::from([(key(2), b"good".to_vec())])
    );
    assert_eq!(service.lists, 1);
}

#[test]
fn disk_reservation_cannot_clean_other_machines_or_accept_insufficient_free_space() {
    for (runner, free, after, expect) in [
        ("github-hosted", 13_631_488, 13_631_488, true),
        ("github-hosted", 13_631_487, 13_631_488, true),
        ("github-hosted", 13_631_487, 13_631_487, false),
        ("self-hosted", 13_631_487, 13_631_488, false),
    ] {
        let env = vars(&[
            ("GITHUB_WORKSPACE", "workspace"),
            ("RUNNER_ENVIRONMENT", runner),
            ("RUNNER_TEMP", "temp"),
            ("HOME", "home"),
        ]);
        let mut cleaned = false;
        let result = workflow::reserve(
            &mut |cmd, _| {
                let a = args(cmd);
                if a[0] == "sudo" {
                    assert_eq!(a, ["sudo", "rm", "-rf", "--", "/usr/local/lib/android/sdk"]);
                    cleaned = true;
                    return Ok(ok(""));
                }
                assert_eq!(a[0], "df");
                Ok(ok(format!(
                    "Size\nfs 123 45 {} 67% /\n",
                    if cleaned { after } else { free }
                )))
            },
            &env,
        );
        assert_eq!(result.is_ok(), expect);
        assert_eq!(cleaned, runner == "github-hosted" && free < 13_631_488);
    }
}

#[test]
fn mathlib_and_pinned_inputs_fail_closed() {
    let mut calls = vec![];
    let err = workflow::mathlib(
        &mut |cmd, _| {
            assert_eq!(cmd.get_current_dir(), Some(Path::new("checks/mathlib")));
            calls.push(args(cmd));
            Ok(if calls.len() == 2 { failure() } else { ok("") })
        },
        &Env::new(),
    )
    .unwrap_err();
    assert!(err.to_string().contains("command failed"));
    assert_eq!(calls[0], ["lake", "exe", "cache", "get"]);
    assert_eq!(
        calls[1],
        [
            "lake",
            "--no-cache",
            "--no-build",
            "build",
            "@mathlib/+Mathlib:olean"
        ]
    );
    assert!(
        workflow::verify_inputs(&mut |cmd, _| {
            let a = args(cmd);
            assert_eq!(&a[..5], ["git", "diff", "--exit-code", "HEAD", "--"]);
            assert_eq!(a.len(), 11);
            Ok(failure())
        })
        .is_err()
    );
}

#[test]
fn restored_mathlib_is_probed_before_the_exact_facet_check() {
    let env = vars(&[
        ("OMEGA_MATHLIB_RESTORED", "true"),
        ("GITHUB_WORKSPACE", "/workspace"),
        ("RUNNER_TEMP", "/temp"),
    ]);
    for code in [0, 3, 1, 124, -1] {
        let mut calls = vec![];
        let result = workflow::mathlib(
            &mut |cmd, input| {
                assert!(input.is_empty());
                calls.push(args(cmd));
                if calls.len() == 1 {
                    assert_eq!(cmd.get_current_dir(), Some(Path::new("checks/mathlib")));
                    let mut out = ok("");
                    out.status = ExitStatus::from_raw(if code < 0 { 9 } else { code << 8 });
                    return Ok(out);
                }
                Ok(ok(""))
            },
            &env,
        );
        assert_eq!(
            calls[0],
            [
                "timeout",
                "300",
                "lake",
                "build",
                "--no-cache",
                "--no-build",
                "Mathlib"
            ]
        );
        if code == 0 || code == 3 {
            result.unwrap();
            let facet = [
                "lake",
                "--no-cache",
                "--no-build",
                "build",
                "@mathlib/+Mathlib:olean",
            ];
            if code == 0 {
                assert_eq!(calls[1], facet);
                assert_eq!(calls.len(), 3);
            } else {
                assert_eq!(calls[1], ["lake", "exe", "cache", "get"]);
                assert_eq!(calls[2], facet);
                assert_eq!(calls[3], ["lake", "exe", "cache", "clean!"]);
                assert_eq!(calls.len(), 5);
            }
        } else {
            assert!(result.is_err());
            assert_eq!(calls.len(), 1);
        }
    }
}

#[test]
fn install_verifies_versions_and_leaves_path_untouched_on_failure() {
    for (arch, target, digest) in [
        (
            "X64",
            "x86_64-unknown-linux-gnu",
            "620db834935d0da55ac9cda207b2e370e8034061cbb0228af5eb6c14b02f0c0c",
        ),
        (
            "ARM64",
            "aarch64-unknown-linux-gnu",
            "4f088beed941e0c3591e712a62f42a45dce07feea76b5040cce5652f9a6ae54f",
        ),
    ] {
        for cached in [None, Some("elan 4.2.0"), Some("elan 4.2.01")] {
            for relocated in [false, true] {
                check_install(arch, target, digest, cached, relocated);
            }
        }
    }
}

#[cfg(test)]
fn check_install(arch: &str, target: &str, digest: &str, cached: Option<&str>, relocated: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().to_str().unwrap();
    let elan_home = tmp
        .path()
        .join(if relocated { "elan-cache" } else { ".elan" });
    let bin = elan_home.join("bin");
    let elan = bin.join("elan");
    if cached.is_some() {
        use std::os::unix::fs::PermissionsExt;
        fs::create_dir_all(&bin).unwrap();
        fs::write(&elan, "").unwrap();
        fs::set_permissions(&elan, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut env = vars(&[
        ("HOME", root),
        ("RUNNER_OS", "Linux"),
        ("RUNNER_ARCH", arch),
        ("RUNNER_TEMP", root),
        ("PATH", "bin"),
        ("GITHUB_PATH", &format!("{root}/out")),
    ]);
    if relocated {
        env.insert("ELAN_HOME".into(), elan_home.to_str().unwrap().into());
    }
    let pin = tmp.path().join("lean-toolchain");
    let toolchain = "leanprover/lean4:v4.35.0";
    fs::write(&pin, format!("{toolchain}\n")).unwrap();

    let elan = elan.to_str().unwrap();
    let url =
        format!("https://github.com/leanprover/elan/releases/download/v4.2.0/elan-{target}.tar.gz");
    let archive = format!("{root}/elan.tar.gz");
    let installer = format!("{root}/elan-init");
    let mut expected = vec![];
    if let Some(version) = cached {
        expected.push((vec![elan, "--version"], version));
    }
    let reinstall = cached != Some("elan 4.2.0");
    if reinstall {
        expected.extend([
            (vec!["curl", "-fsSL", &url, "-o", &archive], ""),
            (vec!["sha256sum", "--check", "-"], ""),
            (vec!["tar", "-xzf", &archive, "-C", root, "elan-init"], ""),
            (
                vec![
                    &installer,
                    "-y",
                    "--default-toolchain",
                    "none",
                    "--no-modify-path",
                ],
                "",
            ),
            (vec![elan, "--version"], "elan 4.2.0 (mock)\n"),
        ]);
    }
    let lean_probe = expected.len() + 1;
    expected.extend([
        (
            vec![elan, "run", "--install", toolchain, "lean", "--version"],
            "Lean (version 4.35.0, mock, Release)\n",
        ),
        (
            vec![elan, "run", toolchain, "lake", "--version"],
            "Lake (mock)\n",
        ),
    ]);
    let mut cases: Vec<_> = (0..=expected.len()).map(|step| (step, None)).collect();
    if reinstall {
        cases.push((lean_probe - 1, Some("elan 4.2.01")));
    }
    cases.push((lean_probe, Some("Lean (version 4.35.01, mock, Release)")));
    let checksums = format!("{digest}  elan.tar.gz\n");
    let elan_path = format!("{}:bin", bin.display());
    for (fail_at, wrong_version) in cases {
        let mut calls = 0;
        let result = build::install(
            &mut |cmd, input| {
                let (command, stdout) = &expected[calls];
                assert_eq!(&args(cmd), command);
                if command[0] == "sha256sum" {
                    assert_eq!(cmd.get_current_dir(), Some(tmp.path()));
                    assert_eq!(input, checksums.as_bytes());
                } else {
                    assert!(input.is_empty());
                }
                if command[0] == elan {
                    assert!(cmd.get_envs().any(|(key, value)| key == "PATH"
                        && value.is_some_and(|value| value == elan_path.as_str())));
                }
                if command[0] == elan || command[0] == installer {
                    assert!(cmd.get_envs().any(|(key, value)| key == "ELAN_HOME"
                        && value.is_some_and(|value| value == elan_home.as_os_str())));
                }
                calls += 1;
                Ok(if calls == fail_at {
                    wrong_version.map_or_else(failure, ok)
                } else {
                    ok(stdout)
                })
            },
            &env,
            &pin,
        );
        if fail_at == 0 {
            result.unwrap();
            assert_eq!(calls, expected.len());
            assert_eq!(
                fs::read_to_string(&env["GITHUB_PATH"]).unwrap(),
                format!("{bin_path}\n", bin_path = bin.display())
            );
            fs::remove_file(&env["GITHUB_PATH"]).unwrap();
        } else {
            assert!(result.is_err(), "{arch}/{cached:?}, step {fail_at}");
            assert_eq!(calls, fail_at);
            assert!(!Path::new(&env["GITHUB_PATH"]).exists());
        }
    }
}

#[test]
fn install_rejects_missing_or_unsupported_runner_before_commands() {
    for (os, arch, diagnostic) in [
        ("Linux", None, "Missing RUNNER_ARCH"),
        ("Linux", Some("X86"), "Unsupported elan runner Linux/X86"),
        (
            "macOS",
            Some("ARM64"),
            "Unsupported elan runner macOS/ARM64",
        ),
    ] {
        let mut env = vars(&[("RUNNER_OS", os)]);
        if let Some(arch) = arch {
            env.insert("RUNNER_ARCH".into(), arch.into());
        }
        let error = build::install(
            &mut |_, _| panic!("invalid runner reached a command"),
            &env,
            Path::new("not-read"),
        )
        .unwrap_err();
        assert_eq!(error.to_string(), diagnostic);
    }
}

#[test]
fn pack_only_after_downstream_import_and_planner() {
    for scenario in [
        "public",
        "archive",
        "dependencies",
        "smoke failure",
        "unpack failure",
        "planner failure",
    ] {
        let root = tempfile::tempdir().unwrap();
        let temp = tempfile::tempdir().unwrap();
        let dest = root.path().join("release");
        let public = scenario == "public";
        let output = if public {
            "--public"
        } else {
            dest.to_str().unwrap()
        };
        fs::write(
            root.path().join("lean-toolchain"),
            "leanprover/lean4:v4.35.0",
        )
        .unwrap();
        let mut imported = false;
        let mut planned = false;
        let result = build::smoke(
            &mut |cmd, input| {
                let a = args(cmd);
                let wd = cmd.get_current_dir().unwrap_or(root.path());
                assert!(!dest.exists());
                if a[0] == "cp" {
                    let package = Path::new(&a[6]);
                    fs::write(
                        package.join("lake-manifest.json"),
                        if scenario == "dependencies" {
                            r#"{"packages":[{"name":"mathlib"}]}"#
                        } else {
                            r#"{"packages":[]}"#
                        },
                    )?;
                } else if a[0] == "lake" {
                    assert_eq!(a[1], "--no-cache");
                    match a[2].as_str() {
                        "update" if wd.ends_with("consumer") => {
                            fs::write(
                                wd.join("lake-manifest.json"),
                                r#"{"packages":[{"name":"omegamath","type":"path"}]}"#,
                            )?;
                        }
                        "build" => {
                            let lib = wd.join(".lake/build/lib/lean");
                            fs::create_dir_all(lib.join("OmegaMath"))?;
                            fs::write(lib.join("OmegaMath.olean"), "")?;
                            fs::write(lib.join("OmegaMath/Test.olean"), "")?;
                        }
                        "pack" => fs::write(wd.join(".lake").join(ARCHIVE), "archive")?,
                        "unpack" if scenario == "unpack failure" => return Ok(failure()),
                        "env" if a[3] == "lean" => {
                            let file = fs::read_to_string(&a[4])?;
                            assert_eq!(
                                file,
                                "import OmegaMath\nimport OmegaMath.Test\n\nexample : Omega.Nat = Nat := rfl\n"
                            );
                            if scenario == "smoke failure" {
                                return Ok(failure());
                            }
                            imported = true;
                        }
                        "env" => return Ok(ok("search\n")),
                        _ => (),
                    }
                } else if a[0] == "lean" {
                    assert_eq!(a[1], "--stdin");
                    assert!(std::str::from_utf8(input)?.contains("Lake.defaultBuildArchive"));
                    return Ok(ok(format!("{ARCHIVE}\n")));
                } else {
                    assert!(a[0].ends_with("omegaBackendPlan"));
                    assert_eq!(&a[1..], ["search", "OmegaBuild.Commands"]);
                    assert!(imported);
                    if scenario == "planner failure" {
                        return Ok(failure());
                    }
                    planned = true;
                }
                Ok(ok(""))
            },
            root.path(),
            output,
            temp.path(),
        );
        let success = matches!(scenario, "archive" | "public");
        assert_eq!(result.is_ok(), success, "{scenario} {result:?}");
        assert_eq!(planned, success);
        assert_eq!(dest.exists(), success && !public);
        if dest.exists() {
            assert_eq!(fs::read(dest.join(ARCHIVE)).unwrap(), b"archive");
        }
        assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 0);
    }
}

#[test]
#[ignore = "local cost measurement with synthetic GitHub responses"]
fn restore_batch_cost() {
    use std::time::Instant;
    let keys: Vec<_> = (0..1024).map(key).collect();
    let data = vec![b'1'; 4096];
    let entries: Vec<_> = keys.iter().map(|k| (k.as_str(), data.as_slice())).collect();
    let mut service = Service::default();
    service.batch("dev", &entries, "");
    let mut times = Vec::new();
    for _ in 0..7 {
        let start = Instant::now();
        let rows = service.restore("dev");
        times.push(start.elapsed().as_micros());
        assert_eq!(rows.len(), keys.len());
        assert!(keys.iter().all(|k| rows[k] == data));
    }
    assert_eq!((service.lists, service.downloads), (7, 7));
    times.sort_unstable();
    println!(
        "{} ZIP bytes, {} expanded bytes, 1024 records, 0 errors, restore/readback/cleanup us {times:?}, median {}",
        service.artifacts[0]["size_in_bytes"],
        data.len() * keys.len(),
        times[3]
    );
}

#[cfg(target_os = "linux")]
#[test]
fn offline_runs_as_original_user_and_propagates_sandbox_failure() {
    let env = vars(&[
        ("HOME", "/runner"),
        ("PATH", "/bin"),
        ("RUNNER_TEMP", "/temp"),
    ]);
    let mut calls = vec![];
    assert!(
        build::offline(
            &mut |cmd, _| {
                calls.push(args(cmd));
                Ok(if calls.len() == 1 {
                    ok("runner\n")
                } else {
                    failure()
                })
            },
            &env,
            "--public"
        )
        .is_err()
    );
    assert_eq!(calls[0], ["id", "-un"]);
    let call = &calls[1];
    assert_eq!(
        &call[..10],
        [
            "sudo", "-n", "unshare", "--net", "--", "runuser", "-u", "runner", "--", "env"
        ]
    );
    assert_eq!(
        &call[call.len() - 3..],
        ["offline-smoke", "--public", "/temp"]
    );
}

#[cfg(test)]
fn snapshot_env(dir: &Path) -> Env {
    let mut env = cache_env(dir);
    env.extend(vars(&[
        ("GITHUB_REF", "refs/heads/dev"),
        ("OMEGA_FULL_OUTCOME", "success"),
        ("OMEGA_AFFECTED_OUTCOME", "skipped"),
        ("OMEGA_BUILD_KEY", &"d".repeat(64)),
        ("RUNNER_TEMP", dir.to_str().unwrap()),
        ("RUNNER_OS", "Linux"),
        ("RUNNER_ARCH", "X64"),
        ("RUSTUP_TOOLCHAIN", "1.100.1"),
    ]));
    env
}

#[test]
fn build_key_ignores_modules_and_guides_and_invalidates_changed_inputs() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let env = snapshot_env(tmp.path());
    let key_with = |path: &str, blob: &str, arch: &str, config: &str| -> Result<String> {
        let mut env = env.clone();
        env.insert("RUNNER_ARCH".into(), arch.into());
        fs::write(&env["GITHUB_OUTPUT"], "")?;
        snapshot::build_key(
            &mut |cmd, input| {
                assert!(input.is_empty());
                match args(cmd).iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
                    ["git", "ls-tree", "-z", "HEAD", "--", "lakefile.toml"] => {
                        return Ok(ok(format!("100644 blob {blob}\tlakefile.toml\0")));
                    }
                    ["git", "show", "HEAD:lakefile.toml"] => return Ok(ok(config)),
                    _ => (),
                }
                assert_eq!(
                    args(cmd),
                    [
                        "git",
                        "ls-tree",
                        "-rz",
                        "HEAD",
                        "--",
                        "lean-toolchain",
                        "lakefile.toml",
                        "lake-manifest.json",
                        "src",
                        "strict",
                        "checks/mathlib",
                        "tools/ci",
                        "tools/audit",
                        "tools/initport"
                    ]
                );
                Ok(ok(format!("100644 blob {blob}\t{path}\0")))
            },
            &env,
        )?;
        Ok(fs::read_to_string(&env["GITHUB_OUTPUT"])?)
    };
    let key = |path: &str, blob: &str, arch: &str| key_with(path, blob, arch, ROOT_CONFIG);
    let lean = key("src/A.lean", SHA, "X64")?;
    for path in [
        "src/A.lean",
        "src/B.lean",
        "strict/OmegaInit/A.lean",
        "checks/mathlib/src/OmegaMathlib/A.lean",
        "src/README.md",
        "src/README.zh-CN.md",
        "tools/initport/README.md",
    ] {
        assert_eq!(lean, key(path, HEAD, "X64")?);
    }
    assert_ne!(lean, key("src/A.lean", SHA, "ARM64")?);
    for path in [
        "tools/audit/src/main.rs",
        "tools/ci/Cargo.lock",
        "lean-toolchain",
        "checks/mathlib/lakefile.toml",
        "checks/mathlib/lake-manifest.json",
        "src/seed.c",
        "src/OmegaChecks/InitPort/array_map_runtime.h",
        "tools/initport/src/Consumer.lean",
    ] {
        assert_ne!(key(path, SHA, "X64")?, key(path, HEAD, "X64")?);
    }
    // The blob differs in every case. Only the package version is not a compiler input.
    let root = key("lakefile.toml", SHA, "X64")?;
    let changed = |(old, new)| key_with("lakefile.toml", HEAD, "X64", &ROOT_CONFIG.replace(old, new));
    assert_eq!(root, changed(NEW_VERSION)?);
    for setting in NEW_SETTINGS {
        assert_ne!(root, changed(setting)?);
    }
    let exact = |blob| key_with("lakefile.toml", blob, "X64", "name =");
    assert_ne!(exact(SHA)?, exact(HEAD)?);
    assert!(snapshot::build_key(&mut |_, _| Ok(failure()), &env).is_err());
    Ok(())
}

#[cfg(test)]
fn snapshot_actions(a: &[String], name: &str) -> Output {
    snapshot_run(a, name, "dev", "completed", "success")
}

#[cfg(test)]
fn snapshot_run(a: &[String], name: &str, branch: &str, status: &str, result: &str) -> Output {
    let route = format!("repos/{REPO}/actions/runs/1");
    let build = if name.starts_with(release::AFFECTED.prefix) {
        release::AFFECTED
    } else {
        release::FULL
    };
    assert_eq!(&a[..2], ["gh", "api"]);
    let response = match a[2].strip_prefix(&route).unwrap() {
        "/attempts/2" => {
            json!({"repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
            "id":1,"run_attempt":2,"path":".github/workflows/check.yml","head_branch":branch,
            "head_sha":SHA,"status":status,"conclusion":result,"event":"push"})
        }
        "/attempts/2/jobs?per_page=100" => json!([{"jobs":[{"name":"Omega check (push)",
            "head_sha":SHA,"run_id":1,"run_attempt":2,"status":"completed","conclusion":"success",
            "steps":build.steps.map(|name| json!({"name":name,"status":"completed","conclusion":"success"}))}]}]),
        "/artifacts?per_page=100" => json!([{"artifacts":[{"name":name,"expired":false}]}]),
        _ => panic!("unexpected API {a:?}"),
    };
    ok(response.to_string())
}

#[test]
fn only_dev_checks_stage_and_actions_restores_compiler_outputs() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path().join("producer");
    let env = snapshot_env(tmp.path());
    let zip = tmp.path().join(snapshot::ARCHIVE);
    let files = [
        ".lake/build/omega-strict/lib/lean/OmegaMath.olean",
        "checks/mathlib/.lake/build/bin/omegaAudit",
        "checks/mathlib/.lake/build/lib/lean/OmegaMath.olean",
        "tools/ci/target/debug/omega-ci",
        ".lake/build/omega-checks/official-axioms.json",
        "checks/mathlib/.lake/packages/Mathlib/file",
        ".git/config",
    ];
    for name in files {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(&path, name)?;
    }
    fs::set_permissions(root.join(files[1]), fs::Permissions::from_mode(0o755))?;
    for (field, value) in [
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_REF", "refs/heads/feature"),
        ("OMEGA_FULL_OUTCOME", "skipped"),
        ("OMEGA_FULL_OUTCOME", "failure"),
        ("OMEGA_AFFECTED_OUTCOME", "failure"),
        ("GITHUB_REPOSITORY", "another/fork"),
    ] {
        let mut rejected = env.clone();
        rejected.insert(field.into(), value.into());
        if field == "OMEGA_AFFECTED_OUTCOME" {
            rejected.insert("OMEGA_FULL_OUTCOME".into(), "skipped".into());
        }
        assert!(snapshot::pack(&root, &zip, &rejected).is_err());
        assert!(!zip.exists());
    }
    for (full, affected, output, prefix) in [
        ("success", "skipped", "artifact", "omega-ci-build-2-"),
        ("skipped", "success", "record", "omega-ci-affected-2-"),
    ] {
        let mut env = env.clone();
        env.insert("OMEGA_FULL_OUTCOME".into(), full.into());
        env.insert("OMEGA_AFFECTED_OUTCOME".into(), affected.into());
        fs::write(&env["GITHUB_OUTPUT"], "")?;
        snapshot::pack(&root, &zip, &env)?;
        assert_eq!(zip.with_extension("json").exists(), full == "skipped");
        let name = format!("{prefix}{:x}", Sha256::digest(fs::read(&zip)?));
        assert_eq!(
            fs::read_to_string(&env["GITHUB_OUTPUT"])?,
            format!("{output}={name}\n")
        );
        let dest = tempfile::tempdir()?;
        snapshot::restore(
            &mut |cmd, input| {
                assert!(input.is_empty());
                let a = args(cmd);
                if a[0] == "git" {
                    return Ok(deleted(&a, ""));
                }
                Ok(snapshot_actions(&a, &name))
            },
            &env,
            dest.path(),
        )?;
        assert!(fs::read_to_string(&env["GITHUB_OUTPUT"])?.ends_with("source=Actions\n"));
        for name in &files[..4] {
            assert_eq!(fs::read_to_string(dest.path().join(name))?, *name);
        }
        for name in &files[4..] {
            assert!(!dest.path().join(name).exists())
        }
        assert_eq!(
            dest.path().join(files[1]).metadata()?.permissions().mode() & 0o777,
            0o755
        );
        // Only a completed and successful run on dev can supply a build.
        for (branch, status, result) in [
            ("dev", "in_progress", ""),
            ("dev", "completed", "failure"),
            ("feature", "completed", "success"),
        ] {
            let dest = tempfile::tempdir()?;
            fs::write(&env["GITHUB_OUTPUT"], "")?;
            snapshot::restore(
                &mut |cmd, _| {
                    let a = args(cmd);
                    if a[2].contains("/releases?") {
                        return Ok(ok("[[]]"));
                    }
                    Ok(snapshot_run(&a, &name, branch, status, result))
                },
                &env,
                dest.path(),
            )?;
            assert_eq!(fs::read_to_string(&env["GITHUB_OUTPUT"])?, "source=cold\n");
        }
    }
    // Affected checks that built only a part of the library leave the previous archive alone.
    for name in [files[0], files[2]] {
        let hidden = tmp.path().join("hidden");
        fs::rename(root.join(name), &hidden)?;
        for (full, affected, stored) in [
            ("skipped", "success", false),
            ("success", "skipped", true),
        ] {
            let mut env = env.clone();
            env.insert("OMEGA_FULL_OUTCOME".into(), full.into());
            env.insert("OMEGA_AFFECTED_OUTCOME".into(), affected.into());
            fs::write(&env["GITHUB_OUTPUT"], "")?;
            fs::write(root.join(".lake/build/other"), "")?;
            snapshot::pack(&root, &zip, &env)?;
            assert_eq!(!fs::read_to_string(&env["GITHUB_OUTPUT"])?.is_empty(), stored);
        }
        fs::rename(&hidden, root.join(name))?;
    }
    Ok(())
}

#[test]
fn the_workflow_has_the_steps_that_admit_a_build() {
    let workflow = include_str!("../../../.github/workflows/check.yml");
    for name in release::FULL.steps.iter().chain(&release::AFFECTED.steps) {
        assert_eq!(
            workflow.matches(&format!("      - name: {name}\n")).count(),
            1,
            "{name}"
        );
    }
}

#[cfg(test)]
fn deleted(a: &[String], paths: &str) -> Output {
    assert_eq!(
        a,
        [
            "git",
            "diff",
            "--no-renames",
            "--diff-filter=D",
            "--name-only",
            "-z",
            SHA,
            "HEAD",
            "--",
            "src",
            "strict",
            "checks/mathlib",
        ]
    );
    ok(paths)
}

#[test]
fn restored_builds_leave_out_every_output_of_deleted_modules() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let env = snapshot_env(tmp.path());
    let root = tmp.path().join("producer");
    let zip = tmp.path().join(snapshot::ARCHIVE);
    let stale = [
        ".lake/build/omega-strict/lib/lean/OmegaMath/A/Gone.olean",
        ".lake/build/omega-strict/lib/lean/OmegaMath/A/Gone.olean.private",
        ".lake/build/omega-strict/lib/lean/OmegaMath/A/Gone.trace",
        ".lake/build/omega-common/ir/OmegaMath/A/Gone.c.o.export",
        "checks/mathlib/.lake/build/lib/lean/OmegaMath/A/Gone.ilean",
        ".lake/build/omega-strict/lib/lean/OmegaInit/Old.olean",
        "checks/mathlib/.lake/build/lib/lean/OmegaMathlib/Old.olean",
        "checks/mathlib/.lake/build/lib/lean/ProductCorrespondence.olean",
    ];
    let current = [
        ".lake/build/omega-strict/lib/lean/OmegaMath/A.olean",
        ".lake/build/omega-strict/lib/lean/OmegaMath/A/GoneToo.olean",
        ".lake/build/omega-strict/lib/lean/OmegaMath/A/Gone/Kept.olean",
        "checks/mathlib/.lake/build/lib/lean/OmegaMath/B.olean",
        "tools/ci/target/OmegaMath/A/Gone.d",
    ];
    for name in stale.iter().chain(&current) {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(&path, name)?;
    }
    fs::write(&env["GITHUB_OUTPUT"], "")?;
    snapshot::pack(&root, &zip, &env)?;
    let output = fs::read_to_string(&env["GITHUB_OUTPUT"])?;
    let artifact = output.trim().strip_prefix("artifact=").unwrap();
    for diff in [
        Some(
            "src/OmegaMath/A/Gone.lean\0strict/OmegaInit/Old.lean\0src/README.md\0\
             checks/mathlib/src/OmegaMathlib/Old.lean\0checks/mathlib/ProductCorrespondence.lean\0",
        ),
        None,
    ] {
        let dest = tempfile::tempdir()?;
        fs::write(&env["GITHUB_OUTPUT"], "")?;
        snapshot::restore(
            &mut |cmd, _| {
                let a = args(cmd);
                if a[0] == "git" {
                    return Ok(diff.map_or_else(failure, |paths| deleted(&a, paths)));
                }
                if a[2].contains("/releases?") {
                    return Ok(ok("[[]]"));
                }
                Ok(snapshot_actions(&a, artifact))
            },
            &env,
            dest.path(),
        )?;
        let result = fs::read_to_string(&env["GITHUB_OUTPUT"])?;
        // Without the history the deleted modules are unknown, so nothing is restored.
        let source = if diff.is_some() { "Actions" } else { "cold" };
        assert_eq!(result, format!("source={source}\n"));
        for name in stale {
            assert!(!dest.path().join(name).exists(), "{name}");
        }
        for name in current {
            assert_eq!(dest.path().join(name).exists(), diff.is_some(), "{name}");
        }
    }
    assert!(snapshot::output_of(b"x/a", b"a"));
    for stem in ["a", "/", "xa", "x/b"] {
        assert!(!snapshot::output_of(stem.as_bytes(), b"a"));
    }
    Ok(())
}

#[test]
fn actions_restores_only_lake_outputs_when_cargo_sources_change() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let mut env = snapshot_env(tmp.path());
    let zip = tmp.path().join(snapshot::ARCHIVE);
    let key = |env: &Env, lean_mode: &str, cargo_blob: &str| -> Result<String> {
        fs::write(&env["GITHUB_OUTPUT"], "")?;
        snapshot::build_key(
            &mut |cmd, _| {
                assert_eq!(args(cmd)[3], "HEAD");
                Ok(ok(format!(
                    "{lean_mode} blob {SHA}\tlean-toolchain\0\
                     100644 blob {cargo_blob}\ttools/initport/src/build.rs\0"
                )))
            },
            env,
        )?;
        let output = fs::read_to_string(&env["GITHUB_OUTPUT"])?;
        Ok(output
            .lines()
            .next()
            .unwrap()
            .strip_prefix("key=")
            .unwrap()
            .to_owned())
    };
    let old_key = key(&env, "100644", SHA)?;
    let current_key = key(&env, "100644", HEAD)?;
    assert_ne!(old_key, current_key);
    env.insert("OMEGA_BUILD_KEY".into(), old_key);
    let root = tmp.path().join("producer");
    for name in [
        ".lake/build/lib/lean/A.olean",
        ".lake/build/lib/lean/Gone.olean",
        "checks/mathlib/.lake/build/bin/omegaAudit",
        "tools/ci/target/debug/omega-ci",
    ] {
        let file = root.join(name);
        fs::create_dir_all(file.parent().unwrap())?;
        fs::write(&file, name)?;
    }
    fs::write(&env["GITHUB_OUTPUT"], "")?;
    snapshot::pack(&root, &zip, &env)?;
    let output = fs::read_to_string(&env["GITHUB_OUTPUT"])?;
    let artifact = output.trim().strip_prefix("artifact=").unwrap();

    for (lean_mode, hit) in [("100644", true), ("100755", false)] {
        let candidate = key(&env, lean_mode, HEAD)?;
        assert_eq!(candidate == current_key, hit);
        env.insert("OMEGA_BUILD_KEY".into(), candidate);
        let dest = tempfile::tempdir()?;
        snapshot::restore(
            &mut |cmd, input| {
                assert!(input.is_empty());
                let a = args(cmd);
                if a[0] == "git" && a[1] == "diff" {
                    return Ok(deleted(&a, "src/Gone.lean\0"));
                }
                if a[0] == "git" {
                    let (mode, cargo_blob) = match a[3].as_str() {
                        SHA => ("100644", SHA),
                        "HEAD" => (lean_mode, HEAD),
                        _ => panic!("unexpected build input: {a:?}"),
                    };
                    return Ok(ok(format!(
                        "{mode} blob {SHA}\tlean-toolchain\0\
                         100644 blob {cargo_blob}\ttools/initport/src/build.rs\0"
                    )));
                }
                if a[2].contains("/releases?") {
                    return Ok(ok("[[]]"));
                }
                Ok(snapshot_actions(&a, artifact))
            },
            &env,
            dest.path(),
        )?;
        let result = fs::read_to_string(&env["GITHUB_OUTPUT"])?;
        let source = if hit { "ActionsLean" } else { "cold" };
        assert!(result.ends_with(&format!("source={source}\n")));
        assert_eq!(
            dest.path().join(".lake/build/lib/lean/A.olean").is_file(),
            hit
        );
        assert_eq!(
            dest.path()
                .join("checks/mathlib/.lake/build/bin/omegaAudit")
                .is_file(),
            hit
        );
        assert!(!dest.path().join("tools/ci/target").exists());
        assert!(!dest.path().join(".lake/build/lib/lean/Gone.olean").exists());
    }
    Ok(())
}

#[test]
fn release_fallback_is_pinned_and_rejects_inconsistent_or_missing_assets() -> Result<()> {
    // The previous full key keeps the Lean path and the Markdown blob.
    let historical_key = "bbc06a280ae4cb15f5ab30281844a8710e411d53bc1f5fefbf63348382eee332";
    for scenario in [
        "missing cache",
        "corrupt cache",
        "digest mismatch",
        "no release",
        "wrong key",
        "wrong tag",
        "wrong attempt",
        "timeout",
        "damaged asset",
        "broken manifest",
        "required release",
        "required absent",
        "required historical",
        "required historical wrong head",
        "required historical wrong key",
        "required historical wrong ZIP key",
        "required historical wrong ZIP source",
        "required historical damaged asset",
        "required historical wrong attempt",
        "required historical wrong tag",
        "required release wrong head",
        "ordinary historical",
    ] {
        let tmp = tempfile::tempdir()?;
        let dest = tempfile::tempdir()?;
        let mut env = snapshot_env(tmp.path());
        let file = tmp.path().join("release.zip");
        let current_key = "d".repeat(64);
        let checkout = if scenario.ends_with("wrong head") {
            HEAD
        } else {
            SHA
        };
        let archive_key = if scenario.contains("historical")
            && !scenario.ends_with("wrong ZIP key")
        {
            historical_key
        } else {
            &current_key
        };
        let archive_source = if scenario.ends_with("wrong ZIP source") {
            HEAD
        } else {
            SHA
        };
        snapshot::fixture(&file, archive_source, 1, 2, archive_key)?;
        let bytes = fs::read(&file)?;
        let asset = |id: u64, name: &str, data: &[u8]| json!({"id":id,"name":name,"size":data.len(),"digest":format!("sha256:{:x}",Sha256::digest(data))});
        let cache = asset(22, snapshot::ARCHIVE, &bytes);
        let wrong_key = "a".repeat(64);
        let manifest_key = if scenario.ends_with("wrong key") {
            &wrong_key
        } else if scenario.contains("historical") {
            historical_key
        } else {
            &current_key
        };
        let manifest = json!({"repository":REPO,"source":SHA,"ci_run":1,
            "ci_attempt":if scenario.ends_with("wrong attempt") {3} else {2},
            "ci_cache_key":manifest_key,
            "assets":{(snapshot::ARCHIVE):cache["digest"]}});
        let wrong = json!({"ci_cache_key":"b".repeat(64)}).to_string();
        let data = manifest.to_string();
        let old = json!({"tag_name":RC,"draft":false,"published_at":"2026-10-10T00:00:00Z",
                       "assets":[cache,asset(11,MANIFEST,data.as_bytes())]});
        let incompatible = json!({"tag_name":"v1","draft":false,"published_at":"2026-11-10T00:00:00Z",
                                "assets":[cache,asset(33,MANIFEST,wrong.as_bytes())]});
        let draft = json!({"tag_name":"v2","draft":true,"published_at":"2026-12-10T00:00:00Z",
                         "assets":[cache,asset(44,MANIFEST,data.as_bytes())]});
        let local = tmp.path().join(snapshot::ARCHIVE);
        if scenario.starts_with("required") {
            let tag = if scenario == "required absent" {
                "v9.9.9"
            } else {
                RC
            };
            env.insert("OMEGA_RESTORE_RELEASE".into(), tag.into());
            fs::copy(&file, &local)?;
        }
        if scenario == "corrupt cache" {
            fs::write(&local, "not a zip")?;
        }
        if scenario == "digest mismatch" {
            fs::copy(&file, &local)?;
        }
        let mut requests = vec![];
        let result = snapshot::restore(
            &mut |cmd, stdin| {
                let a = args(cmd);
                if a[0] == "curl" {
                    assert_eq!(stdin, b"Authorization: Bearer test-credential\n");
                    assert_eq!(
                        &a[..7],
                        [
                            "curl",
                            "-q",
                            "-fsSL",
                            "--proto",
                            "=https",
                            "--max-time",
                            "180"
                        ]
                    );
                    assert_eq!(
                        &a[9..14],
                        ["-H", "Accept: application/octet-stream", "-H", "@-", "-o"]
                    );
                    let id = a[15]
                        .strip_prefix(&format!(
                            "https://api.github.com/repos/{REPO}/releases/assets/"
                        ))
                        .unwrap();
                    requests.push(id.to_string());
                    let mut body = match id {
                        "11" => data.as_bytes(),
                        "22" => &bytes,
                        "33" => wrong.as_bytes(),
                        _ => panic!(),
                    }
                    .to_vec();
                    assert_eq!(a[8], body.len().to_string());
                    if (id == "22" && scenario.ends_with("damaged asset"))
                        || (id == "11" && scenario == "broken manifest")
                    {
                        body[0] ^= 1;
                    }
                    if scenario == "timeout" {
                        return Ok(failure());
                    }
                    fs::write(&a[14], body)?;
                    return Ok(ok(""));
                }
                assert!(stdin.is_empty());
                if a[0] == "git" {
                    if a == ["git", "rev-parse", "--verify", "HEAD"] {
                        assert!(scenario.starts_with("required"));
                        return Ok(ok(checkout));
                    }
                    if a[1] == "ls-tree" {
                        assert_eq!(
                            a,
                            [
                                "git",
                                "ls-tree",
                                "-rz",
                                SHA,
                                "--",
                                "lean-toolchain",
                                "lakefile.toml",
                                "lake-manifest.json",
                                "src",
                                "strict",
                                "checks/mathlib",
                                "tools/ci",
                                "tools/audit",
                                "tools/initport"
                            ]
                        );
                        return Ok(ok(format!(
                            "100644 blob {SHA}\tsrc/A.lean\0\
                             100644 blob {SHA}\tsrc/README.md\0"
                        )));
                    }
                    return Ok(deleted(&a, "src/Gone.lean\0"));
                }
                if a[2].contains("/actions/") {
                    assert!(!scenario.starts_with("required"));
                    return Ok(snapshot_actions(
                        &a,
                        &format!("omega-ci-build-2-{}", "f".repeat(64)),
                    ));
                }
                if a[2].ends_with("releases?per_page=100") {
                    assert_eq!(&a[3..], ["--paginate", "--slurp"]);
                    return Ok(ok(if scenario == "no release" {
                        json!([[]])
                    } else {
                        json!([[old, draft], [incompatible]])
                    }
                    .to_string()));
                }
                assert_eq!(a[2], format!("repos/{REPO}/git/matching-refs/tags/{RC}"));
                Ok(ok(
                    json!([{"ref":format!("refs/tags/{RC}"),"object":{"type":"commit",
                "sha":if scenario.ends_with("wrong tag"){HEAD}else{SHA}}}])
                    .to_string(),
                ))
            },
            &env,
            dest.path(),
        );
        if scenario.starts_with("required")
            && !matches!(
                scenario,
                "required release" | "required release wrong head" | "required historical"
            )
        {
            assert!(result.is_err(), "{scenario}");
            let downloads: &[&str] = if scenario == "required absent" {
                &[]
            } else if scenario.ends_with("wrong attempt")
                || scenario.ends_with("wrong ZIP key")
                || scenario.ends_with("wrong ZIP source")
                || scenario.ends_with("damaged asset")
            {
                &["11", "22"]
            } else {
                &["11"]
            };
            assert_eq!(requests, downloads, "{scenario}");
            assert!(!Path::new(&env["GITHUB_OUTPUT"]).exists(), "{scenario}");
            assert!(fs::read_dir(dest.path())?.next().is_none());
            continue;
        }
        result.with_context(|| scenario.to_string())?;
        let hit = matches!(
            scenario,
            "missing cache"
                | "corrupt cache"
                | "digest mismatch"
                | "required release"
                | "required release wrong head"
                | "required historical"
        );
        let source = if hit { "Release" } else { "cold" };
        assert_eq!(
            fs::read_to_string(&env["GITHUB_OUTPUT"])?,
            format!("source={source}\n"),
            "{scenario}"
        );
        if hit {
            if scenario.starts_with("required") {
                assert_eq!(requests, ["11", "22"]);
            } else {
                assert_eq!(requests, ["33", "11", "22"]);
            }
            assert_eq!(
                fs::read(dest.path().join(".lake/build/output"))?,
                b"compiled"
            );
            assert!(!dest.path().join(".lake/build/Gone.olean").exists());
        } else {
            assert!(fs::read_dir(dest.path())?.next().is_none(), "{scenario}");
        }
    }
    Ok(())
}

#[test]
fn rejected_entries_never_leave_partial_compiler_outputs() -> Result<()> {
    use zip::write::SimpleFileOptions;
    for extra in [
        "../outside",
        ".lake/build/../../escaped",
        ".git/config",
        ".lake/build/omega-checks/official-axioms.json",
        "/.lake/build/x",
        "tools/ci/target/link",
        "missing root",
    ] {
        let tmp = tempfile::tempdir()?;
        let dest = tempfile::tempdir()?;
        let env = snapshot_env(tmp.path());
        let file = tmp.path().join(snapshot::ARCHIVE);
        let mut zip = zip::ZipWriter::new(fs::File::create(&file)?);
        zip.set_comment(
            json!({"schema":"omega-ci-build/linux-x86_64/v1","repository":REPO,
            "source":SHA,"run":1,"attempt":2,"key":"d".repeat(64)})
            .to_string(),
        )?;
        let options = SimpleFileOptions::default();
        for name in [
            ".lake/build/test.olean",
            "tools/ci/target/debug/ci",
            "checks/mathlib/.lake/build/other.olean",
            extra,
        ] {
            if extra == "missing root" && name.starts_with("checks/") {
                break;
            }
            if name.ends_with("/link") {
                zip.add_symlink(name, "/outside", options)?;
            } else {
                zip.start_file(name, options)?;
                zip.write_all(b"attempted write")?;
            }
        }
        zip.finish()?;
        let name = format!("omega-ci-build-2-{:x}", Sha256::digest(fs::read(&file)?));
        let mut releases = false;
        snapshot::restore(
            &mut |cmd, _| {
                let a = args(cmd);
                if a[0] == "git" {
                    return Ok(deleted(&a, ""));
                }
                if a[2].contains("/releases?") {
                    releases = true;
                    return Ok(ok("[[]]"));
                }
                Ok(snapshot_actions(&a, &name))
            },
            &env,
            dest.path(),
        )?;
        assert!(releases, "{extra}");
        assert_eq!(fs::read_to_string(&env["GITHUB_OUTPUT"])?, "source=cold\n");
        assert!(fs::read_dir(dest.path())?.next().is_none(), "{extra}");
    }
    assert!(snapshot::entry_allowed(
        true,
        true,
        true,
        false,
        u64::MAX,
        0,
        u64::MAX
    ));
    assert!(!snapshot::entry_allowed(
        true,
        true,
        true,
        false,
        u64::MAX,
        1,
        u64::MAX
    ));
    assert!(!snapshot::writable_output(true, 10, 10, 0, 1, 1));
    Ok(())
}

#[test]
#[ignore = "measure local archive I/O with synthetic compiler output and mocked Actions"]
fn build_archive_cost() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path().join("outputs");
    let env = snapshot_env(tmp.path());
    let zip = tmp.path().join(snapshot::ARCHIVE);
    let bytes: Vec<_> = (0..2048u32)
        .flat_map(|n| Sha256::digest(n.to_le_bytes()))
        .collect();
    let dirs = [
        ".lake/build/lib/lean",
        "checks/mathlib/.lake/build/lib/lean",
        "tools/ci/target/debug/deps",
    ];
    for dir in dirs {
        fs::create_dir_all(root.join(dir))?;
        for i in 0..128 {
            fs::write(root.join(dir).join(i.to_string()), &bytes)?;
        }
    }
    for _ in 0..3 {
        let dest = tempfile::tempdir()?;
        fs::write(&env["GITHUB_OUTPUT"], "")?;
        snapshot::pack(&root, &zip, &env)?;
        let output = fs::read_to_string(&env["GITHUB_OUTPUT"])?;
        let name = output.trim().strip_prefix("artifact=").unwrap();
        snapshot::restore(
            &mut |cmd, _| Ok(snapshot_actions(&args(cmd), name)),
            &env,
            dest.path(),
        )?;
        for dir in dirs {
            for i in 0..128 {
                assert_eq!(fs::read(dest.path().join(dir).join(i.to_string()))?, bytes);
            }
        }
    }
    Ok(())
}
