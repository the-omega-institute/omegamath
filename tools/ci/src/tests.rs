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
        (RENAMED, "0110"),
        ("strict/OmegaInit/Prelude.lean", "0100"),
        ("tools/initport/src/main.rs", "1100"),
        ("tools/audit/src/policy.rs", "1100"),
        ("lake-manifest.json", "0110"),
        ("checks/mathlib/lakefile.toml", "1100"),
        ("checks/mathlib/lean-toolchain", "1100"),
        ("checks/mathlib/src/OmegaMathlib.lean", "1100"),
        ("checks/mathlib/lake-manifest.json", "1100"),
        ("tools/ci/src/cache.rs", "0001"),
        ("tools/ci/src/release.rs", "0001"),
        ("tools/ci/src/build.rs", "0011"),
        (".github/workflows/release.yml", "0011"),
        ("README.md", "0000"),
        ("checks/mathlib/README.md", "0000"),
        ("", "0000"),
        (".github/workflows/check.yml", "1111"),
        ("tools/ci/src/delta.rs", "1111"),
    ] {
        let mut git = |cmd: &mut Command, _: &[u8]| {
            assert_ne!(expected, "1111");
            assert_eq!(
                args(cmd),
                ["git", "ls-tree", BASE, "--", "tools/audit/src/main.rs"]
            );
            Ok(ok("present"))
        };
        let s = delta::select(&mut git, Some(BASE), path.as_bytes()).unwrap();
        assert_eq!(
            [s.full, s.lean, s.public, s.ci_tests].map(u8::from),
            expected.bytes().map(|b| b - b'0').collect::<Vec<_>>()[..],
            "{path}"
        );
    }
    for base in [None, Some(BASE)] {
        let s = delta::select(&mut |_, _| Ok(ok("")), base, b"").unwrap();
        assert!(s.full && s.lean && s.public && s.ci_tests);
    }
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
        "full=true\nlean=true\npublic=true\nci-tests=true\nreport-file=.lake/build/omega-checks/official-axioms.json\nmode=full\nneeds-build=true\n"
    );
    env.insert("FULL".into(), "false".into());
    for (shared, targets, expected) in [
        (json!([]), "", "mode=delta\n"),
        (json!([]), "x", "mode=delta\nneeds-build=true\n"),
        (json!(["x"]), "x", "mode=full\nneeds-build=true\n"),
    ] {
        fs::write(&env["GITHUB_OUTPUT"], "").unwrap();
        workflow::scope(
            &mut |cmd, _| {
                let a = args(cmd);
                assert_eq!(&a[..3], ["audit", "check", "--changed"]);
                fs::write(&a[5], json!({"shared":shared}).to_string())?;
                fs::write(&a[7], targets)?;
                Ok(ok(""))
            },
            &env,
        )
        .unwrap();
        assert_eq!(fs::read_to_string(&env["GITHUB_OUTPUT"]).unwrap(), expected);
    }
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
            ("GITHUB_REF", &format!("refs/tags/{RC}")),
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
            "wrong SHA",
            "other job",
            "PR job",
            "wrong attempt",
            "skipped",
            "duplicate job",
            "duplicate step",
            "wrong branch",
        ] {
            let mut env = release_env(false);
            env.insert("GITHUB_SHA".into(), HEAD.into());
            let mut run = json!({"id":45,"run_attempt":2,"path":".github/workflows/check.yml","head_branch":"dev","head_sha":SHA,"status":"completed","conclusion":"success","event":event});
            let step =
                json!({"name":"Run full Omega check","status":"completed","conclusion":"success"});
            let mut job = json!({"name":format!("Omega check ({event})"),"run_id":45,"run_attempt":2,"head_sha":SHA,"status":"completed","conclusion":"success","steps":[step]});
            match change {
                "wrong SHA" => run["head_sha"] = json!(HEAD),
                "wrong branch" => run["head_branch"] = json!("feature"),
                "other job" => job["head_sha"] = json!(HEAD),
                "PR job" => job["name"] = json!("check"),
                "wrong attempt" => job["run_attempt"] = json!(3),
                "skipped" => job["steps"][0]["conclusion"] = json!("skipped"),
                "duplicate step" => job["steps"] = json!([step, step]),
                _ => (),
            }
            let jobs = if change == "duplicate job" {
                json!([job, job])
            } else {
                json!([job])
            };
            let mut fetched = false;
            let result = release::gate(
                &mut |cmd, _| {
                    let a = args(cmd);
                    if a[0] == "git" {
                        fetched |= a[1] == "fetch";
                        return Ok(git(&a, HEAD));
                    }
                    let path = format!("repos/{REPO}/actions/runs/45/attempts/2");
                    if a[2] == path {
                        return Ok(ok(run.to_string()));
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
            assert!(fetched);
            assert_eq!(
                result.is_ok(),
                event != "pull_request" && change == "valid",
                "{event} {change} {result:?}"
            );
        }
    }
}

#[test]
fn bad_dispatch_identity_fails_before_network() {
    for (stable, key, value) in [
        (true, "GITHUB_SHA", HEAD),
        (true, "RELEASE_TAG", "v0.2.2"),
        (true, "GITHUB_REF", "refs/heads/dev"),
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
    let files = [ARCHIVE, MANIFEST].map(|name| {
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
    for scenario in [
        "new",
        "resume",
        "changed draft",
        "published",
        "stable",
        "corrupt",
        "wrong attempt",
    ] {
        let stable = matches!(scenario, "stable" | "corrupt" | "wrong attempt");
        let mut env = release_env(stable);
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
                        for name in [ARCHIVE, MANIFEST] {
                            fs::copy(dir.join(name), target.join(name))?;
                        }
                        if scenario == "corrupt" {
                            fs::write(target.join(ARCHIVE), "bad bytes")?;
                        }
                    } else {
                        assert_eq!(a[2], "upload");
                        assert_eq!(&a[3], tag);
                        assert_eq!(a.len(), if scenario == "resume" { 7 } else { 8 });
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
                    p if p == format!("releases/tags/{RC}") => remote_release(&dir, RC, false),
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
                            r["assets"][0]["digest"] = json!("different");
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
        if scenario == "stable" {
            for name in [ARCHIVE, MANIFEST] {
                assert_eq!(
                    fs::read(target.join(name)).unwrap(),
                    fs::read(dir.join(name)).unwrap()
                );
            }
        }
    }
}

#[test]
fn only_linux_arm64_archive_allowed() {
    for names in [
        vec![],
        vec!["macos.tar.gz"],
        vec![ARCHIVE, "macos.tar.gz"],
        vec!["linux-x86_64.tar.gz"],
    ] {
        let tmp = tempfile::tempdir().unwrap();
        for name in names {
            fs::write(tmp.path().join(name), "archive").unwrap();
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
                &release_env(false),
                tmp.path()
            )
            .is_err()
        );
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
fn install_verifies_versions_and_leaves_path_untouched_on_failure() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().to_str().unwrap();
    let env = vars(&[
        ("HOME", root),
        ("RUNNER_TEMP", root),
        ("PATH", "bin"),
        ("GITHUB_PATH", &format!("{root}/out")),
    ]);
    let pin = tmp.path().join("lean-toolchain");
    fs::write(&pin, "leanprover/lean4:v4.35.0\n").unwrap();
    for fail_at in [1, 6, 7] {
        let mut calls = vec![];
        let result = build::install(
            &mut |cmd, _| {
                let a = args(cmd);
                calls.push(a);
                Ok(if calls.len() == fail_at {
                    failure()
                } else {
                    ok("")
                })
            },
            &env,
            &pin,
        );
        assert_eq!(&calls[0][..2], ["curl", "-fsSL"]);
        assert!(calls[0][2].contains("elan/releases/download/v4.2.0/"));
        if fail_at <= 6 {
            assert!(result.is_err());
            assert!(!Path::new(&env["GITHUB_PATH"]).exists());
        } else {
            result.unwrap();
            assert_eq!(
                &calls[3][1..],
                ["toolchain", "install", "leanprover/lean4:v4.35.0"]
            );
            assert_eq!(
                calls[4],
                [format!("{root}/.elan/bin/lean"), "--version".into()]
            );
            assert_eq!(
                calls[5],
                [format!("{root}/.elan/bin/lake"), "--version".into()]
            );
            assert_eq!(
                fs::read_to_string(&env["GITHUB_PATH"]).unwrap(),
                format!("{root}/.elan/bin\n")
            );
        }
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
