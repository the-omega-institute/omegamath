#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn asset_identity(tag: bool, source: bool, preview: bool, digests: bool,
                      draft: bool, expected_draft: bool) -> (ok: bool)
    ensures ok == (tag && source && preview && digests && draft == expected_draft),
{
    tag && source && preview && digests && draft == expected_draft
}

pub fn allowed_dispatch(promoting: bool, dev: bool, main: bool, same_source: bool)
    -> (ok: bool)
    ensures ok == (if promoting { main && same_source } else { dev }),
{
    if promoting { main && same_source } else { dev }
}

pub fn allowed_tag(promoting: bool, stable_tag: bool, rc_tag: bool, test_tag: bool, candidate_rc: bool)
    -> (ok: bool)
    ensures ok == (if promoting { stable_tag && candidate_rc } else { rc_tag || test_tag }),
{
    if promoting { stable_tag && candidate_rc } else { rc_tag || test_tag }
}

pub fn admitted_run(repository: bool, exact_attempt: bool, dev_source: bool,
                    event: bool, successful: bool) -> (ok: bool)
    ensures ok == (repository && exact_attempt && dev_source && event && successful),
{
    repository && exact_attempt && dev_source && event && successful
}

pub fn complete_release(count: usize, lake: bool, cache: bool, manifest: bool) -> (ok: bool)
    ensures ok == (count == 3 && lake && cache && manifest),
{
    count == 3 && lake && cache && manifest
}

pub fn eligible_artifact(first: bool, live: bool, digest: &[u8]) -> (ok: bool)
    ensures ok == (first && live && digest.len() == 64
        && forall|i: int| 0 <= i < 64 ==> crate::policy::hex_digit(#[trigger] digest@[i])),
{
    first && live && crate::policy::hex(digest, 64)
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
pub const REPO: &str = "the-omega-institute/omegamath";
#[cfg(not(verus_keep_ghost))]
pub const ARCHIVE: &str = "omegamath-aarch64-unknown-linux-gnu.tar.gz";
#[cfg(not(verus_keep_ghost))]
pub const MANIFEST: &str = "omegamath-release.json";

// A check that produced a CI build: the artifact that records the ZIP digest, and the
// steps that must have succeeded. Only the full check can supply a release.
#[cfg(not(verus_keep_ghost))]
pub struct Build {
    pub output: &'static str,
    pub prefix: &'static str,
    pub steps: [&'static str; 2],
}
#[cfg(not(verus_keep_ghost))]
pub const FULL: Build = Build {
    output: "artifact",
    prefix: "omega-ci-build-",
    steps: ["Run full Omega check", "Stage Omega CI build for release"],
};
#[cfg(not(verus_keep_ghost))]
pub const AFFECTED: Build = Build {
    output: "record",
    prefix: "omega-ci-affected-",
    steps: [
        "Run affected Omega checks",
        "Record the Omega CI build for later checks",
    ],
};

#[cfg(not(verus_keep_ghost))]
struct Input<'a> {
    tag: &'a str,
    source: &'a str,
    run: u64,
    attempt: u64,
    candidate: &'a str,
    toolchain: String,
}

#[cfg(not(verus_keep_ghost))]
type Assets = BTreeMap<String, String>;

// verus-boundary 4c2b89542fec2958c3c6e65f799d4ee0ee90e321d0415c6b351e3214d0d8ec3c Reads dispatch inputs, the source commit and pinned Lake metadata through Git.
#[cfg(not(verus_keep_ghost))]
fn inputs<'a>(runner: &mut Run<'_>, env: &'a Env) -> Result<Input<'a>> {
    let tag = required(env, "RELEASE_TAG")?;
    let source = required(env, "SOURCE_SHA")?;
    let run = required(env, "CI_RUN")?.parse()?;
    let attempt = required(env, "CI_ATTEMPT")?.parse()?;
    let candidate = env.get("CANDIDATE_TAG").map_or("", String::as_str);
    let reference = required(env, "GITHUB_REF")?;
    let head = capture(runner, "git", &["rev-parse", "HEAD"])?;
    ensure!(
        required(env, "GITHUB_REPOSITORY")?.eq_ignore_ascii_case(REPO)
            && policy::hex(source.as_bytes(), 40)
            && head == required(env, "GITHUB_SHA")?
            && run > 0
            && attempt > 0,
        "Invalid workflow checkout, source SHA or CI run identity."
    );
    ensure!(
        allowed_dispatch(
            !candidate.is_empty(),
            reference == "refs/heads/dev",
            reference == "refs/heads/main",
            head == source
        ),
        "Dispatch candidate releases from dev and stable releases from main at the verified source."
    );
    if source != head {
        capture(
            runner,
            "git",
            &["fetch", "--no-tags", "--depth=1", "origin", source],
        )?;
    }
    let config: toml::Table = toml::from_str(&capture(
        runner,
        "git",
        &["show", &format!("{source}:lakefile.toml")],
    )?)?;
    let version = config
        .get("version")
        .and_then(toml::Value::as_str)
        .context("missing version")?;
    ensure!(
        version.split('.').count() == 3
            && version
                .split('.')
                .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())),
        "Expected a base version in lakefile.toml"
    );
    let stable = format!("v{version}");
    let preview = |s: &str, kind: &str| {
        s.strip_prefix(&format!("{stable}-{kind}."))
            .is_some_and(|n| {
                !n.is_empty() && !n.starts_with('0') && n.bytes().all(|c| c.is_ascii_digit())
            })
    };
    ensure!(
        allowed_tag(
            !candidate.is_empty(),
            tag == stable,
            preview(tag, "rc"),
            preview(tag, "test"),
            preview(candidate, "rc")
        ),
        "Invalid release tag or candidate for {version}"
    );
    let toolchain = capture(
        runner,
        "git",
        &["show", &format!("{source}:lean-toolchain")],
    )?;
    ensure!(!toolchain.is_empty(), "lean-toolchain is empty.");
    Ok(Input {
        tag,
        source,
        run,
        attempt,
        candidate,
        toolchain,
    })
}

// verus-boundary 71d02c69bb96b3c84e655c3cac64d932d59e0137905700e29c2149f10269b594 Runs gh api and decodes its JSON response.
#[cfg(not(verus_keep_ghost))]
pub(super) fn api(run: &mut Run<'_>, path: &str, args: &[&str]) -> Result<Value> {
    let raw = checked(
        run,
        Command::new("gh")
            .arg("api")
            .arg(format!("repos/{REPO}/{path}"))
            .args(args),
        b"",
    )?;
    Ok(serde_json::from_slice(&raw)?)
}

// verus-boundary 7c4e8edc332ab9069ca604809cf280c7ffce89c75ebd66d93bd7eac77644b45b Decodes the status and conclusion fields of a GitHub Actions JSON response.
#[cfg(not(verus_keep_ghost))]
fn success(value: &Value) -> bool {
    value["status"] == "completed" && value["conclusion"] == "success"
}

// verus-boundary 8de789bae30ab4311186495c8d5a0ed83fce27d17fed1e9c4a0788e3bf7a654d Fetches independent run and job pages and checks the parsed attempt against the dispatch.
#[cfg(not(verus_keep_ghost))]
pub(super) fn check_run(
    runner: &mut Run<'_>,
    run: u64,
    attempt: u64,
    source: &str,
    build: &Build,
) -> Result<String> {
    let path = format!("actions/runs/{run}/attempts/{attempt}");
    let result = api(runner, &path, &[])?;
    let event = result["event"].as_str().context("missing event")?;
    ensure!(
        admitted_run(
            result["repository"]["full_name"] == REPO
                && result["head_repository"]["full_name"] == REPO,
            result["id"] == run && result["run_attempt"] == attempt,
            result["path"] == ".github/workflows/check.yml"
                && result["head_branch"] == "dev"
                && result["head_sha"] == source,
            matches!(event, "push" | "workflow_dispatch"),
            success(&result),
        ),
        "Independent CI attempt mismatch"
    );
    let pages = api(
        runner,
        &format!("{path}/jobs?per_page=100"),
        &["--paginate", "--slurp"],
    )?;
    let name = format!("Omega check ({event})");
    let mut jobs = Vec::new();
    for page in pages.as_array().context("missing jobs pages")? {
        jobs.extend(
            page["jobs"]
                .as_array()
                .context("missing jobs")?
                .iter()
                .filter(|job| job["name"] == name),
        );
    }
    let job = jobs.first().context("missing Omega job")?;
    let steps = job["steps"].as_array().context("missing job steps")?;
    for required in build.steps {
        let matched: Vec<_> = steps.iter().filter(|s| s["name"] == required).collect();
        ensure!(
            policy::job_accepted(
                jobs.len(),
                job["run_id"] == run && job["run_attempt"] == attempt && job["head_sha"] == source,
                success(job),
                matched.len(),
                matched.first().is_some_and(|s| success(s))
            ),
            "{required} must succeed in run {run}, attempt {attempt}"
        );
    }
    Ok(event.to_owned())
}

// verus-boundary 440f79e3e5e1ffbccf557279ff1188d48357322f6e2bf2d3e950d99918714c4e Reads the run's paginated artifact list and decodes the attempt and ZIP digest from the unique staged name.
#[cfg(not(verus_keep_ghost))]
pub(super) fn cache_artifact<'a>(
    runner: &mut Run<'_>,
    run: u64,
    attempt: u64,
    builds: &[&'a Build],
) -> Result<(&'a Build, String)> {
    let pages = api(
        runner,
        &format!("actions/runs/{run}/artifacts?per_page=100"),
        &["--paginate", "--slurp"],
    )?;
    let mut found = None;
    for page in pages.as_array().context("missing artifact pages")? {
        for item in page["artifacts"].as_array().context("missing artifacts")? {
            let name = item["name"].as_str().context("missing artifact name")?;
            for build in builds {
                if let Some(hash) = name.strip_prefix(&format!("{}{attempt}-", build.prefix)) {
                    ensure!(
                        eligible_artifact(
                            found.is_none(),
                            item["expired"] == false,
                            hash.as_bytes()
                        ),
                        "duplicate, expired or invalid CI build artifact for attempt {attempt}"
                    );
                    found = Some((*build, name.to_owned()));
                }
            }
        }
    }
    found.context("missing CI build artifact")
}

// verus-boundary a97f6e28d1ca8f58be902ce77f6df4865683cd185ef66fe8c3cc6b14aa9b2ae3 Verifies the selected CI run and passes the exact RC artifact name to the download action.
#[cfg(not(verus_keep_ghost))]
pub fn gate(runner: &mut Run<'_>, env: &Env) -> Result<()> {
    let Input {
        run,
        attempt,
        source,
        candidate,
        ..
    } = inputs(runner, env)?;
    check_run(runner, run, attempt, source, &FULL)?;
    if candidate.is_empty() {
        let (_, name) = cache_artifact(runner, run, attempt, &[&FULL])?;
        append(env, "GITHUB_OUTPUT", &format!("cache={name}"))?;
    }
    println!(
        "Verified full Omega check and staging step in run {run}, attempt {attempt}, source {source}."
    );
    Ok(())
}

// verus-boundary 6c862a19f3abcd9bf0509b25ee804233bf670da7f70eb54f42a3613f0955e3f5 Resolves git refs and annotated tags through the GitHub API.
#[cfg(not(verus_keep_ghost))]
pub(super) fn tag_commit(run: &mut Run<'_>, tag: &str) -> Result<Option<String>> {
    let refs = api(run, &format!("git/matching-refs/tags/{tag}"), &[])?;
    let Some(item) = refs
        .as_array()
        .context("missing tag refs")?
        .iter()
        .find(|r| r["ref"] == format!("refs/tags/{tag}"))
    else {
        return Ok(None);
    };
    let mut object = item["object"].clone();
    let mut seen = std::collections::BTreeSet::new();
    loop {
        let sha = object["sha"].as_str().context("missing tag SHA")?;
        ensure!(
            policy::hex(sha.as_bytes(), 40) && seen.insert(sha.to_owned()),
            "invalid tag SHA or tag cycle"
        );
        match object["type"].as_str() {
            Some("commit") => return Ok(Some(sha.into())),
            Some("tag") => object = api(run, &format!("git/tags/{sha}"), &[])?["object"].take(),
            _ => bail!("{tag} does not point to a commit"),
        }
    }
}

// verus-boundary 8d507e67a254c49043fdca8dbcac73564d4926c73abd80e4d47cc6b8705174c8 Streams a regular file into the release SHA-256 digest.
#[cfg(not(verus_keep_ghost))]
pub(super) fn digest(path: &Path) -> Result<String> {
    ensure!(
        path.symlink_metadata()?.is_file(),
        "expected a regular file"
    );
    let mut hash = Sha256::new();
    std::io::copy(&mut fs::File::open(path)?, &mut hash)?;
    Ok(format!("sha256:{:x}", hash.finalize()))
}

// verus-boundary dca58370082153b1698a17831956b1ee49eaf6c5af76596dc690b3a7224f84d4 Decodes the GitHub asset name and digest list, rejecting duplicate fields.
#[cfg(not(verus_keep_ghost))]
fn assets(release: &Value) -> Result<Assets> {
    let mut result = Assets::new();
    for asset in release["assets"].as_array().context("missing assets")? {
        let name = asset["name"].as_str().context("missing asset name")?;
        let digest = asset["digest"].as_str().context("missing asset digest")?;
        ensure!(
            result.insert(name.into(), digest.into()).is_none(),
            "duplicate asset"
        );
    }
    Ok(result)
}

// verus-boundary fbd5c17f97cbf7b764afad046229967983e84bb9021f99e7f2da0577dfa7b927 Checks GitHub tag resolution and remote asset metadata against local digests.
#[cfg(not(verus_keep_ghost))]
fn verify(
    run: &mut Run<'_>,
    release: &Value,
    tag: &str,
    source: &str,
    expected: &Assets,
    preview: bool,
    draft: bool,
) -> Result<()> {
    let commit = tag_commit(run, tag)?;
    let source_ok = if draft {
        release["target_commitish"] == source && commit.as_deref().is_none_or(|s| s == source)
    } else {
        commit.as_deref() == Some(source)
    };
    ensure!(
        asset_identity(
            release["tag_name"] == tag,
            source_ok,
            release["prerelease"] == preview,
            &assets(release)? == expected,
            release["draft"].as_bool().context("missing draft status")?,
            draft
        ),
        "Release {tag} differs from the requested source or assets"
    );
    Ok(())
}

// verus-boundary 017a1d106be35f9d311b0cbb0155627670a5701382aee1e11975cf2098e31019 Reads or downloads the archive and serializes or verifies its pinned manifest.
#[cfg(not(verus_keep_ghost))]
fn prepare(run: &mut Run<'_>, env: &Env, dir: &Path, input: &Input<'_>) -> Result<Assets> {
    let candidate = input.candidate;
    let published = if !candidate.is_empty() {
        let rc = api(run, &format!("releases/tags/{candidate}"), &[])?;
        let files = assets(&rc)?;
        ensure!(
            complete_release(
                files.len(),
                files.contains_key(ARCHIVE),
                files.contains_key(snapshot::ARCHIVE),
                files.contains_key(MANIFEST)
            ),
            "expected Linux arm64 Lake archive, x86_64 CI cache and manifest"
        );
        verify(run, &rc, candidate, input.source, &files, true, false)?;
        fs::create_dir(dir)?;
        show(
            run,
            Command::new("gh")
                .args(["release", "download", candidate, "--repo", REPO, "--dir"])
                .arg(dir),
        )?;
        Some(files)
    } else {
        None
    };
    for entry in fs::read_dir(dir)? {
        let file = entry?.file_name();
        ensure!(
            file == ARCHIVE || file == snapshot::ARCHIVE || file == MANIFEST,
            "unexpected release file {file:?}"
        );
    }
    let hash = digest(&dir.join(ARCHIVE))?;
    let cache = dir.join(snapshot::ARCHIVE);
    let cache_hash = digest(&cache).context("missing or unreadable CI cache")?;
    if published.is_none() {
        let expected = format!(
            "{}{}-{}",
            FULL.prefix,
            input.attempt,
            cache_hash
                .strip_prefix("sha256:")
                .context("invalid CI digest")?
        );
        ensure!(
            required(env, "CI_ARTIFACT")? == expected,
            "CI cache differs from the gated artifact"
        );
    }
    let key = snapshot::verify_origin(&cache, input.source, input.run, input.attempt)?;
    let manifest = json!({"repository":REPO,"source":input.source,"toolchain":input.toolchain,
        "ci_run":input.run,"ci_attempt":input.attempt,"ci_cache_key":key,
        "assets":{(ARCHIVE):hash,(snapshot::ARCHIVE):cache_hash}});
    let path = dir.join(MANIFEST);
    if published.is_none() {
        if let Ok(file) = path.symlink_metadata() {
            ensure!(file.is_file(), "invalid manifest");
        }
        fs::write(&path, serde_json::to_string_pretty(&manifest)? + "\n")?;
    }
    let files = Assets::from([
        (ARCHIVE.into(), hash),
        (snapshot::ARCHIVE.into(), cache_hash),
        (MANIFEST.into(), digest(&path)?),
    ]);
    if let Some(expected) = published {
        ensure!(
            files == expected,
            "Downloaded bytes differ from the published {candidate} digests"
        );
        ensure!(
            serde_json::from_slice::<Value>(&fs::read(&path)?)? == manifest,
            "Source or CI pin differs from {candidate}"
        );
    }
    Ok(files)
}

// verus-boundary c782a8801b675efc61b918ceeb8dd39dfa8cc97a20f7bd94f30f9552534bf35c Creates or resumes a GitHub draft and reads the tag and assets back after publication.
#[cfg(not(verus_keep_ghost))]
pub fn publish(runner: &mut Run<'_>, env: &Env, dir: &Path) -> Result<()> {
    let input = inputs(runner, env)?;
    let Input {
        tag,
        source,
        run,
        attempt,
        candidate,
        ref toolchain,
    } = input;
    let preview = candidate.is_empty();
    ensure!(
        tag_commit(runner, tag)?
            .as_deref()
            .is_none_or(|s| s == source),
        "{tag} already points to another commit"
    );
    let files = prepare(runner, env, dir, &input)?;
    let pages = api(runner, "releases?per_page=100", &["--paginate", "--slurp"])?;
    let mut releases = vec![];
    for page in pages.as_array().context("missing release pages")? {
        releases.extend(
            page.as_array()
                .context("missing releases")?
                .iter()
                .filter(|r| r["tag_name"] == tag),
        );
    }
    ensure!(releases.len() <= 1, "Multiple releases found for {tag}");
    let release = if let Some(existing) = releases.first() {
        if existing["draft"] == false {
            verify(runner, existing, tag, source, &files, preview, false)?;
            println!("Verified existing release {}", existing["html_url"]);
            return Ok(());
        }
        (*existing).clone()
    } else {
        let body = format!(
            "Source commit: {source}\nCI attempt: https://github.com/{REPO}/actions/runs/{run}/attempts/{attempt}\nLean toolchain: {toolchain}\n\nSee {MANIFEST} for archive SHA-256 digests."
        );
        api(
            runner,
            "releases",
            &[
                "--method",
                "POST",
                "-f",
                &format!("tag_name={tag}"),
                "-f",
                &format!("target_commitish={source}"),
                "-f",
                &format!("name={tag}"),
                "-f",
                &format!("body={body}"),
                "-F",
                "draft=true",
                "-F",
                &format!("prerelease={preview}"),
            ],
        )?
    };
    ensure!(
        release["draft"] == true
            && release["tag_name"] == tag
            && release["target_commitish"] == source
            && release["prerelease"] == preview,
        "draft differs"
    );
    let endpoint = format!(
        "releases/{}",
        release["id"].as_u64().context("missing draft ID")?
    );
    let existing = assets(&release)?;
    ensure!(
        existing
            .iter()
            .all(|(name, digest)| files.get(name) == Some(digest)),
        "draft contains unexpected assets or different bytes"
    );
    if existing.len() != files.len() {
        let missing = files
            .keys()
            .filter(|name| !existing.contains_key(*name))
            .map(|name| dir.join(name));
        show(
            runner,
            Command::new("gh")
                .args(["release", "upload", tag, "--repo", REPO])
                .args(missing),
        )?;
    }
    let draft = api(runner, &endpoint, &[])?;
    verify(runner, &draft, tag, source, &files, preview, true)?;
    api(
        runner,
        &endpoint,
        &["--method", "PATCH", "-F", "draft=false"],
    )?;
    let published = api(runner, &endpoint, &[])?;
    verify(runner, &published, tag, source, &files, preview, false)?;
    println!("Verified release {}", published["html_url"]);
    Ok(())
}
