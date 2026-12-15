use super::*;

pub const REPO: &str = "the-omega-institute/omegamath";
pub const ARCHIVE: &str = "omegamath-aarch64-unknown-linux-gnu.tar.gz";
pub const MANIFEST: &str = "omegamath-release.json";

struct Input<'a> {
    tag: &'a str,
    source: &'a str,
    run: u64,
    attempt: u64,
    candidate: &'a str,
    toolchain: String,
}

type Assets = BTreeMap<String, String>;

// verus-boundary 7316deb172db019f867e2690f49ba447f0592d334537e0edb8018ebdd9190bcf Reads dispatch inputs, the source commit and pinned Lake metadata through Git.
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
        policy::allowed_dispatch(
            !candidate.is_empty(),
            reference == "refs/heads/dev",
            reference == format!("refs/tags/{candidate}"),
            head == source
        ),
        "Dispatch the RC from dev or promote from the selected RC tag at the verified source."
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
    let preview = |s: &str| {
        s.strip_prefix(&format!("{stable}-rc.")).is_some_and(|n| {
            !n.is_empty() && !n.starts_with('0') && n.bytes().all(|c| c.is_ascii_digit())
        })
    };
    ensure!(
        if candidate.is_empty() {
            preview(tag)
        } else {
            tag == stable && preview(candidate)
        },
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

// verus-boundary 4ee36819f465056b7b124b12f53293d0cb5ac6efae46eead1c102316001fc941 Runs gh api and decodes its JSON response.
fn api(run: &mut Run<'_>, path: &str, args: &[&str]) -> Result<Value> {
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

// verus-boundary fe8db96805839050916e7fa86ae70eb5c4cfef1ca557e903236b37743dae1535 Decodes the status and conclusion fields of a GitHub Actions JSON response.
fn success(value: &Value) -> bool {
    value["status"] == "completed" && value["conclusion"] == "success"
}

// verus-boundary 3826276b8d5d4ab2faa60fdd5d2ccca727522576f571af67d1268e9de460c370 Fetches independent run and job pages and checks the parsed attempt against the dispatch.
pub fn gate(runner: &mut Run<'_>, env: &Env) -> Result<()> {
    let Input {
        run,
        attempt,
        source,
        ..
    } = inputs(runner, env)?;
    let path = format!("actions/runs/{run}/attempts/{attempt}");
    let result = api(runner, &path, &[])?;
    let event = result["event"].as_str().context("missing event")?;
    ensure!(
        result["id"] == run
            && result["run_attempt"] == attempt
            && result["path"] == ".github/workflows/check.yml"
            && result["head_branch"] == "dev"
            && result["head_sha"] == source
            && success(&result)
            && matches!(event, "push" | "workflow_dispatch"),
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
    let job = jobs.first().context("missing full Omega job")?;
    let steps: Vec<_> = job["steps"]
        .as_array()
        .context("missing job steps")?
        .iter()
        .filter(|s| s["name"] == "Run full Omega check")
        .collect();
    ensure!(
        policy::job_accepted(
            jobs.len(),
            job["run_id"] == run && job["run_attempt"] == attempt && job["head_sha"] == source,
            success(job),
            steps.len(),
            steps.first().is_some_and(|s| success(s))
        ),
        "Run full Omega check must succeed in run {run}, attempt {attempt}"
    );
    println!("Verified full Omega check in run {run}, attempt {attempt}, source {source}.");
    Ok(())
}

// verus-boundary caf90ac174355c67c87d9d645995d12267001765f10c348b45bc69671d874416 Resolves git refs and annotated tags through the GitHub API.
fn tag_commit(run: &mut Run<'_>, tag: &str) -> Result<Option<String>> {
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

// verus-boundary a840522f9fd645ef707b344d5da3fa39a803eb4018379838cb7bcbef0c405d4f Streams a regular file into the release SHA-256 digest.
fn digest(path: &Path) -> Result<String> {
    ensure!(
        path.symlink_metadata()?.is_file(),
        "expected a regular file"
    );
    let mut hash = Sha256::new();
    std::io::copy(&mut fs::File::open(path)?, &mut hash)?;
    Ok(format!("sha256:{:x}", hash.finalize()))
}

// verus-boundary 7144b27c4e36f029a8ef1450f6350843782c239da5ca166747fa1ee93496a32b Decodes the GitHub asset name and digest list, rejecting duplicate fields.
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

// verus-boundary 24e62e48d6ef441677661afb4497056b1475e670e318e1ec8ae9c6ee41372f95 Checks GitHub tag resolution and remote asset metadata against local digests.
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
        policy::asset_identity(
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

// verus-boundary f60521ecfb63301435b740f72c95a7377684afae1612cd40ddc6119b8f43c9c3 Reads or downloads the archive and serializes or verifies its pinned manifest.
fn prepare(run: &mut Run<'_>, dir: &Path, input: &Input<'_>) -> Result<Assets> {
    let candidate = input.candidate;
    let published = if !candidate.is_empty() {
        let rc = api(run, &format!("releases/tags/{candidate}"), &[])?;
        let files = assets(&rc)?;
        ensure!(
            files.len() == 2 && files.contains_key(MANIFEST) && files.contains_key(ARCHIVE),
            "expected Linux arm64 archive and manifest"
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
            file == ARCHIVE || file == MANIFEST,
            "Expected Linux arm64 archive and manifest only"
        );
    }
    let hash = digest(&dir.join(ARCHIVE))?;
    let manifest = json!({"repository":REPO,"source":input.source,"toolchain":input.toolchain,
        "ci_run":input.run,"ci_attempt":input.attempt,"assets":{(ARCHIVE):hash}});
    let path = dir.join(MANIFEST);
    if published.is_none() {
        if let Ok(file) = path.symlink_metadata() {
            ensure!(file.is_file(), "invalid manifest");
        }
        fs::write(&path, serde_json::to_string_pretty(&manifest)? + "\n")?;
    }
    let files = Assets::from([(ARCHIVE.into(), hash), (MANIFEST.into(), digest(&path)?)]);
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

// verus-boundary 50126693b63f64670a145b91e8d2ddf28d7e0831e905f39a5b1d064c9a8eda52 Creates or resumes a GitHub draft and reads the tag and assets back after publication.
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
    let files = prepare(runner, dir, &input)?;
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
