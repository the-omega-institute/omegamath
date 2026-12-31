#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn integration(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() >= 12
        && bytes@[0] == b'i' && bytes@[1] == b'n' && bytes@[2] == b't' && bytes@[3] == b'e'
        && bytes@[4] == b'g' && bytes@[5] == b'r' && bytes@[6] == b'a' && bytes@[7] == b't'
        && bytes@[8] == b'i' && bytes@[9] == b'o' && bytes@[10] == b'n'
        && (bytes@[11] == b'-' || bytes@[11] == b'/')),
{
    if bytes.len() < 12 { return false; }
    bytes[0] == b'i' && bytes[1] == b'n' && bytes[2] == b't' && bytes[3] == b'e'
        && bytes[4] == b'g' && bytes[5] == b'r' && bytes[6] == b'a' && bytes[7] == b't'
        && bytes[8] == b'i' && bytes[9] == b'o' && bytes[10] == b'n'
        && (bytes[11] == b'-' || bytes[11] == b'/')
}

pub fn upload_allowed(push: bool, protected: bool, branch: bool, dev: bool,
                      integration: bool) -> (allowed: bool)
    ensures allowed == (push && protected && branch && (dev || integration)),
{
    push && protected && branch && (dev || integration)
}

pub fn fits(used: u64, size: u64, max_item: u64, total: u64) -> (ok: bool)
    ensures ok == (size > 0 && size <= max_item && used as int + size as int <= total as int),
{
    size > 0 && size <= max_item && used <= total && size <= total - used
}

fn artifact_candidate(
    named: bool, current: bool, repo: bool, head_repo: bool, branch: bool,
    sha: bool, digest: bool, transferred: u64, size: u64, item: u64, total: u64,
) -> (eligible: bool)
    ensures eligible == (named && current && repo && head_repo && branch && sha && digest
        && size > 0 && size <= item && transferred as int + size as int <= total as int),
{
    named && current && repo && head_repo && branch && sha && digest
        && fits(transferred, size, item, total)
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeSet,
    io::{Cursor, Read},
    time::{Duration, Instant},
};
#[cfg(not(verus_keep_ghost))]
use zip::{CompressionMethod, ZipArchive};

#[cfg(not(verus_keep_ghost))]
pub const JOB: &str = "Omega check (push)";
#[cfg(not(verus_keep_ghost))]
const NAME: &str = "omega-audit-results-v1";
#[cfg(not(verus_keep_ghost))]
const MIB: u64 = 1024 * 1024;
#[cfg(not(verus_keep_ghost))]
const RECORD_BYTES: u64 = 32 * MIB;
#[cfg(not(verus_keep_ghost))]
const ARCHIVE_BYTES: u64 = 64 * MIB;
#[cfg(not(verus_keep_ghost))]
const RESTORE_BYTES: u64 = 128 * MIB;
#[cfg(not(verus_keep_ghost))]
const MAX_RECORDS: usize = 2048;
#[cfg(not(verus_keep_ghost))]
const MAX_BATCHES: usize = 12;

// verus-boundary 9c71c62ec0f80816ec2906268ab830582512bbc647fc613596bb6f876b7eced2 Stages fresh records with filesystem hard links and serializes push provenance.
#[cfg(not(verus_keep_ghost))]
pub fn prepare(env: &Env) -> Result<()> {
    let branch = required(env, "GITHUB_REF_NAME")?;
    if !upload_allowed(
        required(env, "GITHUB_EVENT_NAME")? == "push",
        required(env, "GITHUB_REF_PROTECTED")? == "true",
        required(env, "GITHUB_REF_TYPE")? == "branch",
        branch == "dev",
        integration(branch.as_bytes()),
    ) {
        return Ok(());
    }
    let dir = Path::new(required(env, "OMEGA_AUDIT_CACHE")?);
    let produced = dir.join("produced");
    if !produced.is_dir() {
        return Ok(());
    }
    let mut sources = vec![];
    let mut total = 0;
    for entry in fs::read_dir(produced)? {
        let entry = entry?;
        let info = entry.metadata()?;
        ensure!(
            entry
                .file_name()
                .to_str()
                .is_some_and(|s| policy::record(s.as_bytes()))
                && info.is_file()
                && fits(total, info.len(), RECORD_BYTES, RESTORE_BYTES)
                && sources.len() < MAX_RECORDS,
            "invalid produced Omega record or batch exceeds capacity"
        );
        total += info.len();
        sources.push(entry);
    }
    if sources.is_empty() {
        return Ok(());
    }
    let stage = tempfile::Builder::new().prefix("upload-").tempdir_in(dir)?;
    for source in sources {
        fs::hard_link(source.path(), stage.path().join(source.file_name()))?;
    }
    let producer = json!({
        "repository_id":required(env,"GITHUB_REPOSITORY_ID")?.parse::<u64>()?,
        "run_id":required(env,"GITHUB_RUN_ID")?.parse::<u64>()?,
        "attempt":required(env,"GITHUB_RUN_ATTEMPT")?.parse::<u64>()?,
        "sha":required(env,"GITHUB_SHA")?, "branch":branch
    });
    fs::write(
        stage.path().join("producer.json"),
        serde_json::to_vec(&producer)?,
    )?;
    append(
        env,
        "GITHUB_OUTPUT",
        &format!("path={}", stage.path().display()),
    )?;
    let _ = stage.keep();
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
struct GitHub<'a> {
    url: String,
    repo: u64,
    token: &'a str,
    deadline: Instant,
    tips: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
impl GitHub<'_> {
    // verus-boundary 34e8f67b15035ec17fdc38612a564901fbfa57363f0f5021c30ee9bc353e1877 Passes the GitHub credential through curl stdin with deadline and size limits.
    fn read(&self, run: &mut Run<'_>, path: &str, limit: u64) -> Result<Vec<u8>> {
        let remaining = self.deadline.saturating_duration_since(Instant::now());
        ensure!(!remaining.is_zero(), "Omega artifact lookup time expired");
        let timeout = remaining.min(Duration::from_secs(15)).as_secs_f64();
        // Keep credentials out of argv. curl strips Authorization on cross-host redirects.
        let data = checked(
            run,
            Command::new("curl").args([
                "-q",
                "-fsSL",
                "--proto",
                "=https",
                "--max-time",
                &timeout.to_string(),
                "--max-filesize",
                &limit.to_string(),
                "-H",
                "Accept: application/vnd.github+json",
                "-H",
                "X-GitHub-Api-Version: 2022-11-28",
                "-H",
                "@-",
                &format!("{}/{path}", self.url),
            ]),
            format!("Authorization: Bearer {}\n", self.token).as_bytes(),
        )?;
        ensure!(
            data.len() as u64 <= limit,
            "GitHub response exceeds capacity"
        );
        Ok(data)
    }

    // verus-boundary 5644ec9830a90a29179ddef5d55fcd8c4715e64b69c11159c4cb2a480b707703 Decodes size-bounded REST responses as JSON.
    fn metadata(&self, run: &mut Run<'_>, path: &str) -> Result<Value> {
        Ok(serde_json::from_slice(&self.read(run, path, 2 * MIB)?)?)
    }

    // verus-boundary 134638ca7c93c1d9d45f1808a27327f8990752fd1b8786a862b7f2841896f86e Queries the protected branch, workflow and job, then checks the downloaded ZIP digest.
    fn download_artifact(
        &mut self,
        run: &mut Run<'_>,
        artifact: &Value,
        upload: &str,
        transferred: &mut u64,
    ) -> Result<(Vec<u8>, Value)> {
        let source = &artifact["workflow_run"];
        let branch = source["head_branch"].as_str().context("missing branch")?;
        let sha = source["head_sha"].as_str().context("missing SHA")?;
        let id = source["id"].as_u64().context("missing run")?;
        if !self.tips.contains_key(branch) {
            let info = self.metadata(
                run,
                &format!(
                    "branches/{}",
                    branch
                        .replace('%', "%25")
                        .replace('/', "%2F")
                        .replace('#', "%23")
                ),
            )?;
            ensure!(
                info["name"] == branch && info["protected"] == true,
                "unprotected branch"
            );
            let tip = info["commit"]["sha"].as_str().context("missing tip")?;
            ensure!(policy::hex(tip.as_bytes(), 40), "invalid tip");
            self.tips.insert(branch.into(), tip.into());
        }
        let tip = &self.tips[branch];
        let result = self.metadata(run, &format!("actions/runs/{id}"))?;
        ensure!(
            result["id"] == id
                && result["repository"]["id"] == self.repo
                && result["head_repository"]["id"] == self.repo
                && result["head_sha"] == sha
                && result["head_branch"] == branch
                && result["event"] == "push"
                && result["path"] == ".github/workflows/check.yml"
                && result["status"] == "completed"
                && result["conclusion"] == "success",
            "ineligible run"
        );
        if tip != sha {
            let status = self.metadata(run, &format!("compare/{sha}...{tip}?per_page=1&page=2"))?;
            ensure!(status["status"] == "ahead", "branch history changed");
        }
        let attempt = result["run_attempt"].as_u64().context("missing attempt")?;
        let page = self.metadata(
            run,
            &format!("actions/runs/{id}/attempts/{attempt}/jobs?per_page=100"),
        )?;
        let mut matches = page["jobs"]
            .as_array()
            .context("missing jobs")?
            .iter()
            .filter(|job| job["name"] == JOB);
        let job = matches.next().context("missing push job")?;
        let mut steps = job["steps"]
            .as_array()
            .context("missing steps")?
            .iter()
            .filter(|step| step["name"] == upload);
        let step = steps.next().context("missing upload")?;
        ensure!(
            policy::job_accepted(
                1 + matches.count(),
                job["run_id"] == id && job["run_attempt"] == attempt && job["head_sha"] == sha,
                job["status"] == "completed" && job["conclusion"] == "success",
                1 + steps.count(),
                step["conclusion"] == "success"
            ),
            "untrusted push job"
        );
        let producer = json!({"repository_id":self.repo,"run_id":id,"attempt":attempt,"sha":sha,"branch":branch});
        let size = artifact["size_in_bytes"].as_u64().context("missing size")?;
        let artifact_id = artifact["id"].as_u64().context("missing artifact id")?;
        *transferred += size;
        let raw = self.read(run, &format!("actions/artifacts/{artifact_id}/zip"), size)?;
        ensure!(
            raw.len() as u64 == size
                && artifact["digest"] == format!("sha256:{:x}", Sha256::digest(&raw)),
            "bad artifact digest or size"
        );
        Ok((raw, producer))
    }
}

// verus-boundary cf9302c35814087f40f10a4e41e10aacf48a68d03d8b1848dcc1c04c9fbf4b78 Decodes ZIP headers and producer JSON before returning verified file bytes.
#[cfg(not(verus_keep_ghost))]
pub(super) fn unpack(
    raw: &[u8],
    producer: &Value,
    bytes: u64,
    records: usize,
) -> Result<BTreeMap<String, Vec<u8>>> {
    let mut zip = ZipArchive::new(Cursor::new(raw))?;
    ensure!(
        !zip.has_duplicate_names() && zip.len() <= records + 1,
        "invalid ZIP member count or duplicate"
    );
    let mut rows = BTreeMap::new();
    let mut manifest = false;
    let mut used = 0;
    for i in 0..zip.len() {
        let entry = zip.by_index(i)?;
        let name = std::str::from_utf8(entry.name_raw())?.to_owned();
        let size = entry.size();
        ensure!(
            matches!(
                entry.unix_mode().unwrap_or_default() & 0o170000,
                0 | 0o100000
            ) && matches!(
                entry.compression(),
                CompressionMethod::Stored | CompressionMethod::Deflated
            ) && !entry.encrypted(),
            "invalid ZIP member"
        );
        let metadata = name == "producer.json";
        if metadata {
            ensure!(!manifest && (1..=1024).contains(&size), "invalid producer");
        } else {
            ensure!(
                policy::record(name.as_bytes())
                    && fits(used, size, RECORD_BYTES, bytes)
                    && rows.len() < records,
                "invalid or oversized record"
            );
            used += size;
        }
        let mut data = Vec::new();
        entry.take(size + 1).read_to_end(&mut data)?;
        ensure!(data.len() as u64 == size, "invalid member size");
        if metadata {
            ensure!(
                &serde_json::from_slice::<Value>(&data)? == producer,
                "producer mismatch"
            );
            manifest = true;
        } else {
            ensure!(rows.insert(name, data).is_none(), "duplicate record");
        }
    }
    ensure!(manifest, "missing producer");
    Ok(rows)
}

// verus-boundary 2daa7d3c555cd618ae71d30a372fbdbd924c8dbca896d5ec29392cea34cc57ec Combines GitHub artifacts in a temporary directory and renames it into place.
#[cfg(not(verus_keep_ghost))]
pub fn restore(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let dir = if let Some(cache) = env.get("OMEGA_AUDIT_CACHE") {
        Path::new(cache).to_owned()
    } else {
        let tmp = tempfile::Builder::new()
            .prefix("omega-audit-")
            .tempdir_in(required(env, "RUNNER_TEMP")?)?;
        append(
            env,
            "GITHUB_ENV",
            &format!("OMEGA_AUDIT_CACHE={}", tmp.path().display()),
        )?;
        tmp.keep()
    };
    let base = env
        .get("GITHUB_BASE_REF")
        .filter(|s| !s.is_empty())
        .or_else(|| env.get("GITHUB_REF_NAME"))
        .context("missing base")?;
    let mut api = GitHub {
        url: format!(
            "{}/repos/{}",
            required(env, "GITHUB_API_URL")?.trim_end_matches('/'),
            required(env, "GITHUB_REPOSITORY")?
        ),
        repo: required(env, "GITHUB_REPOSITORY_ID")?.parse()?,
        token: required(env, "GH_TOKEN")?,
        deadline: Instant::now() + Duration::from_secs(90),
        tips: BTreeMap::new(),
    };
    let listing = api.metadata(run, &format!("actions/artifacts?name={NAME}&per_page=100"))?;
    let tmp = tempfile::tempdir_in(&dir)?;
    let records = tmp.path().join("records");
    fs::create_dir(&records)?;
    let mut digests = BTreeMap::new();
    let mut conflicts = BTreeSet::new();
    let (mut batches, mut transferred, mut staged) = (0, 0, 0);
    for artifact in listing["artifacts"]
        .as_array()
        .context("missing artifacts")?
    {
        if batches == MAX_BATCHES {
            break;
        }
        let source = &artifact["workflow_run"];
        if !artifact_candidate(
            artifact["name"] == NAME,
            artifact["expired"] == false,
            source["repository_id"] == api.repo,
            source["head_repository_id"] == api.repo,
            source["head_branch"] == "dev"
                || (integration(base.as_bytes()) && source["head_branch"] == *base),
            source["head_sha"]
                .as_str()
                .is_some_and(|s| policy::hex(s.as_bytes(), 40)),
            artifact["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .is_some_and(|s| policy::hex(s.as_bytes(), 64)),
            transferred,
            artifact["size_in_bytes"].as_u64().unwrap_or_default(),
            ARCHIVE_BYTES,
            RESTORE_BYTES,
        ) {
            continue;
        }
        batches += 1;
        let rows = match api
            .download_artifact(
                run,
                artifact,
                "Upload fresh Omega audit records",
                &mut transferred,
            )
            .and_then(|(raw, producer)| {
                unpack(
                    &raw,
                    &producer,
                    RESTORE_BYTES - staged,
                    MAX_RECORDS - digests.len(),
                )
            }) {
            Ok(rows) => rows,
            Err(error) => {
                eprintln!("Skipped Omega artifact {}: {error}", artifact["id"]);
                continue;
            }
        };
        for (name, data) in rows {
            if conflicts.contains(&name) {
                continue;
            }
            let path = records.join(&name);
            let digest = Sha256::digest(&data);
            match digests.get(&name) {
                Some(old) if old != &digest => {
                    staged -= path.metadata()?.len();
                    fs::remove_file(&path)?;
                    digests.remove(&name);
                    conflicts.insert(name);
                }
                Some(_) => (),
                None => {
                    fs::write(&path, &data)?;
                    staged += data.len() as u64;
                    digests.insert(name, digest);
                }
            }
        }
    }
    fs::rename(records, dir.join("restored"))?;
    println!(
        "Omega audit restore: {} records, {} conflicting keys, {transferred} bytes",
        digests.len(),
        conflicts.len()
    );
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
const AUDITOR: &str = "omegaAudit:exe";
#[cfg(not(verus_keep_ghost))]
const AUDITOR_MODULE: &str = "OmegaChecks.Audit";
#[cfg(not(verus_keep_ghost))]
const NATIVE_BYTES: u64 = 128 * MIB;
#[cfg(not(verus_keep_ghost))]
const NATIVE_UPLOAD: &str = "Upload the Omega root auditor cache";

// verus-boundary cab7784b3b30b610768ee0dc43ace461b157a59586b79dd472c410c95f6181eb Observes shared compiler identity and local Lake descriptor, toolchain and runner inputs.
#[cfg(not(verus_keep_ghost))]
fn native_key(run: &mut Run<'_>, env: &Env, root: &Path) -> Result<String> {
    let publisher = required(env, "OMEGA_NATIVE_PUBLISHER")?;
    let graph: Value = serde_json::from_slice(&checked(
        run,
        Command::new(publisher)
            .current_dir(root)
            .env_remove("GH_TOKEN")
            .args(["compiler-source-keys", AUDITOR_MODULE]),
        b"",
    )?)?;
    let module = graph["targets"][AUDITOR_MODULE]["key"]
        .as_str()
        .filter(|key| policy::hex(key.as_bytes(), 64))
        .context("missing auditor compiler key")?;
    let descriptors: Vec<String> = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
        .iter()
        .map(|file| Ok(format!("{:x}", Sha256::digest(fs::read(root.join(file))?))))
        .collect::<Result<_>>()?;
    let native = json!({
        "facet": AUDITOR,
        "module": module,
        "descriptors": descriptors,
        "platform": [required(env, "RUNNER_OS")?, required(env, "RUNNER_ARCH")?,
                     required(env, "ImageOS")?, required(env, "ImageVersion")?],
    });
    Ok(format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&native)?)
    ))
}

// verus-boundary 9fac446145545d422223483ebd078e176946aeb86be43437db1ea3fec1192c24 Decodes the exact protected producer wrapper and copies the selected regular ZIP members into a private bundle path.
#[cfg(not(verus_keep_ghost))]
fn native_bundle(raw: &[u8], expected_producer: &Value, bundle: &Path) -> Result<(String, Value)> {
    let mut zip = ZipArchive::new(Cursor::new(raw))?;
    ensure!(
        !zip.has_duplicate_names() && zip.len() == 3,
        "invalid native cache ZIP inventory"
    );
    let mut receipt = None;
    fs::create_dir(bundle)?;
    for (name, max) in [
        ("producer.json", 1024),
        ("receipt.json", 2 * MIB),
        ("payload.tar.gz", NATIVE_BYTES),
    ] {
        let entry = zip.by_name(name)?;
        let size = entry.size();
        ensure!(
            fits(0, size, max, max)
                && matches!(
                    entry.unix_mode().unwrap_or_default() & 0o170000,
                    0 | 0o100000
                )
                && matches!(
                    entry.compression(),
                    CompressionMethod::Stored | CompressionMethod::Deflated
                )
                && !entry.encrypted(),
            "invalid native cache member {name}"
        );
        let mut data = entry.take(size + 1);
        if name == "payload.tar.gz" {
            let copied = std::io::copy(&mut data, &mut fs::File::create_new(bundle.join(name))?)?;
            ensure!(copied == size, "incomplete native cache payload");
        } else {
            let mut bytes = Vec::new();
            data.read_to_end(&mut bytes)?;
            ensure!(
                bytes.len() as u64 == size,
                "incomplete native cache metadata"
            );
            let value: Value = serde_json::from_slice(&bytes)?;
            if name == "producer.json" {
                ensure!(
                    &value == expected_producer,
                    "native cache producer mismatch"
                );
            } else {
                fs::write(bundle.join(name), &bytes)?;
                receipt = Some((format!("{:x}", Sha256::digest(bytes)), value));
            }
        }
    }
    receipt.context("missing native cache receipt")
}

// verus-boundary 23bfa40f43ad207680e440145fbb1d00287461c061948783d5d9ed5c4dbe3d25 Creates an empty private Lake workspace and checks the authenticated generated bundle through the shared facet reader.
#[cfg(not(verus_keep_ghost))]
fn replay_native(
    run: &mut Run<'_>,
    env: &Env,
    root: &Path,
    artifact: &(Vec<u8>, Value),
    key: &str,
) -> Result<()> {
    let (raw, producer) = artifact;
    let work = tempfile::tempdir_in(required(env, "RUNNER_TEMP")?)?;
    let bundle = work.path().join("bundle");
    let (digest, receipt) = native_bundle(raw, producer, &bundle)?;
    let request = work.path().join("request.json");
    fs::write(
        &request,
        serde_json::to_vec(&json!({
            "source": producer["sha"],
            "input_sha256": key,
            "files": receipt["request"]["files"],
        }))?,
    )?;
    let consumer = work.path().join("consumer");
    build::copy_package(run, root, &consumer)?;
    let publisher = required(env, "OMEGA_NATIVE_PUBLISHER")?;
    let lake_cache = work.path().join("lake-cache");
    show(
        run,
        Command::new(publisher)
            .current_dir(consumer)
            .env_remove("GH_TOKEN")
            .arg("restore-generated-product")
            .arg(&request)
            .arg(&bundle)
            .arg(digest)
            .arg(work.path().join("verified"))
            .arg("--")
            .arg(std::env::current_exe()?)
            .args(["accept-native", publisher])
            .arg(&lake_cache),
    )?;
    append(
        env,
        "GITHUB_ENV",
        &format!("OMEGA_ROOT_NATIVE_CACHE={}", lake_cache.display()),
    )?;
    let _ = work.keep();
    Ok(())
}

// verus-boundary c6bcfdb2be7d4e6b6b894650995780fdf6072fb86d4ed5b60709310f63e7b041 Looks up an exact root auditor key in authenticated protected push artifacts and records a hit after Lake replay.
#[cfg(not(verus_keep_ghost))]
pub fn restore_native(run: &mut Run<'_>, env: &Env, root: &Path) -> Result<()> {
    let key = native_key(run, env, root)?;
    let name = format!("omega-root-auditor-v1-{key}");
    let mut api = GitHub {
        url: format!(
            "{}/repos/{}",
            required(env, "GITHUB_API_URL")?.trim_end_matches('/'),
            required(env, "GITHUB_REPOSITORY")?,
        ),
        repo: required(env, "GITHUB_REPOSITORY_ID")?.parse()?,
        token: required(env, "GH_TOKEN")?,
        deadline: Instant::now() + Duration::from_secs(90),
        tips: BTreeMap::new(),
    };
    let listing = api.metadata(run, &format!("actions/artifacts?name={name}&per_page=10"))?;
    let mut transferred = 0;
    for artifact in listing["artifacts"]
        .as_array()
        .context("missing native cache artifacts")?
    {
        let source = &artifact["workflow_run"];
        if !artifact_candidate(
            artifact["name"] == name,
            artifact["expired"] == false,
            source["repository_id"] == api.repo,
            source["head_repository_id"] == api.repo,
            source["head_branch"] == "dev",
            source["head_sha"]
                .as_str()
                .is_some_and(|s| policy::hex(s.as_bytes(), 40)),
            artifact["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .is_some_and(|s| policy::hex(s.as_bytes(), 64)),
            transferred,
            artifact["size_in_bytes"].as_u64().unwrap_or_default(),
            NATIVE_BYTES,
            NATIVE_BYTES,
        ) {
            continue;
        }
        match api
            .download_artifact(run, artifact, NATIVE_UPLOAD, &mut transferred)
            .and_then(|uploaded| replay_native(run, env, root, &uploaded, &key))
        {
            Ok(()) => {
                println!("Omega root auditor cache: restored {key} ({transferred} bytes)");
                return append(env, "GITHUB_OUTPUT", "hit=true");
            }
            Err(error) => eprintln!(
                "Skipped Omega root auditor artifact {}: {error:#}",
                artifact["id"]
            ),
        }
    }
    println!("Omega root auditor cache: miss {key} ({transferred} bytes)");
    Ok(())
}

// verus-boundary dc4e2a63a056343e3c2689be9164aae7da39ff2b272e530bd84d823f999fbdc4 Stages the auditor using Lake and prepares the shared exact compiler bundle from a protected producer.
#[cfg(not(verus_keep_ghost))]
pub fn stage_native(run: &mut Run<'_>, env: &Env, root: &Path) -> Result<()> {
    if !upload_allowed(
        required(env, "GITHUB_EVENT_NAME")? == "push",
        required(env, "GITHUB_REF_PROTECTED")? == "true",
        required(env, "GITHUB_REF_TYPE")? == "branch",
        required(env, "GITHUB_REF_NAME")? == "dev",
        false,
    ) {
        return Ok(());
    }
    let key = native_key(run, env, root)?;
    let work = tempfile::tempdir_in(required(env, "RUNNER_TEMP")?)?;
    let publisher = required(env, "OMEGA_NATIVE_PUBLISHER")?;
    let facets = work.path().join("facets");
    let bundle = work.path().join("bundle");
    let lake_cache = work.path().join("lake-cache");
    show(
        run,
        Command::new(publisher)
            .current_dir(root)
            .args(["compiler-artifact-facets", "stage", "omegamath"])
            .arg(&lake_cache)
            .arg(&facets)
            .arg(AUDITOR),
    )?;
    let files = fs::read_dir(&facets)?
        .map(|entry| {
            Ok(entry?
                .file_name()
                .into_string()
                .map_err(|_| anyhow::anyhow!("non-UTF8 native artifact"))?)
        })
        .collect::<Result<BTreeSet<_>>>()?;
    let producer = json!({
        "repository_id": required(env, "GITHUB_REPOSITORY_ID")?.parse::<u64>()?,
        "run_id": required(env, "GITHUB_RUN_ID")?.parse::<u64>()?,
        "attempt": required(env, "GITHUB_RUN_ATTEMPT")?.parse::<u64>()?,
        "sha": oid(required(env, "GITHUB_SHA")?)?,
        "branch": "dev",
    });
    let request = work.path().join("request.json");
    fs::write(
        &request,
        serde_json::to_vec(&json!({
            "source": producer["sha"], "input_sha256": key, "files": files,
        }))?,
    )?;
    show(
        run,
        Command::new(publisher)
            .args(["stage-generated-product"])
            .arg(&request)
            .arg(&facets)
            .arg(&bundle),
    )?;
    fs::write(bundle.join("producer.json"), serde_json::to_vec(&producer)?)?;
    append(
        env,
        "GITHUB_OUTPUT",
        &format!("name=omega-root-auditor-v1-{key}"),
    )?;
    append(env, "GITHUB_OUTPUT", &format!("path={}", bundle.display()))?;
    append(
        env,
        "GITHUB_ENV",
        &format!("OMEGA_ROOT_NATIVE_CACHE={}", lake_cache.display()),
    )?;
    let _ = work.keep();
    Ok(())
}

// verus-boundary 6c16f1c177f7aa26ed0e3564f6fba25a7366c9131d417cbc7fca82d6cdc558c3 Passes the exact facet and independently checked bundle location to Lake with the reader's private cache.
#[cfg(not(verus_keep_ghost))]
pub fn accept_native(run: &mut Run<'_>, tool: &str, cache: &str, staged: &str) -> Result<()> {
    show(
        run,
        Command::new(tool).args([
            "compiler-artifact-facets",
            "restore",
            "omegamath",
            cache,
            staged,
            AUDITOR,
        ]),
    )
}
