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

    // verus-boundary 228b50e28fa591d3278a94575d78ff39d328c8a3eb26a50353ec68daff45b3b1 Queries the protected branch, workflow and job, then checks the downloaded ZIP digest.
    fn batch(
        &mut self,
        run: &mut Run<'_>,
        artifact: &Value,
        transferred: &mut u64,
        bytes: u64,
        records: usize,
    ) -> Result<BTreeMap<String, Vec<u8>>> {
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
            .filter(|step| step["name"] == "Upload fresh Omega audit records");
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
        unpack(&raw, &producer, bytes, records)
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

// verus-boundary 42976276f9aa28f1be2a2ffe75ceb3ec01b86a7eb6e857ac166992b9a267ec2e Combines GitHub artifacts in a temporary directory and renames it into place.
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
        if artifact["name"] != NAME
            || artifact["expired"] != false
            || source["repository_id"] != api.repo
            || source["head_repository_id"] != api.repo
            || !(source["head_branch"] == "dev"
                || (integration(base.as_bytes()) && source["head_branch"] == *base))
            || !source["head_sha"]
                .as_str()
                .is_some_and(|s| policy::hex(s.as_bytes(), 40))
            || !artifact["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .is_some_and(|s| policy::hex(s.as_bytes(), 64))
            || !fits(
                transferred,
                artifact["size_in_bytes"].as_u64().unwrap_or_default(),
                ARCHIVE_BYTES,
                RESTORE_BYTES,
            )
        {
            continue;
        }
        batches += 1;
        let rows = match api.batch(
            run,
            artifact,
            &mut transferred,
            RESTORE_BYTES - staged,
            MAX_RECORDS - digests.len(),
        ) {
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
