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

fn has_comparison_hosted(comparison: bool, count: usize, directory: bool) -> (hosted: bool)
    ensures hosted == (comparison && (count == 5 || (count == 6 && directory))),
{
    comparison && (count == 5 || (count == 6 && directory))
}

fn strict_product_entry(name: &str) -> (known: bool)
    ensures known == (name@ == "producer.json"@ || name@ == "receipt.json"@
        || name@ == "payload.tar.gz"@ || name@ == "hosted/"@
        || name@ == "hosted/receipt.json"@ || name@ == "hosted/payload.tar.gz"@),
{
    name == "producer.json" || name == "receipt.json" || name == "payload.tar.gz"
        || name == "hosted/" || name == "hosted/receipt.json" || name == "hosted/payload.tar.gz"
}

const COMPARISON_UPLOAD: &str = "Upload the Omega comparison compiler cache";
const STRICT_UPLOAD: &str = "Upload the Omega strict compiler cache";
const STRICT_ISOLATED_UPLOAD: &str = "Upload the Omega isolated Strict compiler cache";
const INITPORT_UPLOAD: &str = "Upload the Omega InitPort compiler cache";
const COMMON_UPLOAD: &str = "Upload the Omega Portable Common compiler cache";
const COMPARISON_PLANNER_UPLOAD: &str = "Upload the Omega comparison planner cache";
const COMPARISON_AUDITOR_UPLOAD: &str = "Upload the Omega comparison auditor cache";
const COMPARISON_MODULES_UPLOAD: &str = "Upload the Omega default comparison modules cache";
const PORTABLE_STRICT_UPLOAD: &str = "Upload the Omega Portable Strict compiler cache";

const PRODUCT_MIB: u64 = 1024 * 1024;
const STANDARD_PRODUCT_BYTES: u64 = 128 * PRODUCT_MIB;
const INITPORT_PRODUCT_BYTES: u64 = 384 * PRODUCT_MIB;
const HOSTED_PRODUCT_BYTES: u64 = 2 * PRODUCT_MIB;
const PRODUCT_RECEIPT_BYTES: u64 = 2 * PRODUCT_MIB;
const CURL_DIAGNOSTIC_BYTES: usize = 1024;

fn curl_diagnostic_bytes(bytes: usize) -> (retained: usize)
    ensures retained == if bytes > CURL_DIAGNOSTIC_BYTES { CURL_DIAGNOSTIC_BYTES } else { bytes },
{
    if bytes > CURL_DIAGNOSTIC_BYTES { CURL_DIAGNOSTIC_BYTES } else { bytes }
}

fn product_bytes(profile: &str) -> (limit: u64)
    ensures limit == if profile@ == "initport"@ { INITPORT_PRODUCT_BYTES }
        else { STANDARD_PRODUCT_BYTES },
{
    if profile == "initport" { INITPORT_PRODUCT_BYTES } else { STANDARD_PRODUCT_BYTES }
}

fn transfer_timeout(bytes: u64) -> (seconds: u64)
    ensures seconds == if bytes > STANDARD_PRODUCT_BYTES + 5 * PRODUCT_MIB { 50u64 } else { 15u64 },
{
    if bytes > STANDARD_PRODUCT_BYTES + 5 * PRODUCT_MIB { 50 } else { 15 }
}

#[derive(Clone, Copy)]
pub struct RootFacet {
    name: &'static str,
    module: &'static str,
    executable: &'static str,
    facet: &'static str,
    upload: &'static str,
    cache_variable: &'static str,
}

const ROOT_AUDITOR: RootFacet = RootFacet {
    name: "auditor", module: "OmegaChecks.Audit", facet: "omegaAudit:exe",
    executable: "omegaAudit",
    upload: "Upload the Omega root auditor cache",
    cache_variable: "OMEGA_ROOT_AUDITOR_CACHE",
};
const ROOT_PLANNER: RootFacet = RootFacet {
    name: "planner", module: "OmegaBuild.Plan", facet: "omegaBackendPlan:exe",
    executable: "omegaBackendPlan",
    upload: "Upload the Omega root planner cache",
    cache_variable: "OMEGA_ROOT_PLANNER_CACHE",
};

fn root_facet(name: &str) -> (profile: Option<RootFacet>)
    ensures
        profile == (if name@ == "auditor"@ { Some(ROOT_AUDITOR) }
            else if name@ == "planner"@ { Some(ROOT_PLANNER) }
            else { None }),
{
    if name == "auditor" { Some(ROOT_AUDITOR) }
    else if name == "planner" { Some(ROOT_PLANNER) }
    else { None }
}

fn native_is_current(status: Option<i32>) -> (current: bool)
    ensures current == (status == Some(0)),
{
    status == Some(0)
}

fn product_upload(profile: &str) -> (upload: Option<&'static str>)
    ensures
        upload == (if profile@ == "comparison"@ { Some(COMPARISON_UPLOAD) }
            else if profile@ == "strict"@ { Some(STRICT_UPLOAD) }
            else if profile@ == "strict-isolated"@ { Some(STRICT_ISOLATED_UPLOAD) }
            else if profile@ == "initport"@ { Some(INITPORT_UPLOAD) }
            else if profile@ == "portable-common"@ { Some(COMMON_UPLOAD) }
            else if profile@ == "portable-strict"@ { Some(PORTABLE_STRICT_UPLOAD) }
            else if profile@ == "comparison-planner"@ { Some(COMPARISON_PLANNER_UPLOAD) }
            else if profile@ == "comparison-auditor"@ { Some(COMPARISON_AUDITOR_UPLOAD) }
            else if profile@ == "comparison-modules"@ { Some(COMPARISON_MODULES_UPLOAD) }
            else { None }),
{
    if profile == "comparison" { Some(COMPARISON_UPLOAD) }
    else if profile == "strict" { Some(STRICT_UPLOAD) }
    else if profile == "strict-isolated" { Some(STRICT_ISOLATED_UPLOAD) }
    else if profile == "initport" { Some(INITPORT_UPLOAD) }
    else if profile == "portable-common" { Some(COMMON_UPLOAD) }
    else if profile == "portable-strict" { Some(PORTABLE_STRICT_UPLOAD) }
    else if profile == "comparison-planner" { Some(COMPARISON_PLANNER_UPLOAD) }
    else if profile == "comparison-auditor" { Some(COMPARISON_AUDITOR_UPLOAD) }
    else if profile == "comparison-modules" { Some(COMPARISON_MODULES_UPLOAD) }
    else { None }
}

fn artifact_candidate(
    named: bool, current: bool, repo: bool, head_repo: bool, branch: bool,
    sha: bool, digest: bool, reserved: u64, size: u64, item: u64, total: u64,
) -> (eligible: bool)
    ensures eligible == (named && current && repo && head_repo && branch && sha && digest
        && size > 0 && size <= item && reserved as int + size as int <= total as int),
{
    named && current && repo && head_repo && branch && sha && digest
        && fits(reserved, size, item, total)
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
    // verus-boundary 094fa90934608c146eeb73a12f2c963f9b03999a8cf48b94026007e4001f6194 Passes the credential through curl stdin and retains bounded stderr on failure.
    fn read(&self, run: &mut Run<'_>, path: &str, limit: u64) -> Result<Vec<u8>> {
        let remaining = self.deadline.saturating_duration_since(Instant::now());
        ensure!(!remaining.is_zero(), "Omega artifact lookup time expired");
        let timeout = remaining
            .min(Duration::from_secs(transfer_timeout(limit)))
            .as_secs_f64();
        // Keep credentials out of argv. curl strips Authorization on cross-host redirects.
        let output = run(
            Command::new("curl")
                .args([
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
                ])
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
            format!("Authorization: Bearer {}\n", self.token).as_bytes(),
        )?;
        let retained = curl_diagnostic_bytes(output.stderr.len());
        ensure!(
            output.status.success(),
            "curl failed with {} after receiving {} response bytes (retaining {retained} of {} stderr bytes): {}",
            output.status,
            output.stdout.len(),
            output.stderr.len(),
            String::from_utf8_lossy(&output.stderr[..retained])
        );
        ensure!(
            output.stdout.len() as u64 <= limit,
            "GitHub response exceeds capacity"
        );
        Ok(output.stdout)
    }

    // verus-boundary 5644ec9830a90a29179ddef5d55fcd8c4715e64b69c11159c4cb2a480b707703 Decodes size-bounded REST responses as JSON.
    fn metadata(&self, run: &mut Run<'_>, path: &str) -> Result<Value> {
        Ok(serde_json::from_slice(&self.read(run, path, 2 * MIB)?)?)
    }

    // verus-boundary 1034d450bbd2384f13d169540f31a233132fb39119554773e5c048ac172e9f93 Queries the protected branch, workflow and job, then checks the downloaded ZIP digest.
    fn download_artifact(
        &mut self,
        run: &mut Run<'_>,
        artifact: &Value,
        upload: &str,
        reserved: &mut u64,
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
        // Failed transfers still consume their declared size in the attempt budget.
        *reserved += size;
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

// verus-boundary 25c2c75e00dc9af9cc44b054fedbc83cb96d5f81b6a39eb5432a21f906e10c30 Combines GitHub artifacts in a temporary directory and renames it into place.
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
    let (mut batches, mut reserved, mut staged) = (0, 0, 0);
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
            reserved,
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
                &mut reserved,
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
        "Omega audit restore: {} records, {} conflicting keys, {reserved} declared bytes reserved for downloads",
        digests.len(),
        conflicts.len()
    );
    Ok(())
}

// verus-boundary 4af4fb0151587e5fe2e9c6b9a87bdf5371b389739e2b8d9b7a26e9382bd527c7 Observes shared compiler identity, the Lake settings without the package version, and the lock, toolchain and runner inputs.
#[cfg(not(verus_keep_ghost))]
fn native_key(run: &mut Run<'_>, env: &Env, root: &Path, profile: RootFacet) -> Result<String> {
    let publisher = required(env, "OMEGA_NATIVE_PUBLISHER")?;
    let graph: Value = serde_json::from_slice(&checked(
        run,
        Command::new(publisher)
            .current_dir(root)
            .env_remove("GH_TOKEN")
            .args(["compiler-source-keys", profile.module]),
        b"",
    )?)?;
    let module = graph["targets"][profile.module]["key"]
        .as_str()
        .filter(|key| policy::hex(key.as_bytes(), 64))
        .context("missing root native compiler key")?;
    let descriptors: Vec<String> = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
        .iter()
        .map(|file| {
            let bytes = fs::read(root.join(file))?;
            let config = (*file == "lakefile.toml")
                .then(|| std::str::from_utf8(&bytes).ok().and_then(version_scope::compiler_config))
                .flatten();
            Ok(format!("{:x}", Sha256::digest(config.as_deref().map_or(&bytes[..], str::as_bytes))))
        })
        .collect::<Result<_>>()?;
    let native = json!({
        "facet": profile.facet,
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

// verus-boundary 485f9650fc4c04c0cde0eb7f2e0bb7e59492ef178c2fceaa240445a5755725fa Decodes the exact protected producer wrapper and copies the selected regular ZIP members into a private bundle path.
#[cfg(not(verus_keep_ghost))]
fn product_bundle(raw: &[u8], expected_producer: &Value, bundle: &Path) -> Result<(String, Value)> {
    extract_product_bundle(raw, expected_producer, bundle, "native").map(|(root, _)| root)
}

// verus-boundary 97215bbd64b233dac69a863864289902e2daa44933538446ba752b9e38309884 Decodes the fixed compiler ZIP layout and optionally returns the independently addressed Hosted sibling from the same comparison upload.
#[cfg(not(verus_keep_ghost))]
pub(super) fn extract_product_bundle(
    raw: &[u8],
    expected_producer: &Value,
    bundle: &Path,
    profile: &str,
) -> Result<((String, Value), Option<Value>)> {
    let mut zip = ZipArchive::new(Cursor::new(raw))?;
    let directory = zip.by_name("hosted/").is_ok_and(|entry| entry.is_dir());
    let (hosted, valid_inventory) = if profile == "strict-isolated" {
        let names_valid = zip.file_names().all(|name| name.is_ok_and(|name| strict_product_entry(&name)));
        let directory_valid = directory || !zip.file_names().any(|name| {
            name.is_ok_and(|name| name == "hosted/")
        });
        (zip.len() > 3, names_valid && directory_valid)
    } else {
        let hosted = has_comparison_hosted(profile == "comparison", zip.len(), directory);
        (hosted, zip.len() == 3 || hosted)
    };
    ensure!(
        !zip.has_duplicate_names() && valid_inventory,
        "invalid compiler product ZIP inventory"
    );
    fs::create_dir(bundle)?;
    let body = product_metadata(&mut zip, "producer.json", 1024)?;
    ensure!(
        &serde_json::from_slice::<Value>(&body)? == expected_producer,
        "compiler product producer mismatch"
    );
    let root = product_files(&mut zip, bundle, "", product_bytes(profile))?;
    let sibling = if hosted {
        (|| -> Result<Value> {
            let location = bundle.join("hosted");
            fs::create_dir(&location)?;
            let payload_limit = if profile == "strict-isolated" {
                let parent_bytes = fs::metadata(bundle.join("payload.tar.gz"))?.len();
                HOSTED_PRODUCT_BYTES.min(product_bytes(profile).saturating_sub(parent_bytes))
            } else {
                HOSTED_PRODUCT_BYTES
            };
            let (digest, receipt) = product_files(&mut zip, &location, "hosted/", payload_limit)?;
            ensure!(receipt["request"]["source"] == expected_producer["sha"],
                    "Hosted receipt producer mismatch");
            Ok(json!({"bundle": location, "source": expected_producer["sha"], "receipt_sha256": digest}))
        })().map(Some).unwrap_or_else(|error| {
            eprintln!("Ignored Hosted compiler product in verified {profile} artifact: {error:#}");
            None
        })
    } else {
        None
    };
    Ok((root, sibling))
}

// verus-boundary e3a18b59331a6d0702a04f5cce497afcfc34534709dc5973dae690fbecbdb7e9 Reads one namespaced exact receipt and payload into the caller's private directory.
#[cfg(not(verus_keep_ghost))]
fn product_files<R: Read + std::io::Seek>(
    zip: &mut ZipArchive<R>,
    bundle: &Path,
    prefix: &str,
    max: u64,
) -> Result<(String, Value)> {
    let bytes = product_metadata(zip, &format!("{prefix}receipt.json"), PRODUCT_RECEIPT_BYTES)?;
    let receipt = serde_json::from_slice(&bytes)?;
    fs::write(bundle.join("receipt.json"), &bytes)?;
    let data = product_zip_entry(zip, &format!("{prefix}payload.tar.gz"), max)?;
    let size = data.size();
    let copied = std::io::copy(
        &mut data.take(size + 1),
        &mut fs::File::create_new(bundle.join("payload.tar.gz"))?,
    )?;
    ensure!(copied == size, "incomplete compiler product payload");
    Ok((format!("{:x}", Sha256::digest(bytes)), receipt))
}

// verus-boundary 0027078d97f55ff23aa97c402c69e690678bc4c52215a5b2fdfd3d8e6f6877ed Reads a bounded ZIP metadata entry and checks the decoded length.
#[cfg(not(verus_keep_ghost))]
fn product_metadata<R: Read + std::io::Seek>(
    zip: &mut ZipArchive<R>,
    name: &str,
    limit: u64,
) -> Result<Vec<u8>> {
    let entry = product_zip_entry(zip, name, limit)?;
    let size = entry.size();
    let mut data = Vec::new();
    entry.take(size + 1).read_to_end(&mut data)?;
    ensure!(
        data.len() as u64 == size,
        "incomplete compiler product metadata"
    );
    Ok(data)
}

// verus-boundary 15c6265498ff0793a52cafaf548dc8ba6af0d0dbabd020ce42be3f00336f9136 Observes the ZIP entry metadata and admits a bounded unencrypted regular file.
#[cfg(not(verus_keep_ghost))]
fn product_zip_entry<'a, R: Read + std::io::Seek>(
    zip: &'a mut ZipArchive<R>,
    name: &str,
    max: u64,
) -> Result<zip::read::ZipFile<'a, R>> {
    let entry = zip.by_name(name)?;
    ensure!(
        fits(0, entry.size(), max, max)
            && matches!(
                entry.unix_mode().unwrap_or_default() & 0o170000,
                0 | 0o100000
            )
            && matches!(
                entry.compression(),
                CompressionMethod::Stored | CompressionMethod::Deflated
            )
            && !entry.encrypted(),
        "invalid compiler product member {name}"
    );
    Ok(entry)
}

// verus-boundary 3600b4cdb281e96f9b4564754437f1f6c98a53ca4f42880ab4c7ff919358b6c0 Creates an empty private Lake workspace and checks the authenticated generated bundle through the shared facet reader.
#[cfg(not(verus_keep_ghost))]
fn replay_native(
    run: &mut Run<'_>,
    env: &Env,
    root: &Path,
    artifact: &(Vec<u8>, Value),
    key: &str,
    profile: RootFacet,
) -> Result<()> {
    let (raw, producer) = artifact;
    let work = tempfile::tempdir_in(required(env, "RUNNER_TEMP")?)?;
    let bundle = work.path().join("bundle");
    let (digest, receipt) = product_bundle(raw, producer, &bundle)?;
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
            .args(["accept-native", profile.name, publisher])
            .arg(&lake_cache),
    )?;
    append(
        env,
        "GITHUB_ENV",
        &format!("{}={}", profile.cache_variable, lake_cache.display()),
    )?;
    let _ = work.keep();
    Ok(())
}

// verus-boundary 5cd7cdd17f3d258a04c63f215d60fb5d726feb1647dbdce86f6d3ee30cd98d29 Looks up an exact root auditor key in authenticated protected push artifacts and records a hit after Lake replay.
#[cfg(not(verus_keep_ghost))]
pub fn restore_native(run: &mut Run<'_>, env: &Env, root: &Path) -> Result<()> {
    let profile = root_facet(required(env, "OMEGA_ROOT_NATIVE_PROFILE")?)
        .context("unknown root native profile")?;
    if root
        .join(".lake/build/bin")
        .join(profile.executable)
        .is_file()
    {
        let observed = run(
            Command::new("lake")
                .current_dir(root)
                .args(["--no-cache", "--no-build", "build", profile.facet])
                .env_remove("GH_TOKEN")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
            b"",
        )?;
        if native_is_current(observed.status.code()) {
            println!(
                "Omega root native cache: local {} already current",
                profile.name
            );
            return append(env, "GITHUB_OUTPUT", "hit=true");
        }
        eprintln!(
            "Existing {} needs compiler-cache lookup (Lake {})",
            profile.name, observed.status
        );
    }
    let key = native_key(run, env, root, profile)?;
    let name = format!("omega-root-{}-v1-{key}", profile.name);
    if read_compiler_product(
        run,
        env,
        &name,
        profile.upload,
        product_bytes("native"),
        |run, uploaded| replay_native(run, env, root, &uploaded, &key, profile),
    )? {
        return append(env, "GITHUB_OUTPUT", "hit=true");
    }
    Ok(())
}

// verus-boundary e47f46a13e3d9307f02af2ffca7c1a90f317c1bc14a8bf26f3231e8d068fa5c4 Locates the requested product and supplies an authenticated workflow artifact to the profile reader.
#[cfg(not(verus_keep_ghost))]
fn read_compiler_product(
    run: &mut Run<'_>,
    env: &Env,
    name: &str,
    upload: &str,
    payload_limit: u64,
    mut accept: impl FnMut(&mut Run<'_>, (Vec<u8>, Value)) -> Result<()>,
) -> Result<bool> {
    let mut api = GitHub {
        url: format!(
            "{}/repos/{}",
            required(env, "GITHUB_API_URL")?.trim_end_matches('/'),
            required(env, "GITHUB_REPOSITORY")?,
        ),
        repo: required(env, "GITHUB_REPOSITORY_ID")?.parse()?,
        token: env
            .get("OMEGA_COMPILER_PRODUCT_TOKEN")
            .map(String::as_str)
            .filter(|token| !token.is_empty())
            .or_else(|| env.get("GH_TOKEN").map(String::as_str))
            .context("missing compiler product credential")?,
        deadline: Instant::now() + Duration::from_secs(90),
        tips: BTreeMap::new(),
    };
    let listing = api.metadata(run, &format!("actions/artifacts?name={name}&per_page=10"))?;
    let mut reserved = 0;
    let archive_limit = payload_limit + 5 * MIB;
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
            reserved,
            artifact["size_in_bytes"].as_u64().unwrap_or_default(),
            archive_limit,
            archive_limit,
        ) {
            continue;
        }
        match api
            .download_artifact(run, artifact, upload, &mut reserved)
            .and_then(|uploaded| {
                let received = uploaded.0.len();
                accept(run, uploaded)?;
                Ok(received)
            })
        {
            Ok(received) => {
                eprintln!(
                    "Omega compiler product: downloaded {name} ({received} bytes); {reserved} declared bytes reserved for downloads"
                );
                return Ok(true);
            }
            Err(error) => eprintln!(
                "Skipped Omega compiler product artifact {}: {error:#}",
                artifact["id"]
            ),
        }
    }
    eprintln!("Omega compiler product: miss {name} ({reserved} declared bytes reserved for downloads)");
    Ok(false)
}

// verus-boundary fc770f703898c0f91b72fe77e561cd1621d16173e9061619c163d57458621696 Encodes the registered workflow names and digest-addressed compiler product.
#[cfg(not(verus_keep_ghost))]
fn product_address(profile: &str, key: &str) -> Result<(String, &'static str)> {
    ensure!(
        policy::hex(key.as_bytes(), 64),
        "invalid compiler product key"
    );
    let upload = product_upload(profile).context("unknown compiler product profile")?;
    Ok((format!("omega-compiler-{profile}-v1-{key}"), upload))
}

// verus-boundary 81c0ca65fe9ac8d673389154d6c44d8b250e83c590488f21f142fa3245f69f90 Binds an authenticated protected artifact to the shared compiler-product receipt and returns its location to the caller.
#[cfg(not(verus_keep_ghost))]
pub fn fetch_product(
    run: &mut Run<'_>,
    env: &Env,
    profile: &str,
    key: &str,
    parent: &Path,
) -> Result<()> {
    let (name, upload) = product_address(profile, key)?;
    let mut result = Value::Null;
    read_compiler_product(
        run,
        env,
        &name,
        upload,
        product_bytes(profile),
        |_, (raw, producer)| {
            let scratch = tempfile::tempdir_in(parent)?;
            let bundle = scratch.path().join("bundle");
            let ((digest, receipt), hosted) =
                extract_product_bundle(&raw, &producer, &bundle, profile)?;
            ensure!(
                receipt["request"]["input_sha256"] == key
                    && receipt["request"]["source"] == producer["sha"],
                "compiler product receipt does not match its protected producer and expected key"
            );
            result = json!({
                "bundle": bundle,
                "source": producer["sha"],
                "receipt_sha256": digest,
            });
            if let Some(hosted) = hosted {
                result["hosted"] = hosted;
            }
            let _ = scratch.keep();
            Ok(())
        },
    )?;
    println!("{result}");
    Ok(())
}

// verus-boundary 5e0cbc79da62527677022b3d0ec880ac01095791f47819b5ee54b36b54526bbb Read the regular bounded receipt written by the compiler-product publisher.
#[cfg(not(verus_keep_ghost))]
fn local_product_receipt(bundle: &Path) -> Result<Value> {
    let path = bundle.join("receipt.json");
    ensure!(path.symlink_metadata()?.is_file(), "invalid compiler product receipt");
    let mut bytes = Vec::new();
    fs::File::open(path)?.take(PRODUCT_RECEIPT_BYTES + 1).read_to_end(&mut bytes)?;
    ensure!(fits(0, bytes.len() as u64, PRODUCT_RECEIPT_BYTES, PRODUCT_RECEIPT_BYTES),
        "invalid receipt size");
    Ok(serde_json::from_slice(&bytes)?)
}

// verus-boundary 7cbdc91a559d59fd1eddf83eca5ac1021e1f366e343cdf00ad0885a5af00a116 Records protected workflow provenance and outputs the verified publisher bundle path after checking its input address.
#[cfg(not(verus_keep_ghost))]
pub fn prepare_product(env: &Env, profile: &str, key: &str, bundle: &Path) -> Result<()> {
    if !upload_allowed(
        required(env, "GITHUB_EVENT_NAME")? == "push",
        required(env, "GITHUB_REF_PROTECTED")? == "true",
        required(env, "GITHUB_REF_TYPE")? == "branch",
        required(env, "GITHUB_REF_NAME")? == "dev",
        false,
    ) {
        return Ok(());
    }
    let (name, _) = product_address(profile, key)?;
    let source = oid(required(env, "GITHUB_SHA")?)?;
    let receipt = local_product_receipt(bundle)?;
    let payload = bundle.join("payload.tar.gz").symlink_metadata()?;
    ensure!(payload.is_file(), "invalid compiler product payload");
    let size = payload.len();
    let limit = product_bytes(profile);
    ensure!(
        fits(0, size, limit, limit)
            && receipt["request"]["input_sha256"] == key
            && receipt["request"]["source"] == source,
        "invalid compiler product receipt or payload size ({size} bytes, capacity {limit})"
    );
    let hosted = bundle.join("hosted");
    let mut upload = bundle.to_path_buf();
    if profile == "strict-isolated" && hosted.try_exists()? {
        let verified = (|| -> Result<()> {
            ensure!(hosted.symlink_metadata()?.is_dir(), "invalid Strict Hosted directory");
            let child = local_product_receipt(&hosted)?;
            let payload = hosted.join("payload.tar.gz").symlink_metadata()?;
            let members = fs::read_dir(&hosted)?.collect::<std::io::Result<Vec<_>>>()?;
            ensure!(members.len() == 2
                && payload.is_file()
                && fits(size, payload.len(), HOSTED_PRODUCT_BYTES, limit)
                && child["request"]["source"] == source
                && child["request"]["input_sha256"].as_str().is_some_and(|key| policy::hex(key.as_bytes(), 64)),
                "invalid Strict Hosted product");
            Ok(())
        })();
        if let Err(error) = verified {
            eprintln!("Omitting the unavailable Strict Hosted product: {error:#}");
            let isolated = tempfile::Builder::new()
                .prefix("strict-isolated-parent-")
                .tempdir_in(bundle.parent().context("missing product parent")?)?;
            for entry in ["receipt.json", "payload.tar.gz"] {
                fs::hard_link(bundle.join(entry), isolated.path().join(entry))?;
            }
            upload = isolated.keep();
        }
    }
    let producer = json!({
        "repository_id": required(env, "GITHUB_REPOSITORY_ID")?.parse::<u64>()?,
        "run_id": required(env, "GITHUB_RUN_ID")?.parse::<u64>()?,
        "attempt": required(env, "GITHUB_RUN_ATTEMPT")?.parse::<u64>()?,
        "sha": source,
        "branch": "dev",
    });
    serde_json::to_writer(
        fs::File::create_new(upload.join("producer.json"))?,
        &producer,
    )?;
    append(env, "GITHUB_OUTPUT", &format!("name={name}"))?;
    append(env, "GITHUB_OUTPUT", &format!("path={}", upload.display()))?;
    Ok(())
}

// verus-boundary 7c7e15e585f1be86fccd5fd28c2a601263817a88dac20decb1b52017b045721d Stages the auditor using Lake and prepares the shared exact compiler bundle from a protected producer.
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
    let profile = root_facet(required(env, "OMEGA_ROOT_NATIVE_PROFILE")?)
        .context("unknown root native profile")?;
    let key = native_key(run, env, root, profile)?;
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
            .arg(profile.facet),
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
        &format!("name=omega-root-{}-v1-{key}", profile.name),
    )?;
    append(env, "GITHUB_OUTPUT", &format!("profile={}", profile.name))?;
    append(env, "GITHUB_OUTPUT", &format!("path={}", bundle.display()))?;
    append(
        env,
        "GITHUB_ENV",
        &format!("{}={}", profile.cache_variable, lake_cache.display()),
    )?;
    let _ = work.keep();
    Ok(())
}

// verus-boundary 9152ba38b3754f2e555463f4653b899cb75574da654ef8c37e789d7bbad33136 Passes the exact facet and independently checked bundle location to Lake with the reader's private cache.
#[cfg(not(verus_keep_ghost))]
pub fn accept_native(
    run: &mut Run<'_>,
    profile: &str,
    tool: &str,
    cache: &str,
    staged: &str,
) -> Result<()> {
    let profile = root_facet(profile).context("unknown root native profile")?;
    show(
        run,
        Command::new(tool).args([
            "compiler-artifact-facets",
            "restore",
            "omegamath",
            cache,
            staged,
            profile.facet,
        ]),
    )
}
