//! Reusable compiler outputs only. Audit verdicts have their own trust policy.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn may_publish(repository: bool, dev: bool, event: bool, full_success: bool) -> (ok: bool)
    ensures ok == (repository && dev && event && full_success),
{
    repository && dev && event && full_success
}

pub fn accepts_origin(format: bool, source: bool, run: u64, attempt: u64, key: bool) -> (ok: bool)
    ensures ok == (format && source && run > 0 && attempt > 0 && key),
{
    format && source && run > 0 && attempt > 0 && key
}

pub fn entry_allowed(regular: bool, safe: bool, registered: bool, report: bool,
                     used: u64, size: u64, limit: u64) -> (ok: bool)
    ensures ok == (regular && safe && registered && !report &&
                   used as int + size as int <= limit as int),
{
    regular && safe && registered && !report && used <= limit && size <= limit - used
}

pub fn can_restore(compatible: bool, verified: bool, provenance: bool) -> (ok: bool)
    ensures ok == (compatible && verified && provenance),
{
    compatible && verified && provenance
}

pub fn compiler_compatible(source_key: bool, candidate_key: bool, compiler_key: bool) -> (ok: bool)
    ensures ok == (source_key && candidate_key && compiler_key),
{
    source_key && candidate_key && compiler_key
}

pub fn matches_attempt(source: bool, actual_run: u64, actual_attempt: u64,
                       expected_run: u64, expected_attempt: u64) -> (ok: bool)
    ensures ok == (source && actual_run == expected_run && actual_attempt == expected_attempt),
{
    source && actual_run == expected_run && actual_attempt == expected_attempt
}

pub fn writable_output(regular: bool, files: usize, file_limit: usize, used: u64,
                       size: u64, byte_limit: u64) -> (ok: bool)
    ensures ok == (regular && files < file_limit &&
                   used as int + size as int <= byte_limit as int),
{
    regular && files < file_limit && used <= byte_limit && size <= byte_limit - used
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, BufReader, BufWriter, Read},
    os::unix::fs::PermissionsExt,
    time::Instant,
};
#[cfg(not(verus_keep_ghost))]
use zip::{ZipArchive, ZipWriter, write::SimpleFileOptions};

#[cfg(not(verus_keep_ghost))]
pub const ARCHIVE: &str = "omegamath-ci-linux-x86_64.zip";
#[cfg(not(verus_keep_ghost))]
pub const ARTIFACT_PREFIX: &str = "omega-ci-build-";
#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "omega-ci-build/linux-x86_64/v1";
#[cfg(not(verus_keep_ghost))]
const ROOTS: [&str; 3] = [
    ".lake/build",
    "checks/mathlib/.lake/build",
    "tools/ci/target",
];
#[cfg(not(verus_keep_ghost))]
const REPORTS: &str = ".lake/build/omega-checks";
#[cfg(not(verus_keep_ghost))]
const MAX_ZIP: u64 = (2 << 30) - 1; // A GitHub Release asset must be under 2 GiB.
#[cfg(not(verus_keep_ghost))]
const MAX_BUILD: u64 = 8 << 30;
#[cfg(not(verus_keep_ghost))]
const MAX_FILES: usize = 250_000;

#[cfg(not(verus_keep_ghost))]
struct Origin {
    source: String,
    run: u64,
    attempt: u64,
    key: String,
}

#[cfg(not(verus_keep_ghost))]
impl Origin {
    // verus-boundary 60e4e4b005c31a3ebee29a7f7e04a3b83ef0daebfb1dde51cb0ae15badec662e Serializes the producing run and build key in the ZIP comment.
    fn comment(&self) -> String {
        json!({"schema":SCHEMA, "repository":release::REPO, "source":self.source,
               "run":self.run,"attempt":self.attempt,"key":self.key})
        .to_string()
    }

    // verus-boundary a7a2fa29499a03616b2db196dbb74d8c968e9295be87512ed4e6feaf492088f8 Decodes JSON fields and passes them to accepts_origin.
    fn read(raw: &[u8]) -> Result<Self> {
        let v: Value = serde_json::from_slice(raw)?;
        let source = v["source"].as_str().context("missing source")?;
        let run = v["run"].as_u64().context("missing run")?;
        let attempt = v["attempt"].as_u64().context("missing attempt")?;
        let key = v["key"].as_str().context("missing key")?;
        ensure!(
            accepts_origin(
                v["schema"] == SCHEMA && v["repository"] == release::REPO,
                policy::hex(source.as_bytes(), 40),
                run,
                attempt,
                policy::hex(key.as_bytes(), 64)
            ),
            "invalid CI build identity"
        );
        Ok(Self {
            source: source.into(),
            run,
            attempt,
            key: key.into(),
        })
    }
}

#[cfg(not(verus_keep_ghost))]
type Reader = ZipArchive<BufReader<fs::File>>;

// verus-boundary ff97231a5a26f3c8219b40569f0e026c5226772444e2a63e324fc3d54f6da30b Opens a bounded ZIP and reads its directory and producer metadata.
#[cfg(not(verus_keep_ghost))]
fn open(path: &Path) -> Result<(Reader, Origin)> {
    let info = path.symlink_metadata()?;
    ensure!(
        info.is_file() && info.len() <= MAX_ZIP,
        "invalid CI build file"
    );
    let zip = ZipArchive::new(BufReader::new(fs::File::open(path)?))?;
    ensure!(
        (1..=MAX_FILES).contains(&zip.len()),
        "invalid CI file count"
    );
    let origin = Origin::read(zip.comment())?;
    Ok((zip, origin))
}

// verus-boundary 628e8f21f9708c49f06191c82a4bd067aadf7bf9b02e4e39722ad4fda1771a3b Reads ZIP metadata and compares it to the gated CI attempt.
#[cfg(not(verus_keep_ghost))]
pub fn verify_origin(path: &Path, source: &str, run: u64, attempt: u64) -> Result<String> {
    let (_, origin) = open(path)?;
    ensure!(
        matches_attempt(
            origin.source == source,
            origin.run,
            origin.attempt,
            run,
            attempt
        ),
        "CI build does not match the admitted source and attempt"
    );
    Ok(origin.key)
}

#[cfg(test)]
pub fn fixture(path: &Path, source: &str, run: u64, attempt: u64) -> Result<()> {
    let mut zip = ZipWriter::new(fs::File::create(path)?);
    zip.set_comment(
        Origin {
            source: source.into(),
            run,
            attempt,
            key: "d".repeat(64),
        }
        .comment(),
    )?;
    for root in ROOTS {
        zip.start_file(format!("{root}/output"), SimpleFileOptions::default())?;
        zip.write_all(b"compiled")?;
    }
    zip.finish()?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
type Writer = ZipWriter<BufWriter<fs::File>>;

// verus-boundary cde0eddbf81b5166296ae919c6a583db257961d7e52d68c121dc11108da74116 Walks compiler directories and streams regular files into the ZIP writer.
#[cfg(not(verus_keep_ghost))]
fn add_tree(
    zip: &mut Writer,
    root: &Path,
    dir: &Path,
    used: &mut u64,
    files: &mut usize,
) -> Result<()> {
    ensure!(
        dir.symlink_metadata()?.is_dir(),
        "expected build directory {}",
        dir.display()
    );
    for item in fs::read_dir(dir)? {
        let item = item?;
        let file = item.path();
        let relative = file.strip_prefix(root)?;
        if relative == Path::new(REPORTS) {
            continue;
        }
        let meta = item.metadata()?;
        if meta.is_dir() {
            add_tree(zip, root, &file, used, files)?;
            continue;
        }
        ensure!(
            writable_output(
                meta.is_file(),
                *files,
                MAX_FILES,
                *used,
                meta.len(),
                MAX_BUILD
            ),
            "unsupported or oversized build output {}",
            relative.display()
        );
        let options = SimpleFileOptions::default()
            .compression_method(zip::CompressionMethod::Deflated)
            .compression_level(Some(1))
            .unix_permissions(if meta.permissions().mode() & 0o111 != 0 {
                0o755
            } else {
                0o644
            });
        zip.start_file(relative.to_str().context("non-UTF8 build path")?, options)?;
        let size = io::copy(&mut fs::File::open(&file)?, zip)?;
        ensure!(
            size == meta.len(),
            "changed during packaging: {}",
            relative.display()
        );
        *used += size;
        *files += 1;
    }
    Ok(())
}

// verus-boundary 94262adda13b87a740926cc5431a71a603f7c2441a5d42ed56acabb5b84c4b5b Reads workflow inputs and publishes the completed ZIP and its digest.
#[cfg(not(verus_keep_ghost))]
pub(super) fn pack(root: &Path, path: &Path, env: &Env) -> Result<()> {
    let start = Instant::now();
    ensure!(
        may_publish(
            required(env, "GITHUB_REPOSITORY")? == release::REPO,
            required(env, "GITHUB_REF")? == "refs/heads/dev",
            matches!(
                required(env, "GITHUB_EVENT_NAME")?,
                "push" | "workflow_dispatch"
            ),
            required(env, "OMEGA_FULL_OUTCOME")? == "success"
        ),
        "only a successful full dev check may stage a CI build"
    );
    let origin = Origin {
        source: required(env, "GITHUB_SHA")?.into(),
        run: required(env, "GITHUB_RUN_ID")?.parse()?,
        attempt: required(env, "GITHUB_RUN_ATTEMPT")?.parse()?,
        key: required(env, "OMEGA_BUILD_KEY")?.into(),
    };
    let temp = tempfile::NamedTempFile::new_in(path.parent().context("missing output parent")?)?;
    let mut zip = ZipWriter::new(BufWriter::new(temp.reopen()?));
    zip.set_comment(origin.comment())?;
    let (mut bytes, mut count) = (0, 0);
    for dir in ROOTS {
        let before = count;
        add_tree(&mut zip, root, &root.join(dir), &mut bytes, &mut count)?;
        ensure!(count > before, "empty CI build root {dir}");
    }
    zip.finish()?.flush()?;
    verify_origin(temp.path(), &origin.source, origin.run, origin.attempt)?;
    let digest = release::digest(temp.path())?;
    let hash = digest.strip_prefix("sha256:").context("missing SHA-256")?;
    let size = temp.as_file().metadata()?.len();
    temp.persist(path)?;
    append(
        env,
        "GITHUB_OUTPUT",
        &format!("artifact={ARTIFACT_PREFIX}{}-{hash}", origin.attempt),
    )?;
    println!(
        "Staged {count} CI files, {bytes} bytes into {size} bytes, {digest}, {:?}",
        start.elapsed()
    );
    Ok(())
}

// verus-boundary 31f3c8453aff94aa9bc7ccfe0ba5f38893037938732ed19112cd1cfed85647d7 Decodes ZIP paths, modes and sizes and copies admitted files to staging.
#[cfg(not(verus_keep_ghost))]
fn extract(mut zip: Reader, dest: &Path, cargo: bool) -> Result<()> {
    ensure!(!zip.has_duplicate_names(), "duplicate ZIP entries");
    let mut used = 0;
    for i in 0..zip.len() {
        let mut entry = zip.by_index(i)?;
        let path = entry.enclosed_name().context("escaping ZIP entry")?;
        let size = entry.size();
        ensure!(
            entry_allowed(
                entry.is_file() && !entry.is_symlink(),
                path.to_str() == Some(entry.name()?.as_ref()) && !entry.name()?.contains('\\'),
                ROOTS.iter().any(|base| path.starts_with(base)),
                path.starts_with(REPORTS),
                used,
                size,
                MAX_BUILD
            ),
            "invalid CI cache entry {}",
            path.display()
        );
        used += size;
        if !cargo && path.starts_with(ROOTS[2]) {
            continue;
        }
        let file = dest.join(path);
        fs::create_dir_all(file.parent().context("missing build directory")?)?;
        let mut out = fs::File::create_new(file)?;
        let mode = entry.unix_mode().unwrap_or_default();
        ensure!(
            io::copy(&mut (&mut entry).take(size + 1), &mut out)? == size,
            "wrong uncompressed size"
        );
        out.set_permissions(fs::Permissions::from_mode(if mode & 0o111 != 0 {
            0o755
        } else {
            0o644
        }))?;
    }
    let roots = if cargo { &ROOTS[..] } else { &ROOTS[..2] };
    for dir in roots {
        ensure!(dest.join(dir).is_dir(), "missing CI build root {dir}");
    }
    Ok(())
}

// All untrusted inputs have been checked before moving any files into the checkout.
// A filesystem error during activation must fail the job rather than run on a partial build.
// verus-boundary c32c5d60ce66a33aa41820db8beefcaf988bb43a481d25f36ab4261ab596b05c Checks filesystem parents and renames complete directories into the checkout.
#[cfg(not(verus_keep_ghost))]
fn activate(stage: &Path, root: &Path, cargo: bool) -> Result<()> {
    let roots = if cargo { &ROOTS[..] } else { &ROOTS[..2] };
    for dir in roots {
        let mut parent = root.to_path_buf();
        for component in Path::new(dir).parent().context("missing parent")? {
            parent.push(component);
            match fs::create_dir(&parent) {
                Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e.into()),
                _ => ensure!(parent.symlink_metadata()?.is_dir(), "unsafe build parent"),
            }
        }
        ensure!(
            matches!(root.join(dir).symlink_metadata(), Err(e) if e.kind()==io::ErrorKind::NotFound),
            "refusing to replace an existing CI build"
        );
    }
    for dir in roots {
        fs::rename(stage.join(dir), root.join(dir))?;
    }
    Ok(())
}

// Cargo uses mtimes, so its inputs need exact blob identities. Lake rechecks the
// contents of edited .lean files, but deleted modules must not leave old .oleans.
// verus-boundary 1b5b25bd0f4364cf26e34d80ae02323108c365275ab34329419fbfc588550b9e Hashes the fixed Git inputs for the full archive and the Lake compiler outputs, with the root Lake settings in place of their blob.
#[cfg(not(verus_keep_ghost))]
fn keys(run: &mut Run<'_>, env: &Env, source: &str) -> Result<(String, String)> {
    let tree = checked(
        run,
        Command::new("git").args([
            "ls-tree",
            "-rz",
            source,
            "--",
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "src",
            "strict",
            "checks/mathlib",
            "tools/ci",
            "tools/audit",
            "tools/initport",
        ]),
        b"",
    )?;
    ensure!(tree.ends_with(&[0]), "missing or truncated build inputs");
    let mut hash = Sha256::new();
    for part in [
        SCHEMA,
        required(env, "RUNNER_OS")?,
        required(env, "RUNNER_ARCH")?,
        required(env, "RUSTUP_TOOLCHAIN")?,
    ] {
        hash.update(part);
        hash.update([0]);
    }
    let mut compiler = hash.clone();
    let config = version_scope::root_config(run, source)?
        .and_then(|config| version_scope::compiler_config(&config))
        .map(|config| format!("lakefile.toml\t{config}"));
    for row in std::str::from_utf8(&tree)?.split_terminator('\0') {
        let (meta, path) = row.split_once('\t').context("invalid git tree entry")?;
        let input = if path.ends_with(".lean") && meta.starts_with("100644 blob ") {
            path
        } else if path == "lakefile.toml" {
            config.as_deref().unwrap_or(row)
        } else {
            row
        };
        hash.update(input);
        hash.update([0]);
        // Retain audit code that generates Lake configurations and compiled projections.
        // The CI driver, InitPort driver, and probe fixtures have independent outputs.
        let cargo = (path.starts_with("tools/ci/") || path.starts_with("tools/initport/"))
            && (path.ends_with(".rs")
                || path.ends_with("/Cargo.toml")
                || path.ends_with("/Cargo.lock"))
            || matches!(
                path,
                "tools/audit/src/probes.rs"
                    | "tools/audit/src/probes.json"
                    | "tools/audit/src/tests.rs"
            );
        if !cargo {
            compiler.update(input);
            compiler.update([0]);
        }
    }
    Ok((
        format!("{:x}", hash.finalize()),
        format!("{:x}", compiler.finalize()),
    ))
}

// verus-boundary 18f469a6a92694defb071dac4879f090582ae2b418b5d9498c7e1ca580fe2132 Reads the existing dev cache keys and recomputes their fixed producer inputs before choosing a legacy key.
#[cfg(not(verus_keep_ghost))]
fn legacy_key(run: &mut Run<'_>, env: &Env, compiler: &str) -> Result<Option<String>> {
    let pages = release::api(
        run,
        "actions/caches?ref=refs%2Fheads%2Fdev&key=omega-ci-&sort=created_at&direction=desc&per_page=100",
        &["--paginate", "--slurp"],
    )?;
    for page in pages.as_array().context("missing cache pages")? {
        for cache in page["actions_caches"]
            .as_array()
            .context("missing cache list")?
        {
            let Some(key) = cache["key"].as_str() else {
                continue;
            };
            let Some(suffix) = key.strip_prefix("omega-ci-") else {
                continue;
            };
            let parts: Vec<_> = suffix.split('-').collect();
            let [full, source, run_id, attempt] = parts.as_slice() else {
                continue;
            };
            if !accepts_origin(
                true,
                policy::hex(source.as_bytes(), 40),
                run_id.parse().unwrap_or(0),
                attempt.parse().unwrap_or(0),
                policy::hex(full.as_bytes(), 64),
            ) {
                continue;
            }
            let Ok((source_key, source_compiler)) = keys(run, env, source) else {
                continue;
            };
            if source_key == *full && source_compiler == compiler {
                return Ok(Some(key.to_owned()));
            }
        }
    }
    Ok(None)
}

// verus-boundary c008859110c06bec0bd6d8140819828f98832fdc452c19f4a31c3577617a6635 Publishes the compiler archive keys and optional compatible legacy cache identity.
#[cfg(not(verus_keep_ghost))]
pub(super) fn build_key(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let (key, compiler) = keys(run, env, "HEAD")?;
    append(env, "GITHUB_OUTPUT", &format!("key={key}"))?;
    append(env, "GITHUB_OUTPUT", &format!("compiler={compiler}"))?;
    if env
        .get("OMEGA_FIND_LEGACY")
        .is_some_and(|value| value == "true")
    {
        match legacy_key(run, env, &compiler) {
            Ok(Some(legacy)) => append(env, "GITHUB_OUTPUT", &format!("legacy-key={legacy}"))?,
            Ok(None) => (),
            Err(error) => eprintln!("Cannot discover compatible legacy cache: {error:#}"),
        }
    }
    Ok(())
}

// verus-boundary f263c2dc84013fd9fa362280bcbcdecd4f0de453ff75da73420a04ed23d54a43 Matches ZIP metadata and digest against the successful Actions run and artifact.
#[cfg(not(verus_keep_ghost))]
fn actions(run: &mut Run<'_>, env: &Env, path: &Path, key: &str) -> Result<(Reader, bool)> {
    let (zip, origin) = open(path)?;
    let cargo = origin.key == key;
    if !cargo {
        let (source, compiler) = keys(run, env, &origin.source)?;
        let (candidate, current_compiler) = keys(run, env, "HEAD")?;
        ensure!(
            compiler_compatible(
                source == origin.key,
                candidate == key,
                compiler == current_compiler
            ),
            "incompatible CI build"
        );
    }
    release::check_run(run, origin.run, origin.attempt, &origin.source)?;
    let name = release::cache_artifact(run, origin.run, origin.attempt)?;
    let digest = release::digest(path)?;
    let expected = format!(
        "{ARTIFACT_PREFIX}{}-{}",
        origin.attempt,
        digest.strip_prefix("sha256:").context("missing SHA-256")?
    );
    ensure!(name == expected, "Actions cache digest mismatch");
    Ok((zip, cargo))
}

// verus-boundary 0e451b480b1728235e2567ab802119da92a27e91cf7fa903db518a4d3a42ee86 Streams a size-limited GitHub asset to disk and checks the GitHub digest.
#[cfg(not(verus_keep_ghost))]
fn download(run: &mut Run<'_>, env: &Env, asset: &Value, file: &Path, max: u64) -> Result<()> {
    let size = asset["size"].as_u64().context("missing asset size")?;
    let id = asset["id"].as_u64().context("missing asset id")?;
    ensure!(cache::fits(0, size, max, max), "invalid release asset size");
    let url = format!(
        "https://api.github.com/repos/{}/releases/assets/{id}",
        release::REPO
    );
    let output = run(
        Command::new("curl")
            .args([
                "-q",
                "-fsSL",
                "--proto",
                "=https",
                "--max-time",
                "180",
                "--max-filesize",
                &size.to_string(),
                "-H",
                "Accept: application/octet-stream",
                "-H",
                "@-",
                "-o",
            ])
            .arg(file)
            .arg(url),
        format!("Authorization: Bearer {}\n", required(env, "GH_TOKEN")?).as_bytes(),
    )?;
    ensure!(
        output.status.success(),
        "release download failed: {} {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    ensure!(
        file.symlink_metadata()?.len() == size && asset["digest"] == release::digest(file)?,
        "release asset digest mismatch"
    );
    Ok(())
}

// verus-boundary 929311756b365f8c02a909b18f21c7ea394ef7ccdcbb0c9e724cc2e50c478b21 Reads published manifests in date order and validates the matching ZIP against its tag.
#[cfg(not(verus_keep_ghost))]
fn previous(
    run: &mut Run<'_>,
    env: &Env,
    key: &str,
    temp: &Path,
    requested: &str,
) -> Result<Reader> {
    let pages = release::api(run, "releases?per_page=100", &["--paginate", "--slurp"])?;
    let mut releases = Vec::new();
    for page in pages.as_array().context("missing release pages")? {
        releases.extend(
            page.as_array()
                .context("missing releases")?
                .iter()
                .filter(|r| r["draft"] == false && r["published_at"].is_string()),
        );
    }
    releases.sort_by_key(|r| std::cmp::Reverse(r["published_at"].as_str()));
    let dir = tempfile::tempdir_in(temp)?;
    let manifest = dir.path().join(release::MANIFEST);
    let archive = dir.path().join(ARCHIVE);
    for item in releases {
        if !requested.is_empty() && item["tag_name"] != requested {
            continue;
        }
        let files = item["assets"]
            .as_array()
            .context("missing release assets")?;
        let find = |name: &str| files.iter().find(|a| a["name"] == name);
        let (Some(asset), Some(info)) = (find(ARCHIVE), find(release::MANIFEST)) else {
            continue;
        };
        download(run, env, info, &manifest, 1024 * 1024)?;
        let m: Value = serde_json::from_slice(&fs::read(&manifest)?)?;
        if m["ci_cache_key"] != key {
            continue;
        }
        let tag = item["tag_name"].as_str().context("missing release tag")?;
        let source = m["source"].as_str().context("missing manifest source")?;
        let run_id = m["ci_run"].as_u64().context("missing manifest run")?;
        let attempt = m["ci_attempt"]
            .as_u64()
            .context("missing manifest attempt")?;
        ensure!(
            can_restore(
                m["repository"] == release::REPO && m["ci_cache_key"] == key,
                asset["digest"].is_string() && m["assets"][ARCHIVE] == asset["digest"],
                release::tag_commit(run, tag)?.as_deref() == Some(source)
            ),
            "release identity or digest mismatch"
        );
        download(run, env, asset, &archive, MAX_ZIP)?;
        let (zip, origin) = open(&archive)?;
        ensure!(
            origin.key == key
                && matches_attempt(
                    origin.source == source,
                    origin.run,
                    origin.attempt,
                    run_id,
                    attempt
                ),
            "release cache and manifest disagree"
        );
        println!("Verified CI cache from {tag} at {source}");
        return Ok(zip);
    }
    bail!("no compatible published CI cache")
}

// verus-boundary 9ef82fa567c0d071cc0593411d04ea0794cfe7b15d41e47de79d65665197374f Tries the Actions and release transports and installs a verified build or reports a miss.
#[cfg(not(verus_keep_ghost))]
pub(super) fn restore(run: &mut Run<'_>, env: &Env, root: &Path) -> Result<()> {
    let start = Instant::now();
    let key = required(env, "OMEGA_BUILD_KEY")?;
    let temp = Path::new(required(env, "RUNNER_TEMP")?);
    let path = temp.join(ARCHIVE);
    let requested = env.get("OMEGA_RESTORE_RELEASE").map_or("", String::as_str);
    for source in ["Actions", "Release"] {
        let result = if source == "Actions" {
            if !requested.is_empty() {
                continue;
            }
            actions(run, env, &path, key)
        } else {
            previous(run, env, key, temp, requested).map(|zip| (zip, true))
        }
        .and_then(|(zip, cargo)| {
            let stage = tempfile::tempdir_in(root)?;
            extract(zip, stage.path(), cargo)?;
            Ok((stage, cargo))
        });
        match result {
            Ok((stage, cargo)) => {
                activate(stage.path(), root, cargo)?;
                println!("CI build restored from {source} in {:?}", start.elapsed());
                let source = if cargo {
                    source
                } else {
                    println!("Cargo inputs changed; retaining the freshly built driver.");
                    "ActionsLean"
                };
                return append(env, "GITHUB_OUTPUT", &format!("source={source}"));
            }
            Err(e) if !requested.is_empty() => {
                return Err(e.context("required release restore failed"));
            }
            Err(e) => eprintln!("CI build {source} miss: {e:#}"),
        }
    }
    println!("Cold CI build after {:?}", start.elapsed());
    append(env, "GITHUB_OUTPUT", "source=cold")
}
