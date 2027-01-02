//! Reusable compiler outputs only. Audit verdicts have their own trust policy.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn may_publish(repository: bool, dev: bool, event: bool, full: bool, affected: bool) -> (ok: bool)
    ensures ok == (repository && dev && event && (full || affected)),
{
    repository && dev && event && (full || affected)
}

// `stem` is the path of an output up to the first dot of its file name.
pub fn output_of(stem: &[u8], module: &[u8]) -> (own: bool)
    ensures own == (module.len() < stem.len() && stem@[stem.len() - module.len() - 1] == 47
        && stem@.subrange(stem.len() - module.len(), stem.len() as int) == module@),
{
    if module.len() >= stem.len() { return false; }
    let start = stem.len() - module.len();
    if stem[start - 1] != b'/' { return false; }
    let mut i = 0usize;
    while i < module.len()
        invariant i <= module.len(), start + module.len() == stem.len(),
            forall|j: int| 0 <= j < i ==> stem@[start + j] == #[trigger] module@[j],
        decreases module.len() - i,
    {
        if stem[start + i] != module[i] {
            proof {
                let tail = stem@.subrange(start as int, stem.len() as int);
                assert(tail[i as int] == stem@[start + i]);
                assert(tail[i as int] != module@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    assert(stem@.subrange(start as int, stem.len() as int) =~= module@);
    true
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

pub fn release_key_matches(
    named: bool, same_source: bool, current: bool, historical: bool,
) -> (ok: bool)
    ensures ok == (current || (named && same_source && historical)),
{
    current || (named && same_source && historical)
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
const SCHEMA: &str = "omega-ci-build/linux-x86_64/v1";
#[cfg(not(verus_keep_ghost))]
const ROOTS: [&str; 3] = [
    ".lake/build",
    "checks/mathlib/.lake/build",
    "tools/ci/target",
];
#[cfg(not(verus_keep_ghost))]
const REPORTS: &str = ".lake/build/omega-checks";
// The more specific source directory comes first.
#[cfg(not(verus_keep_ghost))]
const LIBRARY_ROOTS: [&str; 2] = [
    ".lake/build/omega-strict/lib/lean/OmegaMath.olean",
    "checks/mathlib/.lake/build/lib/lean/OmegaMath.olean",
];
#[cfg(not(verus_keep_ghost))]
const LEAN_ROOTS: [&str; 4] = ["checks/mathlib/src/", "checks/mathlib/", "src/", "strict/"];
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

// The archive, whether its Cargo outputs fit the checkout, and the producing commit.
#[cfg(not(verus_keep_ghost))]
type Found = (Reader, bool, String);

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
pub fn fixture(path: &Path, source: &str, run: u64, attempt: u64, key: &str) -> Result<()> {
    let mut zip = ZipWriter::new(fs::File::create(path)?);
    zip.set_comment(
        Origin {
            source: source.into(),
            run,
            attempt,
            key: key.into(),
        }
        .comment(),
    )?;
    for root in ROOTS {
        zip.start_file(format!("{root}/output"), SimpleFileOptions::default())?;
        zip.write_all(b"compiled")?;
    }
    zip.start_file(format!("{}/Gone.olean", ROOTS[0]), SimpleFileOptions::default())?;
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

// verus-boundary 3a1e548b7af960f0d3115463568e0dcff07e9997b53766ba5f93020b3a341c6a Reads workflow inputs and publishes the completed ZIP and its digest.
#[cfg(not(verus_keep_ghost))]
pub(super) fn pack(root: &Path, path: &Path, env: &Env) -> Result<()> {
    let start = Instant::now();
    let full = required(env, "OMEGA_FULL_OUTCOME")? == "success";
    ensure!(
        may_publish(
            required(env, "GITHUB_REPOSITORY")? == release::REPO,
            required(env, "GITHUB_REF")? == "refs/heads/dev",
            matches!(
                required(env, "GITHUB_EVENT_NAME")?,
                "push" | "workflow_dispatch"
            ),
            full,
            required(env, "OMEGA_AFFECTED_OUTCOME")? == "success"
        ),
        "only a successful dev check may stage a CI build"
    );
    // An archive without the whole library would replace a better one in later searches.
    if !full && !LIBRARY_ROOTS.iter().all(|file| root.join(file).is_file()) {
        println!("The affected checks did not build the whole library; keeping the previous archive.");
        return Ok(());
    }
    let build = if full {
        &release::FULL
    } else {
        &release::AFFECTED
    };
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
    if !full {
        fs::write(path.with_extension("json"), origin.comment())?;
    }
    append(
        env,
        "GITHUB_OUTPUT",
        &format!("{}={}{}-{hash}", build.output, build.prefix, origin.attempt),
    )?;
    println!(
        "Staged {count} CI files, {bytes} bytes into {size} bytes, {digest}, {:?}",
        start.elapsed()
    );
    Ok(())
}

// verus-boundary 9a12e51fa0b984651c48da8e4c6a25adc97b9e80476f74d6ee70a987633cb99d Decodes ZIP paths, modes and sizes and copies admitted files to staging.
#[cfg(not(verus_keep_ghost))]
fn extract(mut zip: Reader, dest: &Path, cargo: bool, deleted: &[String]) -> Result<()> {
    ensure!(!zip.has_duplicate_names(), "duplicate ZIP entries");
    let mut used = 0;
    let mut stale = 0;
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
        if path.starts_with(ROOTS[2]) {
            if !cargo {
                continue;
            }
        } else if of_deleted(&path, deleted) {
            stale += 1;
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
    if !deleted.is_empty() {
        println!(
            "Left out {stale} outputs of {} deleted modules.",
            deleted.len()
        );
    }
    Ok(())
}

// verus-boundary 50381e37e4205f363b664c58e0700a619d83a96000da67e2a3f131625b32dcab Runs Git between the producing commit and the checkout and maps deleted source files to module paths.
#[cfg(not(verus_keep_ghost))]
fn deleted_modules(run: &mut Run<'_>, source: &str) -> Result<Vec<String>> {
    let paths = checked(
        run,
        Command::new("git").args([
            "diff",
            "--no-renames",
            "--diff-filter=D",
            "--name-only",
            "-z",
            source,
            "HEAD",
            "--",
            "src",
            "strict",
            "checks/mathlib",
        ]),
        b"",
    )?;
    Ok(std::str::from_utf8(&paths)?
        .split_terminator('\0')
        .filter_map(|path| path.strip_suffix(".lean"))
        .map(|path| {
            LEAN_ROOTS
                .iter()
                .find_map(|root| path.strip_prefix(root))
                .unwrap_or(path)
                .to_owned()
        })
        .collect())
}

// verus-boundary ec0cee589b7ee2728b0808f417574ba1a4ab2c5645fdc55861e8057d49f3e3a5 Splits an archive path at the first dot of its file name and passes the bytes to output_of.
#[cfg(not(verus_keep_ghost))]
fn of_deleted(path: &Path, deleted: &[String]) -> bool {
    let (Some(path), Some(name)) = (path.to_str(), path.file_name().and_then(|n| n.to_str()))
    else {
        return false;
    };
    let suffix = name.split_once('.').map_or(0, |(_, rest)| rest.len() + 1);
    let stem = &path.as_bytes()[..path.len() - suffix];
    deleted
        .iter()
        .any(|module| output_of(stem, module.as_bytes()))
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

// verus-boundary 6419632dba2ca764847eae672dc74b89ecb128cadfe7f65ae3572c126da37c98 Reads immutable Git input rows and seeds the archive key with the runner identity.
#[cfg(not(verus_keep_ghost))]
fn key_inputs(run: &mut Run<'_>, env: &Env, source: &str) -> Result<(Sha256, String)> {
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
    Ok((hash, String::from_utf8(tree)?))
}

// verus-boundary 8f8fefbecc10321ee5d1eb719b3f3a556b4a1daca16607f63dd8bf22ac227e2d Recomputes the published historical key from its original Git inputs.
#[cfg(not(verus_keep_ghost))]
fn historical_key(run: &mut Run<'_>, env: &Env, source: &str) -> Result<String> {
    let (mut hash, tree) = key_inputs(run, env, source)?;
    for row in tree.split_terminator('\0') {
        let (meta, path) = row.split_once('\t').context("invalid git tree entry")?;
        let input = if path.ends_with(".lean") && meta.starts_with("100644 blob ") {
            path
        } else {
            row
        };
        hash.update(input);
        hash.update([0]);
    }
    Ok(format!("{:x}", hash.finalize()))
}

// Cargo uses mtimes, so its inputs need exact blob identities. Lake compares the contents
// of the modules it is asked for, and a restore leaves out the outputs of modules deleted since.
// verus-boundary 820dbfe08b5e0c2dafcf357a6565f67ab220fdc3beed13585514bc88a58f3000 Hashes fixed Git inputs for the full archive and the Lake compiler outputs, using the root Lake settings in place of their blob.
#[cfg(not(verus_keep_ghost))]
fn keys(run: &mut Run<'_>, env: &Env, source: &str) -> Result<(String, String)> {
    let (mut hash, tree) = key_inputs(run, env, source)?;
    let mut compiler = hash.clone();
    let config = version_scope::root_config(run, source)?
        .and_then(|config| version_scope::compiler_config(&config))
        .map(|config| format!("lakefile.toml\t{config}"));
    for row in tree.split_terminator('\0') {
        let (meta, path) = row.split_once('\t').context("invalid git tree entry")?;
        let module = path.ends_with(".lean")
            && !path.starts_with("tools/")
            && meta.starts_with("100644 blob ");
        if module || path.ends_with(".md") {
            continue;
        }
        let input = if path == "lakefile.toml" {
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
                || path.ends_with(".lean")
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

// verus-boundary ff03d8d97ac247a54938902a741d7b96bf75d1e32ddb17c81f9446d64e65d435 Publishes the two compiler archive keys as step outputs.
#[cfg(not(verus_keep_ghost))]
pub(super) fn build_key(run: &mut Run<'_>, env: &Env) -> Result<()> {
    let (key, compiler) = keys(run, env, "HEAD")?;
    append(env, "GITHUB_OUTPUT", &format!("key={key}"))?;
    append(env, "GITHUB_OUTPUT", &format!("compiler={compiler}"))?;
    Ok(())
}

// verus-boundary d3c7e8dad453aeece7c5b3d87761600ab58358e2ae9845ca3908e48c662cd32f Matches ZIP metadata and digest against the successful Actions run and artifact.
#[cfg(not(verus_keep_ghost))]
fn actions(run: &mut Run<'_>, env: &Env, path: &Path, key: &str) -> Result<Found> {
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
    let builds = [&release::FULL, &release::AFFECTED];
    let (build, name) = release::cache_artifact(run, origin.run, origin.attempt, &builds)?;
    release::check_run(run, origin.run, origin.attempt, &origin.source, build)?;
    let digest = release::digest(path)?;
    let expected = format!(
        "{}{}-{}",
        build.prefix,
        origin.attempt,
        digest.strip_prefix("sha256:").context("missing SHA-256")?
    );
    ensure!(name == expected, "Actions cache digest mismatch");
    Ok((zip, cargo, origin.source))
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

// verus-boundary 21ff1f9e01bef0c5f447bf7d8628c613c41d8a6b9656844a3bc3abcca6064782 Reads published manifests in date order and validates the matching ZIP against its tag.
#[cfg(not(verus_keep_ghost))]
fn previous(
    run: &mut Run<'_>,
    env: &Env,
    key: &str,
    temp: &Path,
    requested: &str,
) -> Result<Found> {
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
        let named = !requested.is_empty();
        if !named && m["ci_cache_key"] != key {
            continue;
        }
        let tag = item["tag_name"].as_str().context("missing release tag")?;
        let source = oid(m["source"].as_str().context("missing manifest source")?)?;
        let published_key = m["ci_cache_key"].as_str().context("missing manifest key")?;
        let current = published_key == key;
        let same_source = named
            && !current
            && capture(run, "git", &["rev-parse", "--verify", "HEAD"])? == source;
        let historical = same_source && historical_key(run, env, source)? == published_key;
        let run_id = m["ci_run"].as_u64().context("missing manifest run")?;
        let attempt = m["ci_attempt"]
            .as_u64()
            .context("missing manifest attempt")?;
        ensure!(
            can_restore(
                m["repository"] == release::REPO
                    && release_key_matches(named, same_source, current, historical),
                asset["digest"].is_string() && m["assets"][ARCHIVE] == asset["digest"],
                release::tag_commit(run, tag)?.as_deref() == Some(source)
            ),
            "release identity or digest mismatch"
        );
        download(run, env, asset, &archive, MAX_ZIP)?;
        let (zip, origin) = open(&archive)?;
        ensure!(
            origin.key == published_key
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
        return Ok((zip, true, origin.source));
    }
    bail!("no compatible published CI cache")
}

// verus-boundary f9333933643f18b8ac970abc4fe07d77bce756b41c57c36182b999429bf9706f Tries the Actions and release transports and installs a verified build or reports a miss.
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
            previous(run, env, key, temp, requested)
        }
        .and_then(|(zip, cargo, producer)| {
            let deleted = deleted_modules(run, &producer)?;
            let stage = tempfile::tempdir_in(root)?;
            extract(zip, stage.path(), cargo, &deleted)?;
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
