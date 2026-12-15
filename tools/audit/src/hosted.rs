use super::*;
use pathdiff::diff_paths;
use std::io;
use std::os::unix::{
    ffi::OsStrExt,
    fs::{MetadataExt, symlink},
};

const GENERATOR: &str = "src/OmegaChecks/InitPort/Hosted.lean";
const ROOTS: [&str; 3] = ["OmegaInit", "OmegaMathlib", "OmegaMath"];
const PARTS: [&str; 6] = [
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
    ".ilean",
];

#[derive(Debug, PartialEq, Eq, Clone)]
pub struct Fingerprint {
    pub digest: [u8; 32],
    inode: u64,
    ctime: (i64, i64),
}

// verus-boundary 558da6f5af2c56688f28beb26a67683ba11293174ed80f1ee8a116afabd2842b Read artifact bytes and POSIX inode and change times from one descriptor.
pub fn source_fingerprint(file: &Path) -> Result<Fingerprint> {
    let mut f = fs::File::open(file).with_context(|| format!("opening {}", file.display()))?;
    let mut hash = Sha256::new();
    io::copy(&mut f, &mut hash)?;
    let meta = f.metadata()?;
    Ok(Fingerprint {
        digest: hash.finalize().into(),
        inode: meta.ino(),
        ctime: (meta.ctime(), meta.ctime_nsec()),
    })
}

// verus-boundary 0a88019ea01b30b092b69c67b8fc9028c084c0360c43873cf4412373221be183 Enumerate the six Lean artifact kinds under foundation roots.
pub fn foundation_files(source: &Path) -> Result<Vec<PathBuf>> {
    if !source.exists() {
        return Ok(vec![]);
    }
    let mut paths = Vec::new();
    for item in fs::read_dir(source)? {
        let p = item?.path();
        let name = p.file_name().unwrap().to_string_lossy();
        if ROOTS.contains(&name.as_ref()) || p.is_file() && ROOTS.contains(&root(&name)) {
            paths.extend(files(&p)?.into_iter().filter(|f| {
                PARTS
                    .iter()
                    .any(|ext| f.as_os_str().as_bytes().ends_with(ext.as_bytes()))
            }));
        }
    }
    paths.sort();
    Ok(paths)
}

// verus-boundary b9591be5513c672ad8529ac730bbb48ed5c1d59274a6ae32b7d3a6569d5d6722 Link sibling libraries into a projection without overwriting existing paths.
pub fn link_other_roots(source: &Path, target: &Path) -> Result<()> {
    if source.is_dir() {
        for item in fs::read_dir(source)? {
            let entry = item?;
            let name = entry.file_name();
            if !ROOTS.contains(&root(&name.to_string_lossy())) {
                let link = diff_paths(entry.path(), target).context("non-relative link")?;
                if let Err(e) = symlink(link, target.join(name))
                    && e.kind() != io::ErrorKind::AlreadyExists
                {
                    return Err(e.into());
                }
            }
        }
    }
    Ok(())
}

// verus-boundary 0fd54642c6887cf890c2f3f803e871f9248feed6d16cf10ec53cc91f52696bcc Resolve the on-disk projection inputs used by InitPort.
pub fn make_view(source: &Path, target: &Path) -> Result<()> {
    project(source, target, &foundation_files(source)?, false)
}

// verus-boundary 8f20a856d22385396279aef2cb756b6a359bc2e5c35f4f74b131202c7059907f Invoke the Lean projector and copy or link unchanged compiler outputs.
pub fn project(source: &Path, target: &Path, parts: &[PathBuf], snapshot: bool) -> Result<()> {
    fs::create_dir_all(target)?;
    let mut owners = vec![];
    for file in parts {
        if file.extension().is_some_and(|ext| ext == "olean") {
            owners.push(text(file.strip_prefix(source)?.with_extension("")).replace('/', "."))
        }
    }
    if !owners.is_empty() {
        run(
            &argv!["lake", "build", "+OmegaChecks.InitPort.HostedProjection"],
            None,
        )?;
        let mut command = args![
            "lake",
            "env",
            "lean",
            "--run",
            path(GENERATOR),
            source,
            target
        ];
        command.extend(owners);
        run(&command, None)?;
    }
    for file in parts {
        let dst = target.join(file.strip_prefix(source)?);
        if dst.exists() {
            continue;
        }
        let parent = dst.parent().unwrap();
        fs::create_dir_all(parent)?;
        if snapshot {
            fs::copy(file, dst)?;
        } else {
            symlink(
                diff_paths(file, parent).context("non-relative projection")?,
                dst,
            )?;
        }
    }
    Ok(())
}

// verus-boundary 269c7b3ccb27a7f1efc154235d6155e86afe90d4992d3423cfd2c4b89970da4e Hash projector sources and exact Lean library artifacts.
pub fn fingerprint(source: &Path, parts: &[PathBuf]) -> Result<String> {
    let mut hash = Sha256::new();
    for f in [
        GENERATOR,
        "lean-toolchain",
        "src/OmegaChecks/InitPort/HostedProjection.lean",
        "src/OmegaChecks/InitPort/HostedBitwise.lean",
        "src/OmegaChecks/InitCompiler/CompilerMarkers.lean",
        "src/OmegaChecks/Interface.lean",
        "src/OmegaChecks/Interface/Equations.lean",
    ] {
        hash.update(bytes(path(f))?);
    }
    for f in parts {
        hash.update(f.strip_prefix(source)?.as_os_str().as_bytes());
        hash.update([0]);
        hash.update(source_fingerprint(f)?.digest);
    }
    Ok(format!("{:x}", hash.finalize()))
}

// verus-boundary ee0ee8ec83e7aca0a925ef6c4949e7eb5852e83c52bbee84f8cfe8629f1d3807 Publish the staged projection with a filesystem rename after fingerprint validation.
pub fn cached_view(source: &Path) -> Result<PathBuf> {
    let cache = path(".lake/omega-hosted");
    fs::create_dir_all(&cache)?;
    let parts = foundation_files(source)?;
    let key = fingerprint(source, &parts)?;
    let target = cache.join(&key);
    if !target.is_dir() {
        let stage = tempfile::tempdir_in(&cache)?;
        project(source, stage.path(), &parts, true)?;
        ensure!(
            key == fingerprint(source, &foundation_files(source)?)?,
            "isolated inputs changed during hosted projection"
        );
        if let Err(e) = fs::rename(stage.path(), &target)
            && !target.is_dir()
        {
            return Err(e.into());
        }
    }
    link_other_roots(source, &target)?;
    Ok(target)
}
