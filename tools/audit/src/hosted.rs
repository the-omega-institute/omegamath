#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn include_source(known_root: bool, is_file: bool, known_prefix: bool) -> (include: bool)
    ensures include == (known_root || (is_file && known_prefix)),
{
    known_root || (is_file && known_prefix)
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use pathdiff::diff_paths;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::{
    ffi::OsStrExt,
    fs::{MetadataExt, symlink},
};

#[cfg(not(verus_keep_ghost))]
const GENERATOR: &str = "src/OmegaChecks/InitPort/Hosted.lean";
#[cfg(not(verus_keep_ghost))]
const PARTS: [&str; 6] = [
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
    ".ilean",
];

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct Fingerprint {
    pub digest: [u8; 32],
    inode: u64,
    ctime: (i64, i64),
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 392d053d84b54cbbaf3fa60cd6a5bc38cdfedbb73cfc552ac17de7e9cfd04b4e Read artifact bytes and POSIX inode and change times from one descriptor.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary c5180cd588b8718747011e339ab142872f7db3aa240a9e792b7d64b967a875df Enumerate the six Lean artifact kinds under foundation roots.
pub fn foundation_files(source: &Path) -> Result<Vec<PathBuf>> {
    if !source.exists() {
        return Ok(vec![]);
    }
    let mut paths = Vec::new();
    for item in fs::read_dir(source)? {
        let p = item?.path();
        let name = p.file_name().unwrap().to_string_lossy();
        let known_root = policy::is_foundation(&name);
        let is_file = !known_root && p.is_file();
        if include_source(known_root, is_file, is_file && foundation(&name)) {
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9560b9101e02704531942ccc5241da87608481cea3db85c0e6791f6b4dfcdf32 Link sibling libraries into a projection without overwriting existing paths.
pub fn link_other_roots(source: &Path, target: &Path) -> Result<()> {
    if source.is_dir() {
        for item in fs::read_dir(source)? {
            let entry = item?;
            let name = entry.file_name();
            if !foundation(&name.to_string_lossy()) {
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 43c7f4824b66862c3743da1e60c6e92000f508b5792e288ca7a74ec4ea916e5e Resolve the on-disk projection inputs used by InitPort.
pub fn make_view(source: &Path, target: &Path) -> Result<()> {
    project(source, target, &foundation_files(source)?, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 13ac42bbaccc9a076d017f9d2ad3fe28a5e0a6d1f73cb3f65f9e193594d4fa63 Invoke the Lean projector and copy or link unchanged compiler outputs.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 145bbb864ac1a21f709e0157786c440098df823eb0ea3c492d41b17afbeff816 Hash projector sources and exact Lean library artifacts.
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

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2a3ea38ebafd43384830e6cc804a14f60b768f35c3e32ab3303aa371e3c7cd7c Publish the staged projection with a filesystem rename after fingerprint validation.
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
