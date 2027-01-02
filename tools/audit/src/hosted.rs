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

pub fn merge_subtree(source_dir: bool, target_dir: bool, linked: bool) -> (merge: bool)
    ensures merge == (source_dir && target_dir && !linked),
{
    source_dir && target_dir && !linked
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use pathdiff::diff_paths;
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Write};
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
// verus-boundary f4e08c68cc8b1ea2e810089fe4eb6a69fd09494fdb9023b35d96dee336d9b627 Name the foundation modules whose compiled module is on disk.
pub fn compiled_modules(source: &Path) -> Result<Vec<String>> {
    let mut names = Vec::new();
    for file in foundation_files(source)? {
        if file.extension().is_some_and(|ext| ext == "olean") {
            let name = file.strip_prefix(source)?.with_extension("");
            names.push(text(name).replace(std::path::MAIN_SEPARATOR, "."));
        }
    }
    Ok(names)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 83065b6249788792f13ed037d8ff479fe5f9d1235f3140172fc4b5e57ef3f325 Link sibling libraries into a projection without overwriting existing paths.
pub fn link_other_roots(source: &Path, target: &Path) -> Result<()> {
    if source.is_dir() {
        for item in fs::read_dir(source)? {
            let entry = item?;
            let name = entry.file_name();
            if !foundation(&name.to_string_lossy()) {
                link_missing(&entry.path(), &target.join(name))?;
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2678efab5a9b4774fb6c15ea2ae3ec0fa552ee8169aab9d4c182ce35026eb6e7 Merge missing compiler files without following projected directory links.
fn link_missing(source: &Path, target: &Path) -> Result<()> {
    if merge_subtree(source.is_dir(), target.is_dir(), target.is_symlink()) {
        for item in fs::read_dir(source)? {
            let entry = item?;
            link_missing(&entry.path(), &target.join(entry.file_name()))?;
        }
    } else {
        let link = diff_paths(source, target.parent().context("missing parent")?)
            .context("non-relative link")?;
        match symlink(link, target) {
            Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e.into()),
            _ => {}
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
// verus-boundary ea9d3bdf9d4a3b0a9e16eb83a7a206f45c81310443c6e3f8014edd4fae95ad0e Invoke the Lean projector and copy or link unchanged compiler outputs.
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
        let _ = writeln!(
            io::stderr(),
            "Hosted Lean projection started for {} modules from {}",
            owners.len(),
            source.display()
        );
        command.extend(owners);
        run(&command, None)?;
        let _ = writeln!(io::stderr(), "Hosted Lean projection completed");
    }
    fill_projection(source, target, parts, snapshot)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5596b35c85de6daa4d0d4e0bbfab4034bc5499731266edc9ea6b29b1bbbfe608 Materialize missing foundation facets without overwriting projected compiler files.
fn fill_projection(source: &Path, target: &Path, parts: &[PathBuf], snapshot: bool) -> Result<()> {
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
// verus-boundary 5c374becb32a7c24d971499c6283aa8c3be14649ab4f113344cbca3b78550b2f Reconnect an admitted projection to its own exact isolated library.
pub fn restore_view(source: &Path, target: &Path) -> Result<()> {
    ensure!(target.symlink_metadata()?.is_dir(), "missing admitted Hosted projection");
    fill_projection(source, target, &foundation_files(source)?, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 672524d784dea3ced230f4fea4d24949268d1ec727dbf53b0f9b22bb37232d7b Hash projector sources and exact Lean library artifacts.
pub fn fingerprint(source: &Path, parts: &[PathBuf]) -> Result<String> {
    let mut hash = Sha256::new();
    for f in [
        GENERATOR,
        "lean-toolchain",
        "src/OmegaChecks/InitPort/HostedProjection.lean",
        "src/OmegaChecks/InitPort/HostedBitwise.lean",
        "src/OmegaChecks/InitCompiler/HostedLexDefault.lean",
        "src/OmegaChecks/InitCompiler/TerminationSyntax.lean",
        "src/OmegaChecks/InitCompiler/BinderSyntax.lean",
        "src/OmegaChecks/InitCompiler/ExplicitBinderSyntax.lean",
        "src/OmegaChecks/InitCompiler/ExtraTacticSyntax.lean",
        "src/OmegaChecks/InitCompiler/ListLiteralSyntax.lean",
        "src/OmegaChecks/InitCompiler/OperatorSyntax.lean",
        "src/OmegaChecks/InitCompiler/ArrayPermSyntax.lean",
        "src/OmegaChecks/InitCompiler/SubarraySyntax.lean",
        "src/OmegaChecks/InitCompiler/RangeSyntax.lean",
        "src/OmegaChecks/InitCompiler/PolymorphicRangeSyntax.lean",
        "src/OmegaChecks/InitCompiler/SimprocSyntax.lean",
        "src/OmegaChecks/InitCompiler/HostedBitVec.lean",
        "src/OmegaChecks/InitCompiler/HostedInterpolation.lean",
        "src/OmegaChecks/InitCompiler/AutoParam.lean",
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
// verus-boundary a2c74e53ea028a7b94d4fb3d9362369c9f6539c98885ce671494740a83867229 Publish the staged projection with a filesystem rename after fingerprint validation.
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
        match fs::rename(stage.path(), &target) {
            Err(e) if !target.is_dir() => return Err(e.into()),
            _ => {}
        }
    }
    link_other_roots(source, &target)?;
    Ok(target)
}
