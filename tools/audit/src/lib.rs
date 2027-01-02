#[cfg(not(verus_keep_ghost))]
use anyhow::{Context, Result, bail, ensure};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap as Map, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
pub type Set = BTreeSet<String>;
#[cfg(not(verus_keep_ghost))]
pub type Graph = Map<String, Set>;
#[cfg(not(verus_keep_ghost))]
pub type Sources = Map<String, PathBuf>;
#[cfg(not(verus_keep_ghost))]
pub type Environment = Map<String, String>;
#[cfg(not(verus_keep_ghost))]
pub(crate) type Names = Vec<String>;

#[macro_use]
mod process;
#[cfg(not(verus_keep_ghost))]
use process::*;
#[cfg(not(verus_keep_ghost))]
pub use process::{Failure, audit_environment, print_env0};
mod cache;
mod check;
mod comparison_native;
mod hosted;
mod lake;
mod policy;
mod portable;
mod probes;
mod scope;
mod strict_cache;
#[cfg(not(verus_keep_ghost))]
pub use check::{entry, root_native_environment};
#[cfg(not(verus_keep_ghost))]
pub use hosted::{Fingerprint, link_other_roots, make_view, restore_view, source_fingerprint};
#[cfg(not(verus_keep_ghost))]
pub use lake::{isolated, library_mathlib_only};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3eaacda3a1dcbfee4c6109a7f98d9f67dd0d5fc46850d18db96dbb9c069dab66 Encode the SHA-256 digest used by cache records and generation filenames.
fn sha(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes.as_ref()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 61a1d49da66b89d56f01dcdf937f0253416ae96bbc01cac929fb5b86c39c73f2 Enumerate regular files in a compiler or input directory.
fn files(root: &Path) -> Result<Vec<PathBuf>> {
    if !root.exists() {
        return Ok(vec![]);
    }
    let mut files = Vec::new();
    for entry in walkdir::WalkDir::new(root) {
        let entry = entry?;
        if entry.path().is_file() {
            files.push(entry.into_path())
        }
    }
    files.sort();
    Ok(files)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6b42b9da73d7ea7e07a16ec271623a5b18ec2e727161cd30c649972cbc1890b9 Read Cargo's compile-time manifest directory for a source checkout.
fn checkout() -> &'static Path {
    #[cfg(test)]
    if let Some(root) = tests::CHECKOUT.get() {
        return root;
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 97e310fc8b9049f14aea52f6cf251d117b8817c778a7a3daa1a53aceb10d5c7b Resolve a checkout-relative OS path.
fn path(relative: impl AsRef<Path>) -> PathBuf {
    checkout().join(relative)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 680869d73f1c0adca743dd981b27f25df6f23bad4a895d9aae874d921f703b5a Encode OS paths for the UTF-8 Lean command protocol.
fn text(p: impl AsRef<Path>) -> String {
    p.as_ref().to_string_lossy().into_owned()
}
#[cfg(not(verus_keep_ghost))]
use policy::{basis, foundation, root};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 84a000a4f6068cfc3c2b7a0e5a7341055c9ec174a7ea7eaa31b631b1dbfb1c1d Translate a dotted Lean module and facet into its artifact path.
fn at(base: &Path, name: &str, extension: &str) -> PathBuf {
    base.join(name.replace('.', "/")).with_extension(extension)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 92efcbdee12691aaa57ffe47668c16f1e99928eebf01bcc67bbf5947417fbaba Read compiler inputs with path-specific I/O errors.
fn bytes(path: impl AsRef<Path>) -> Result<Vec<u8>> {
    let p = path.as_ref();
    fs::read(p).with_context(|| format!("reading {}", p.display()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9d8e618e8fb97cc9c0b79837e37cb5aefe200f95619ebd5d57aa82967408dc12 Read and deserialize a JSON file from disk.
fn json<T: serde::de::DeserializeOwned>(p: impl AsRef<Path>) -> Result<T> {
    Ok(serde_json::from_slice(&bytes(p)?)?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b602dc141f6be01fc1ad2af1ea3c0e036f82e6dec755e3861f4de6239d58b28c Stage bytes on the destination volume and preserve existing mode bits before rename.
fn write_atomic(p: &Path, data: &[u8]) -> Result<()> {
    use std::io::Write;
    let parent = p.parent().context("missing parent")?;
    fs::create_dir_all(parent)?;
    let mut temporary = tempfile::NamedTempFile::new_in(parent)?;
    temporary.write_all(data)?;
    if let Ok(metadata) = fs::metadata(p) {
        temporary
            .as_file()
            .set_permissions(metadata.permissions())?
    }
    temporary.persist(p)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub use scope::{closure, import_graph};
// Verify the binary's exit policy alongside library decisions.
#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
mod cli;
#[cfg(any(test, verus_keep_ghost))]
mod tests;
