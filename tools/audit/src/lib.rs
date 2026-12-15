use anyhow::{Context, Result, bail, ensure};
use std::collections::{BTreeMap as Map, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
pub type Set = BTreeSet<String>;
pub type Graph = Map<String, Set>;
pub type Sources = Map<String, PathBuf>;
pub type Environment = Map<String, String>;
pub(crate) type Names = Vec<String>;

#[macro_use]
mod process;
use process::*;
pub use process::{Failure, audit_environment};
mod cache;
mod check;
mod hosted;
mod lake;
mod policy;
mod portable;
mod probes;
mod scope;
pub use check::entry;
pub use hosted::{Fingerprint, link_other_roots, make_view, source_fingerprint};
pub use lake::library_mathlib_only;
use sha2::{Digest, Sha256};
// verus-boundary aaf0beee6e8ea6d2a29f630bc6e590bf982f0f458c0b2ae8a700dc401d730684 Encode the SHA-256 digest used by cache records and generation filenames.
fn sha(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes.as_ref()))
}
// verus-boundary dc7b57fb39176cdc3d66d31ff5368a7fb17721291a6e4aa1d8f775d14b989581 Enumerate regular files in a compiler or input directory.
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

// verus-boundary c3c913755092f61077b09ed38a32cd77832cbb4e49296ebbc18c4e303b04ac9d Read Cargo's compile-time manifest directory for a source checkout.
fn checkout() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}
// verus-boundary 20386d09fc13bb939c8e821c3df88f0be596ce07fde3ec408749ae5c18ab98a8 Resolve a checkout-relative OS path.
fn path(relative: impl AsRef<Path>) -> PathBuf {
    checkout().join(relative)
}
// verus-boundary 8c51988a9093b8e423c3d2a72c4190cdce2ca279eb7265858c53c95afae9bdc8 Encode OS paths for the UTF-8 Lean command protocol.
fn text(p: impl AsRef<Path>) -> String {
    p.as_ref().to_string_lossy().into_owned()
}
use policy::{basis, foundation, root};
// verus-boundary 9fde904a6c5ef97816207126586834ec73de6f468b8c3975efb52b58c694b7ea Translate a dotted Lean module and facet into its artifact path.
fn at(base: &Path, name: &str, extension: &str) -> PathBuf {
    base.join(name.replace('.', "/")).with_extension(extension)
}
// verus-boundary ebbad3c4a090fbfaead52417cd08664af3b58e085f6c3c64997684962e4561d4 Read compiler inputs with path-specific I/O errors.
fn bytes(path: impl AsRef<Path>) -> Result<Vec<u8>> {
    let p = path.as_ref();
    fs::read(p).with_context(|| format!("reading {}", p.display()))
}
// verus-boundary bbf01e9e7d72bb48e96d2dba0626a6c315c0eea77d6a6693d230276d63f2b0d8 Read and deserialize a JSON file from disk.
fn json<T: serde::de::DeserializeOwned>(p: impl AsRef<Path>) -> Result<T> {
    Ok(serde_json::from_slice(&bytes(p)?)?)
}
// verus-boundary b31adf5045a7ee7da650a98a9201d26a9cd717f6fa75d11878619b59f8e4f073 Stage bytes on the destination volume and preserve existing mode bits before rename.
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

pub use scope::{closure, import_graph};
#[cfg(test)]
mod tests;
