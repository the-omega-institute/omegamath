#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn library_version_only(paths: &str, remaining: usize) -> (only: bool)
    ensures only == (paths@ == "lakefile.toml\0"@ && remaining == 0),
{
    paths == "lakefile.toml\0" && remaining == 0
}

}

#[cfg(not(verus_keep_ghost))]
use super::*;

// verus-boundary 3f215fe8dd85a8dcfdebb7172e9122179f8c9c98f4a5a32ec9f8022cda19aff8 Parses the fixed Lake configuration and identifies its canonical top-level version line.
#[cfg(not(verus_keep_ghost))]
fn version_line(config: &str) -> Option<String> {
    let table = toml::from_str::<toml::Table>(config).ok()?;
    let version = table.get("version")?.as_str()?;
    let parts: Vec<_> = version.split('.').collect();
    if parts.len() != 3
        || !parts.iter().all(|part| {
            !part.is_empty()
                && part.bytes().all(|b| b.is_ascii_digit())
                && (part.len() == 1 || !part.starts_with('0'))
        })
    {
        return None;
    }
    Some(format!("version = \"{version}\"\n"))
}

// verus-boundary 466c89968005080c60aafa5ffebfcb08f78351f1082e6ae5b0c5a43850232e5f Parses the Lake configuration and encodes every setting except the top-level package version, which Lake does not use for compilation.
#[cfg(not(verus_keep_ghost))]
pub(super) fn compiler_config(config: &str) -> Option<String> {
    let mut table = toml::from_str::<toml::Table>(config).ok()?;
    table.remove("version");
    serde_json::to_string(&table).ok()
}

// verus-boundary 094e9007b6f30a87c29ffaa1f5bc8ac19927a35232ac162eba3a40e8ab626737 Reads the non-executable Lake configuration blob from each immutable Git endpoint.
#[cfg(not(verus_keep_ghost))]
pub(super) fn root_config(run: &mut Run<'_>, commit: &str) -> Result<Option<String>> {
    let entry = checked(
        run,
        Command::new("git").args(["ls-tree", "-z", commit, "--", "lakefile.toml"]),
        b"",
    )?;
    if !entry.starts_with(b"100644 blob ") || !entry.ends_with(b"\tlakefile.toml\0") {
        return Ok(None);
    }
    let config = checked(
        run,
        Command::new("git").args(["show", &format!("{commit}:lakefile.toml")]),
        b"",
    )?;
    Ok(String::from_utf8(config).ok())
}

// verus-boundary 9dc2ca333bfff9407e3e3f89188523921dc636644bfbe39e408f00c7cd13dfc8 Compares the Git endpoint bytes and filters only a verified version update from the audit scope.
#[cfg(not(verus_keep_ghost))]
pub(super) fn audit_paths(run: &mut Run<'_>, base: &str, candidate: &str, changed: &[u8]) -> Result<Vec<u8>> {
    let paths = changed.split_inclusive(|&byte| byte == 0);
    if !paths.clone().any(|path| path == b"lakefile.toml\0") {
        return Ok(changed.to_vec());
    }
    let Some(before) = root_config(run, base)? else {
        return Ok(changed.to_vec());
    };
    let Some(after) = root_config(run, candidate)? else {
        return Ok(changed.to_vec());
    };
    let (Some(old), Some(new)) = (version_line(&before), version_line(&after)) else {
        return Ok(changed.to_vec());
    };
    let only_version = old != new
        && before.match_indices(&old).any(|(offset, _)| {
            (offset == 0 || before.as_bytes()[offset - 1] == b'\n')
                && after
                    .strip_prefix(&before[..offset])
                    .and_then(|rest| rest.strip_prefix(&new))
                    == Some(&before[offset + old.len()..])
        });
    if only_version {
        return Ok(paths
            .filter(|&path| path != b"lakefile.toml\0")
            .flatten()
            .copied()
            .collect());
    }
    Ok(changed.to_vec())
}

// verus-boundary d50ffdc8903bcc169637ace5c1ef1c609afeeda34f5cef74d7a07f05d24a1dd7 Validates the registered Git endpoints and delegates the version classification to audit_paths.
#[cfg(not(verus_keep_ghost))]
pub fn library_scope(run: &mut Run<'_>, base: &str, candidate: &str) -> Result<&'static str> {
    if base.is_empty() {
        return Ok("library");
    }
    if base == candidate {
        return Ok("library");
    }
    oid(base)?;
    oid(candidate)?;
    ensure!(
        capture(run, "git", &["rev-parse", "--verify", "HEAD"])? == candidate,
        "library check candidate differs from HEAD"
    );
    let clean = capture(
        run,
        "git",
        &["status", "--porcelain=v1", "--untracked-files=normal"],
    )?;
    if !clean.is_empty() {
        return Ok("library");
    }
    let changed = checked(
        run,
        Command::new("git").args(["diff", "--no-renames", "--name-only", "-z", base, candidate, "--"]),
        b"",
    )?;
    let scoped = audit_paths(run, base, candidate, &changed)?;
    Ok(if library_version_only(std::str::from_utf8(&changed)?, scoped.len()) {
        "package-version-only"
    } else {
        "library"
    })
}
