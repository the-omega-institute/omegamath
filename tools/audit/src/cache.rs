#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn cache_valid(schema: bool, key: bool, kind: bool, expected: bool, data: bool, hash: bool) -> (ok: bool)
    ensures ok == (schema && key && kind && (expected == data) && (expected == hash)),
{
    schema && key && kind && expected == data && expected == hash
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use base64::{Engine, engine::general_purpose::STANDARD};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::MetadataExt;
#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "omega-audit-result-v1";

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Manifest {
    kind: String,
    arguments: Names,
    report: Option<PathBuf>,
    files: Vec<(String, PathBuf)>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    schema: String,
    key: String,
    kind: String,
    report: Option<String>,
    report_sha256: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 81f48b4ed4a583ad69d8ac8f6e0737a170570ad46d8e3ac99e3a0331c35ad76f POSIX device, inode, size and nanosecond timestamps for input-change checks.
fn stamp(m: &fs::Metadata) -> [i128; 7] {
    [
        m.dev().into(),
        m.ino().into(),
        m.size().into(),
        m.ctime().into(),
        m.ctime_nsec().into(),
        m.mtime().into(),
        m.mtime_nsec().into(),
    ]
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0e7e522007bf23f4b5d644868c2aa0a2a487d89a6b264ae96d363d5b92b8b74b Read Lean manifests, hash open descriptors, restore and atomically store report bytes.
pub fn operate(root: &Path, dir: &Path, manifest: &Path, store: bool) -> Result<bool> {
    let m: Manifest = json(manifest)?;
    ensure!(
        matches!(
            m.kind.as_str(),
            "strict-kernel" | "official-interface" | "common-interface"
        ),
        "unknown check"
    );
    let mut named = m.files;
    named.extend(scope::RULES.map(|name| (name.into(), root.join(name))));
    for (relative, ext) in [
        ("src/OmegaChecks", "lean"),
        ("src/OmegaBuild", "lean"),
        ("tools/audit/src", "rs"),
        ("tools/audit/src", "json"),
    ] {
        for f in files(&root.join(relative))?
            .into_iter()
            .filter(|p| p.extension().is_some_and(|s| s == ext))
        {
            named.push((text(f.strip_prefix(root)?), f));
        }
    }
    named.sort();
    ensure!(
        !named.windows(2).any(|w| w[0].0 == w[1].0),
        "duplicate audit input"
    );
    let lookup = manifest.with_extension("lookup");
    let mut stamps = vec![];
    let mut deps = vec![];
    for (name, p) in named {
        let mut f = fs::File::open(&p).with_context(|| format!("opening {}", p.display()))?;
        let start = stamp(&f.metadata()?);
        if !store {
            let mut h = Sha256::new();
            std::io::copy(&mut f, &mut h)?;
            ensure!(
                start == stamp(&f.metadata()?),
                "audit input changed while hashing: {name}"
            );
            deps.push((name, format!("{:x}", h.finalize())));
        }
        stamps.push(start);
    }
    if store {
        let (key, before): (String, Vec<[i128; 7]>) = json(lookup)?;
        ensure!(
            key.len() == 64 && key.bytes().all(|c| c.is_ascii_hexdigit()),
            "invalid audit identity"
        );
        ensure!(before == stamps, "audit inputs changed during verification");
        let data = m.report.map(bytes).transpose()?;
        let record = Record {
            schema: SCHEMA.into(),
            kind: m.kind.clone(),
            key: key.clone(),
            report: data.as_ref().map(|v| STANDARD.encode(v)),
            report_sha256: data.as_ref().map(sha),
        };
        write_atomic(
            &dir.join(format!("produced/{key}.json")),
            &serde_json::to_vec(&record)?,
        )?;
        println!("Omega audit recorded {} {key}", m.kind);
    } else {
        let key = sha(serde_json::to_vec(&(
            SCHEMA,
            &m.kind,
            &m.arguments,
            m.report.is_some(),
            std::env::consts::OS,
            std::env::consts::ARCH,
            deps,
        ))?);
        write_atomic(&lookup, &serde_json::to_vec(&(&key, stamps))?)?;
        let p = dir.join(format!("restored/{key}.json"));
        if !p.is_file() {
            println!("Omega audit miss {} {key}", m.kind);
            return Ok(false);
        }
        let raw: serde_json::Value = json(&p)?;
        ensure!(
            raw.as_object().is_some_and(|o| o.len() == 5),
            "invalid Omega audit record"
        );
        let r: Record = serde_json::from_value(raw)?;
        ensure!(
            cache_valid(
                r.schema == SCHEMA,
                r.key == key,
                r.kind == m.kind,
                m.report.is_some(),
                r.report.is_some(),
                r.report_sha256.is_some()
            ),
            "invalid Omega audit record"
        );
        if let Some(report) = m.report {
            let data = STANDARD.decode(r.report.unwrap())?;
            ensure!(
                Some(sha(&data)) == r.report_sha256,
                "invalid cached axiom report digest"
            );
            write_atomic(&report, &data)?;
        }
        println!("Omega audit hit {} {key}", m.kind);
    }
    Ok(true)
}
