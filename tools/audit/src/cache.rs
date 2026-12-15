use super::*;
use base64::{Engine, engine::general_purpose::STANDARD};
use serde::{Deserialize, Serialize};
use std::os::unix::fs::MetadataExt;
const SCHEMA: &str = "omega-audit-result-v1";

#[derive(Deserialize)]
struct Manifest {
    kind: String,
    arguments: Names,
    report: Option<PathBuf>,
    files: Vec<(String, PathBuf)>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    schema: String,
    key: String,
    kind: String,
    report: Option<String>,
    report_sha256: Option<String>,
}

// verus-boundary 7112937564eee188e7615a2d6fd8600840e74072216fa8154e20cec593fbc65c POSIX device, inode, size and nanosecond timestamps for input-change checks.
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

// verus-boundary 0b26485a9931b2a6791d7d0107e548c8721bbe8ca86d6506732ba22cef57a64a Read Lean manifests, hash open descriptors, restore and atomically store report bytes.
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
            policy::cache_valid(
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
