use vstd::prelude::*;

verus! {

pub open spec fn hex_digit(b: u8) -> bool {
    (48 <= b <= 57) || (97 <= b <= 102)
}

pub fn hex(bytes: &[u8], width: usize) -> (valid: bool)
    ensures valid == (bytes.len() == width
        && forall|i: int| 0 <= i < width ==> hex_digit(#[trigger] bytes@[i])),
{
    if bytes.len() != width { return false; }
    let mut i = 0usize;
    while i < width
        invariant bytes.len() == width, i <= width,
            forall|j: int| 0 <= j < i ==> hex_digit(#[trigger] bytes@[j]),
        decreases width - i,
    {
        let b = bytes[i];
        if !matches!(b, b'0'..=b'9' | b'a'..=b'f') {
            assert(!hex_digit(bytes@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

pub fn record(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() == 69 && bytes@[64] == 46 && bytes@[65] == 106
        && bytes@[66] == 115 && bytes@[67] == 111 && bytes@[68] == 110
        && forall|i: int| 0 <= i < 64 ==> hex_digit(#[trigger] bytes@.subrange(0,64)[i])),
{
    bytes.len() == 69 && bytes[64] == b'.' && bytes[65] == b'j' && bytes[66] == b's'
        && bytes[67] == b'o' && bytes[68] == b'n' && hex(&bytes[..64],64)
}

pub fn integration(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() >= 12
        && bytes@[0] == b'i' && bytes@[1] == b'n' && bytes@[2] == b't' && bytes@[3] == b'e'
        && bytes@[4] == b'g' && bytes@[5] == b'r' && bytes@[6] == b'a' && bytes@[7] == b't'
        && bytes@[8] == b'i' && bytes@[9] == b'o' && bytes@[10] == b'n'
        && (bytes@[11] == b'-' || bytes@[11] == b'/')),
{
    if bytes.len() < 12 { return false; }
    bytes[0] == b'i' && bytes[1] == b'n' && bytes[2] == b't' && bytes[3] == b'e'
        && bytes[4] == b'g' && bytes[5] == b'r' && bytes[6] == b'a' && bytes[7] == b't'
        && bytes[8] == b'i' && bytes[9] == b'o' && bytes[10] == b'n'
        && (bytes[11] == b'-' || bytes[11] == b'/')
}

pub struct Selection {
    pub full: bool,
    pub lean: bool,
    pub public: bool,
    pub ci_tests: bool,
}

pub fn select(initial: bool, ci: bool, comparison: bool, lean: bool,
              public: bool, tests: bool) -> (s: Selection)
    ensures
        s.full == (initial || ci || comparison),
        s.lean == (s.full || lean),
        s.public == (initial || ci || public),
        s.ci_tests == (initial || ci || tests),
{
    let full = initial || ci || comparison;
    Selection { full, lean: full || lean, public: initial || ci || public,
                ci_tests: initial || ci || tests }
}

pub fn merge_valid(count: usize, candidate: bool, head: bool) -> (valid: bool)
    ensures valid == (count == 2 && candidate && head),
{
    count == 2 && candidate && head
}

pub fn upload_allowed(push: bool, protected: bool, branch: bool, dev: bool,
                      integration: bool) -> (allowed: bool)
    ensures allowed == (push && protected && branch && (dev || integration)),
{
    push && protected && branch && (dev || integration)
}

pub fn fits(used: u64, size: u64, max_item: u64, total: u64) -> (ok: bool)
    ensures ok == (size > 0 && size <= max_item && used as int + size as int <= total as int),
{
    size > 0 && size <= max_item && used <= total && size <= total - used
}

pub fn job_accepted(count: usize, identity: bool, success: bool, steps: usize,
                    step_passed: bool) -> (ok: bool)
    ensures ok == (count == 1 && identity && success && steps == 1 && step_passed),
{
    count == 1 && identity && success && steps == 1 && step_passed
}

pub fn asset_identity(tag: bool, source: bool, preview: bool, digests: bool,
                      draft: bool, expected_draft: bool) -> (ok: bool)
    ensures ok == (tag && source && preview && digests && draft == expected_draft),
{
    tag && source && preview && digests && draft == expected_draft
}

pub fn allowed_dispatch(promoting: bool, dev: bool, candidate_ref: bool, same_source: bool)
    -> (ok: bool)
    ensures ok == (if promoting { candidate_ref && same_source } else { dev }),
{
    if promoting { candidate_ref && same_source } else { dev }
}

pub fn package_count(consumer: bool, count: usize, local: bool) -> (ok: bool)
    ensures ok == (if consumer { count == 1 && local } else { count == 0 }),
{
    if consumer { count == 1 && local } else { count == 0 }
}

pub fn build_needed(full: bool, cache_size: u64) -> (needed: bool)
    ensures needed == (full || cache_size > 0),
{
    full || cache_size > 0
}

pub fn sufficient_kib(free: u64) -> (ok: bool)
    ensures ok == (free >= 13631488),
{
    free >= 13 * 1024 * 1024
}

}
