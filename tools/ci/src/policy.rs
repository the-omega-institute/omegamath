#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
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

pub fn job_accepted(count: usize, identity: bool, success: bool, steps: usize,
                    step_passed: bool) -> (ok: bool)
    ensures ok == (count == 1 && identity && success && steps == 1 && step_passed),
{
    count == 1 && identity && success && steps == 1 && step_passed
}

}
