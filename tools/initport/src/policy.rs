use vstd::prelude::*;

verus! {
#[derive(Debug,PartialEq,Eq)]
pub enum Coverage { Matched, Axiom, Reduction, Exception, Unresolved }

pub fn classify(port: bool, axiom: bool, reduction: bool, unsafe_site: bool,
    exception: bool, v5: bool, original: bool) -> (result: Coverage)
    ensures
        (result is Matched) == (port && (!v5 || original)),
        (result is Axiom) == (!port && axiom),
        (result is Reduction) == (!port && !axiom && reduction && !unsafe_site),
        (result is Exception) == (exception && (port && v5 && !original ||
            !port && !axiom && (!reduction || unsafe_site))),
        (result is Unresolved) == (!exception && (port && v5 && !original ||
            !port && !axiom && (!reduction || unsafe_site))),
{
    if port && (!v5 || original) { Coverage::Matched }
    else if !port && axiom { Coverage::Axiom }
    else if !port && reduction && !unsafe_site { Coverage::Reduction }
    else if exception { Coverage::Exception }
    else { Coverage::Unresolved }
}

pub fn publish(full: bool, report: bool, isolated: bool, hosted: bool) -> (ok: bool)
    ensures ok == ((!full || report) && (isolated || hosted)),
{
    (!full || report) && (isolated || hosted)
}

pub fn accept_edge(reaches_owner: bool) -> (accepted: bool)
    ensures accepted == !reaches_owner,
{
    !reaches_owner
}

pub fn may_retry(rejected: usize, unseen: usize) -> (retry: bool)
    ensures retry == (rejected > 0 && unseen > 0 && unseen <= rejected),
{
    0 < unseen && unseen <= rejected
}

pub fn reuse_native(local_source: bool, complete_snapshot: bool, matches_cache: bool) -> (reuse: bool)
    ensures reuse == (local_source || (complete_snapshot && matches_cache)),
{
    local_source || (complete_snapshot && matches_cache)
}

pub fn validate_counts(sites: usize, expected: usize, matched: usize, expected_matched: usize,
    direct: usize, expected_direct: usize) -> (valid: bool)
    ensures valid == (sites != 0 && sites == expected && matched == expected_matched &&
        direct == expected_direct),
{
    sites != 0 && sites == expected && matched == expected_matched && direct == expected_direct
}

pub fn accept_failure(failed: bool, all_rejected: bool, checked: usize, expected: usize) -> (ok: bool)
    ensures ok == (failed && all_rejected && checked == expected),
{
    failed && all_rejected && checked == expected
}

pub fn ready_for_replay(unresolved: usize, missing_signatures: usize,
    safety_mismatches: usize, fresh_types: bool) -> (ok: bool)
    ensures ok == (unresolved == 0 && missing_signatures == 0 && safety_mismatches == 0 && fresh_types),
{
    unresolved == 0 && missing_signatures == 0 && safety_mismatches == 0 && fresh_types
}

pub fn check_native(enabled: bool, selected: bool, closure_present: bool,
    missing_seed: bool) -> (ok: bool)
    ensures ok == (enabled && selected && closure_present && !missing_seed),
{
    enabled && selected && closure_present && !missing_seed
}

pub fn required_candidate(matched: bool, unchecked: bool, category_matches: bool) -> (selected: bool)
    ensures selected == (matched && unchecked && category_matches),
{
    matched && unchecked && category_matches
}

pub fn runtime_compatible(port: bool, axiom: bool, reduction: bool, conflict: bool, observed: bool,
    correct_owner: bool) -> (ok: bool)
    ensures ok == (!port || !axiom && !reduction && (!conflict || observed) && correct_owner),
{
    !port || !axiom && !reduction && (!conflict || observed) && correct_owner
}

pub fn checked_match(matched: bool, v5: bool, original: bool, gap_missing: bool,
    not_checked: bool, gap_nonempty: bool) -> (ok: bool)
    ensures ok == (!matched || !v5 || (original && gap_missing) || (not_checked && gap_nonempty)),
{
    !matched || !v5 || original && gap_missing || not_checked && gap_nonempty
}

pub fn safe_alternative(safe: bool, strict_safe: bool,
    matched: bool, unchecked: bool, private_type: bool, choice: bool) -> (ok: bool)
    ensures ok == (matched && unchecked && safe && strict_safe && !private_type && !choice),
{
    matched && unchecked && safe && strict_safe && !private_type && !choice
}

pub fn matching_observation(status_equal: bool, output_equal: bool, success: bool,
    abort: bool, shared: bool, may_abort: bool) -> (ok: bool)
    ensures ok == (status_equal && output_equal && (success || (abort && shared && may_abort))),
{
    status_equal && output_equal && (success || abort && shared && may_abort)
}

pub fn eligible_interface(record_found: bool, added: bool, existing: bool) -> (ok: bool)
    ensures ok == (record_found && (added || existing)),
{
    record_found && (added || existing)
}

pub fn priority(reverse: bool, indirect: bool) -> (rank: u8)
    ensures
        (rank == 0) == (!reverse && !indirect),
        (rank == 1) == (!reverse && indirect),
        (rank == 2) == (reverse && !indirect),
        (rank == 3) == (reverse && indirect),
{
    if reverse { if indirect { 3 } else { 2 } } else if indirect { 1 } else { 0 }
}

pub fn traversal_step(new: bool, known: bool) -> (expand: bool)
    ensures expand == (new && known),
{
    new && known
}

pub fn validate_schedule(remaining: usize, ready: usize) -> (acyclic_step: bool)
    ensures acyclic_step == (remaining == 0 || ready > 0),
{
    remaining == 0 || ready > 0
}

pub fn certified_order(name_allowed: bool, expected_witnesses: bool) -> (ok: bool)
    ensures ok == (name_allowed && expected_witnesses),
{
    name_allowed && expected_witnesses
}
}
