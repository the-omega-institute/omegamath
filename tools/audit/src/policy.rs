use vstd::prelude::*;

verus! {

pub fn root(name: &str) -> (prefix: &str)
    ensures
        prefix@.len() <= name@.len(),
        prefix@ == name@.subrange(0, prefix@.len() as int),
        forall|j: int| 0 <= j < prefix@.len() ==> name@[j] != '.',
        prefix@.len() < name@.len() ==> name@[prefix@.len() as int] == '.',
{
    let mut i = 0usize;
    let n = name.unicode_len();
    while i < n
        invariant
            n == name@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> name@[j] != '.',
        decreases n - i,
    {
        if name.get_char(i) == '.' {
            return name.substring_char(0,i)
        }
        i += 1;
    }
    name.substring_char(0,i)
}

pub open spec fn is_root(name: Seq<char>, prefix: Seq<char>) -> bool {
    prefix.len() <= name.len() &&
    prefix == name.subrange(0, prefix.len() as int) &&
    (forall|i: int| 0 <= i < prefix.len() ==> name[i] != '.') &&
    (prefix.len() < name.len() ==> name[prefix.len() as int] == '.')
}

pub fn basis(name: &str) -> (yes: bool)
    ensures exists |p: Seq<char>| #[trigger] is_root(name@, p) && yes == (p == "OmegaInit"@ || p == "OmegaMathlib"@),
{
    let prefix = root(name);
    assert(is_root(name@,prefix@));
    is_basis(prefix)
}

pub fn is_basis(prefix: &str) -> (yes: bool)
    ensures yes == (prefix@ == "OmegaInit"@ || prefix@ == "OmegaMathlib"@),
{
    prefix == "OmegaInit" || prefix == "OmegaMathlib"
}

pub fn foundation(name: &str) -> (yes: bool)
    ensures exists |p: Seq<char>| #[trigger] is_root(name@, p) && yes == (p == "OmegaInit"@ || p == "OmegaMathlib"@ || p == "OmegaMath"@),
{
    let prefix = root(name);
    assert(is_root(name@,prefix@));
    is_foundation(prefix)
}

pub fn is_foundation(prefix: &str) -> (yes: bool)
    ensures yes == (prefix@ == "OmegaInit"@ || prefix@ == "OmegaMathlib"@ || prefix@ == "OmegaMath"@),
{
    is_basis(prefix) || prefix == "OmegaMath"
}

pub fn importer_input(name: &str) -> (yes: bool)
    ensures yes == (name@ == "OmegaMath"@ || name@ == "OmegaChecks.Portable.Common"@),
{
    name == "OmegaMath" || name == "OmegaChecks.Portable.Common"
}

pub fn is_downstream(prefix: &str) -> (yes: bool)
    ensures yes == (prefix@ != "OmegaInit"@ && prefix@ != "OmegaMathlib"@ && prefix@ != "OmegaBuild"@),
{
    !is_basis(prefix) && prefix != "OmegaBuild"
}

pub fn forward_selection(is_root: bool, command: bool, dependent: bool) -> (selected: bool)
    ensures selected == (is_root || command || dependent),
{
    is_root || command || dependent
}

pub fn strict_target(is_build: bool, skipped: bool) -> (eligible: bool)
    ensures eligible == (!is_build && !skipped),
{
    !is_build && !skipped
}

pub fn ready_after_import(remaining: usize) -> (new_count: Option<usize>)
    ensures
        remaining == 0 ==> new_count is None,
        remaining > 0 ==> new_count == Some((remaining - 1) as usize),
{
    if remaining == 0 { None } else { Some(remaining - 1) }
}
pub fn required_missing(imported: bool, checked: bool) -> (reject: bool)
    ensures reject == (imported || checked),
{
    imported || checked
}

pub fn include_client(touched: bool, basis: bool, build: bool, check: bool, portable: bool) -> (include: bool)
    ensures include == (touched && !basis && !build && (!check || portable)),
{
    touched && !basis && !build && (!check || portable)
}

pub fn hosted(host: bool, has_omega: bool, mixed_only: bool, foundation: bool) -> (selected: bool)
    ensures selected == (!foundation && host && (!mixed_only || has_omega)),
{
    host && (!mixed_only || has_omega) && !foundation
}

pub fn report_kind(shared: bool, ports: bool, consumers: bool) -> (kind: u8)
    ensures (kind == 2) == shared,
            (kind == 1) == (!shared && (ports || consumers)),
            (kind == 0) == (!shared && !ports && !consumers),
            kind <= 2,
{
    if shared { 2 } else if ports || consumers { 1 } else { 0 }
}

pub fn skip_allowed(known: bool, starts_at_owner: bool, is_basis: bool) -> (allowed: bool)
    ensures allowed == (known && starts_at_owner && !is_basis),
{
    known && starts_at_owner && !is_basis
}

pub fn cache_valid(schema: bool, key: bool, kind: bool, expected: bool, data: bool, hash: bool) -> (ok: bool)
    ensures ok == (schema && key && kind && (expected == data) && (expected == hash)),
{
    schema && key && kind && expected == data && expected == hash
}

pub fn accept_probe(success: bool, expected_success: bool, matched: bool) -> (accept: bool)
    ensures accept == ((success == expected_success) && matched),
{
    success == expected_success && matched
}

pub fn valid_facet(status: i32) -> (valid: bool)
    ensures valid == (status == 0 || status == 3),
{
    status == 0 || status == 3
}

pub fn stage_allowed(owned: bool, shadowed: bool, linked: bool, traced: bool) -> (ok: bool)
    ensures ok == (owned && !shadowed && !linked && traced),
{
    owned && !shadowed && !linked && traced
}

pub fn compatible_measurement(known: bool, identical: bool) -> (accept: bool)
    ensures accept == (!known || identical),
{
    !known || identical
}
}
