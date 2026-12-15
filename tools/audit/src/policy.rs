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

pub fn is_downstream(prefix: &str) -> (yes: bool)
    ensures yes == (prefix@ != "OmegaInit"@ && prefix@ != "OmegaMathlib"@ && prefix@ != "OmegaBuild"@),
{
    !is_basis(prefix) && prefix != "OmegaBuild"
}

}
