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
}
