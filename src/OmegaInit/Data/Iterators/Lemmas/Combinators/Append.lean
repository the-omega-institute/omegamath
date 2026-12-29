module
public import Init.Data.Iterators.Lemmas.Combinators.Append
public import OmegaInit.Data.Iterators.Combinators.Append
public import OmegaInit.Data.Iterators.Consumers.Access
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Append

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.Intermediate.appendSnd.eq_1 Std.Iter.step_append.match_1)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (append_eq_toIter_append_toIterM atIdxSlow?_append atIdxSlow?_appendSnd atIdxSlow?_append_of_eq_some atIdxSlow?_append_of_productive step_append toArray_append toListRev_append toList_append)
end Omega.Std.Iter
namespace Omega.Std.Iter.Intermediate
export _root_.Std.Iter.Intermediate (appendSnd_eq_toIter_appendSnd_toIterM step_appendSnd)
end Omega.Std.Iter.Intermediate
