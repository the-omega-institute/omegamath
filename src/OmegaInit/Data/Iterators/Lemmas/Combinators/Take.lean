module
public import Init.Data.Iterators.Lemmas.Combinators.Take
public import OmegaInit.Data.Iterators.Combinators.Take
public import OmegaInit.Data.Iterators.Consumers.Access
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Take

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.step_take.match_1 Std.Iter.step_take.match_3 Std.Iter.toTake.congr_simp)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (atIdxSlow?_take step_take step_toTake take_eq_toIter_take_toIterM toArray_take_of_finite toListRev_take_of_finite toList_take_of_finite toList_take_zero toList_toTake toTake_eq_toIter_toTake_toIterM)
end Omega.Std.Iter
