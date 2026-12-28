module
public import Init.Data.Iterators.Lemmas.Combinators.ULift
public import OmegaInit.Data.Iterators.Combinators.ULift
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.step_uLift.match_1)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (count_uLift length_uLift step_uLift toArray_uLift toListRev_uLift toList_uLift uLift_eq_toIter_uLift_toIterM)
end Omega.Std.Iter
