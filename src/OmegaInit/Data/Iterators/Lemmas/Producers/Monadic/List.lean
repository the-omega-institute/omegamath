module
public import Init.Data.Iterators.Lemmas.Producers.Monadic.List
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.Iterators.Producers.Monadic.List

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.iterM.eq_1 List.step_iterM.match_1 Std.IterM.step.eq_1)
end Omega
namespace Omega.List
export _root_.List (step_iterM step_iterM_cons step_iterM_nil toArray_iterM toListRev_iterM toList_iterM)
end Omega.List
