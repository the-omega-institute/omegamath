module
public import Init.Data.Iterators.Lemmas.Producers.List
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Producers.List

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.iter.eq_1 Std.IterM.toIter.eq_1)
end Omega
namespace Omega.List
export _root_.List (step_iter_cons step_iter_nil toArray_iter toListRev_iter toList_iter)
end Omega.List
