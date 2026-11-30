module
public import Init.Data.Iterators.Lemmas.Consumers.Loop
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.List.Monadic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.findSomeM?_eq_match_step.match_1 Std.Iter.forIn'_eq_match_step.match_3 Std.Iter.length_eq_match_step.match_1)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (any_eq_forIn any_eq_match_step any_toList findSome?_eq_match_step findSome?_toList fold_eq_forIn fold_eq_match_step foldl_toList forIn'_eq forIn_eq isPlausibleStep_iff_step_eq mem_toArray_iff_isPlausibleIndirectOutput mem_toList_iff_isPlausibleIndirectOutput)
end Omega.Std.Iter
