module
public import Init.Data.Iterators.Lemmas.Consumers.Loop
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.List.Monadic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.findSomeM?_eq_match_step.match_1 Std.Iter.forIn'_eq_match_step.match_1 Std.Iter.forIn'_eq_match_step.match_3 Std.Iter.length_eq_match_step.match_1 Std.IterM.Step.toPure.eq_1)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (allM_eq_forIn allM_pure all_eq_allM all_eq_forIn all_eq_match_step all_eq_not_any_not all_toArray all_toList anyM_eq_forIn anyM_pure any_eq_anyM any_eq_forIn any_eq_match_step any_toArray any_toList count_eq_count_toIterM count_eq_fold count_eq_forIn count_eq_match_step find?_eq_find?_toIterM find?_eq_findM? find?_eq_findSome? find?_eq_match_step find?_toList findM?_eq_findSomeM? findM?_pure findSome?_eq_findSome?_toIterM findSome?_eq_findSomeM? findSome?_eq_match_step findSome?_toList findSomeM?_pure first?_eq_first?_toIterM first?_eq_match_step foldM_eq_forIn fold_eq_foldM fold_eq_fold_toIterM fold_eq_forIn fold_eq_match_step fold_hom foldl_toArray foldl_toList forIn'_eq forIn_eq forIn_pure_yield_eq_fold head?_toList isEmpty_eq_isEmpty_toIterM isEmpty_eq_match_step isEmpty_toList isPlausibleStep_iff_step_eq length_eq_fold length_eq_forIn length_eq_length_toIterM length_eq_match_step length_toListRev_eq_count length_toListRev_eq_length length_toList_eq_count length_toList_eq_length mem_toArray_iff_isPlausibleIndirectOutput mem_toList_iff_isPlausibleIndirectOutput size_toArray_eq_count size_toArray_eq_length toArray_eq_fold toList_eq_fold)
end Omega.Std.Iter
