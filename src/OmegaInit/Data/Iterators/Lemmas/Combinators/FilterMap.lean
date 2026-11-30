module
public import Init.Data.Iterators.Lemmas.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Combinators.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.List.Control

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iter.filter.eq_1 Std.Iter.filterM.eq_1 Std.Iter.filterMap.eq_1 Std.Iter.filterMapM.eq_1 Std.Iter.filterMapWithPostcondition.eq_1 Std.Iter.filterWithPostcondition.eq_1 Std.Iter.foldM_filterMapWithPostcondition.match_1 Std.Iter.forIn_filterMapWithPostcondition.match_1 Std.Iter.map.eq_1 Std.Iter.mapM.eq_1 Std.Iter.mapWithPostcondition.eq_1 Std.Iter.step_filterM.match_1 Std.Iter.step_filterMap.match_1 Std.Iter.step_filterMapM.match_1 Std.Iter.step_filterMapWithPostcondition.match_1 Std.Iter.step_filterMapWithPostcondition.match_3 Std.Iter.step_filterWithPostcondition.match_1 Std.Iter.val_step_filterMap.match_1 Std.Iter.val_step_filterMap.match_3)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (filterM_eq_toIter_filterM_toIterM filterMapM_eq_toIter_filterMapM_toIterM filterMapWithPostcondition_eq_toIter_filterMapWithPostcondition_toIterM filterMap_eq_toIter_filterMap_toIterM filterWithPostcondition_eq_toIter_filterMapWithPostcondition_toIterM filter_eq_toIter_filter_toIterM mapM_eq_toIter_mapM_toIterM mapWithPostcondition_eq_toIter_mapWithPostcondition_toIterM map_eq_toIter_map_toIterM step_filter step_filterMap step_filterMapM step_filterMapWithPostcondition step_map toList_map val_step_filter val_step_filterMap)
end Omega.Std.Iter
