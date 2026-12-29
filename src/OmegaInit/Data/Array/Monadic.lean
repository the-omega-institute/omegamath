module
public import Init.Data.Array.Monadic
public import OmegaInit.Data.Array.Attach
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.filterMapM.eq_1 Array.foldlM_attachWith.match_1 Array.foldlM_filterMap.match_1 Array.foldlM_unattach.match_1 Array.forIn'_eq_foldlM.match_1)
end Omega
namespace Omega.Array
export _root_.Array (allM_pure anyM_pure filterM_congr filterMapM_congr filterMapM_subtype filterMapM_unattach filterMapM_wfParam filterRevM_congr findM?_pure findSomeM?_pure flatMapM_congr flatMapM_subtype flatMapM_unattach flatMapM_wfParam foldlM_attachWith foldlM_filter foldlM_filterMap foldlM_map foldlM_unattach foldlM_wfParam foldrM_attachWith foldrM_filter foldrM_filterMap foldrM_map foldrM_unattach foldrM_wfParam forIn'_map forIn'_pure_yield_eq_foldl forIn_map forIn_pure_yield_eq_foldl forM_append forM_congr forM_map idRun_forIn'_yield_eq_foldl idRun_forIn_yield_eq_foldl idRun_mapM mapM_map mapM_pure mapM_subtype mapM_unattach mapM_wfParam map_toList_inj)
end Omega.Array
