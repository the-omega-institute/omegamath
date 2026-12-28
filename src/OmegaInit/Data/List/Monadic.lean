module
public import Init.Data.List.Monadic
public import OmegaInit.BinderNameHint
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Control

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.filterMapM.eq_1 List.filterMapM.loop.eq_1 List.filterMapM.loop.eq_2 List.filterMapM.loop.eq_def List.filterMapM_cons.match_1 List.flatMapM.eq_1 List.flatMapM.loop.eq_1 List.flatMapM.loop.eq_2 List.flatMapM.loop.eq_def List.foldlM_attachWith.match_1 List.foldlM_filterMap.match_1 List.foldlM_unattach.match_1 List.forIn'.eq_1 List.forIn'.loop.congr_simp List.forIn'.loop.eq_1 List.forIn'.loop.eq_2 List.forIn'.loop.eq_def List.forIn'_cons.match_1 List.forIn'_eq_foldlM.match_1 List.mapM'.eq_1 List.mapM'.eq_2 List.mapM'.eq_def List.mapM'.match_1 List.mapM.eq_1 List.mapM.loop.eq_1 List.mapM.loop.eq_2 List.mapM.loop.eq_def List.zipWithM'.eq_1 List.zipWithM'.eq_2 List.zipWithM'.eq_def List.zipWithM'.induct_unfolding List.zipWithM'.match_1 List.zipWithM'.match_1.congr_eq_1 List.zipWithM'.match_1.congr_eq_2 List.zipWithM.eq_1 List.zipWithM.loop.eq_1 List.zipWithM.loop.eq_2 List.zipWithM.loop.eq_def List.zipWithM.loop.induct_unfolding List.zipWithM.match_1.congr_eq_1 List.zipWithM.match_1.congr_eq_2)
end Omega
namespace Omega.List
export _root_.List (allM_cons allM_nil allM_pure anyM_cons anyM_nil anyM_pure filterMapM_nil filterMapM_subtype filterMapM_unattach filterMapM_wfParam flatMapM_nil flatMapM_subtype flatMapM_unattach flatMapM_wfParam foldlM_attachWith foldlM_filter foldlM_filterMap foldlM_map foldlM_unattach foldlM_wfParam foldrM_attachWith foldrM_filter foldrM_filterMap foldrM_map foldrM_unattach foldrM_wfParam forIn'_cons forIn'_map forIn'_pure_yield_eq_foldl forIn_cons forIn_map forIn_pure_yield_eq_foldl forM_append forM_map idRun_forIn'_yield_eq_foldl idRun_forIn_yield_eq_foldl idRun_mapM mapM' mapM'_cons mapM'_nil mapM_map mapM_nil mapM_pure mapM_subtype mapM_unattach mapM_wfParam zipWithM' zipWithM'_cons_cons zipWithM'_nil_left zipWithM'_nil_right zipWithM_nil_left zipWithM_nil_right)
end Omega.List
