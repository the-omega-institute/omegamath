module
public import Init.Data.List.Monadic
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Control

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.foldlM_attachWith.match_1 List.foldlM_filterMap.match_1 List.foldlM_unattach.match_1 List.forIn'.loop.eq_2 List.forIn'_cons.match_1 List.mapM'.match_1 List.zipWithM'.match_1)
end Omega
namespace Omega.List
export _root_.List (anyM_cons foldlM_attachWith foldlM_filter foldlM_filterMap foldlM_unattach foldrM_attachWith foldrM_filter foldrM_filterMap foldrM_map foldrM_unattach forIn'_cons forIn'_map forIn'_pure_yield_eq_foldl forIn_cons forIn_map forIn_pure_yield_eq_foldl forM_map mapM' mapM'_cons mapM'_nil mapM_nil zipWithM' zipWithM'_cons_cons zipWithM'_nil_left zipWithM'_nil_right zipWithM_nil_left zipWithM_nil_right)
end Omega.List
