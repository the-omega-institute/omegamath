module
public import Init.Data.List.Scan.Lemmas
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.List.Scan.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Id.run.eq_1)
end Omega
namespace Omega.List
export _root_.List (drop_scanr getElem?_scanl getElem?_scanl_zero getElem?_scanr getElem?_scanr_of_lt getElem?_scanr_zero getElem?_succ_scanl getElem_scanl getElem_scanl_zero getElem_scanr getElem_scanr_zero getElem_succ_scanl getLast?_scanl getLast?_scanr getLast_scanl getLast_scanr head?_scanl head?_scanr head_scanl head_scanr idRun_scanlM idRun_scanrM length_scanl length_scanr scanlM_eq_scanrM_reverse scanlM_map scanlM_nil scanlM_pure scanlM_reverse scanl_append scanl_cons scanl_eq_scanr_reverse scanl_iff_nil scanl_map scanl_ne_nil scanl_nil scanl_reverse scanl_singleton scanrM_map scanrM_nil scanrM_pure scanr_append scanr_cons scanr_eq_scanl_reverse scanr_iff_nil scanr_map scanr_ne_nil scanr_nil scanr_reverse scanr_singleton tail_scanl tail_scanr take_scanl)
end Omega.List
