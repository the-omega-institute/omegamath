module
public import Init.Data.Vector.Lemmas
public import OmegaInit.Data.List.MapIdx
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (all_congr any_congr any_toList append_inj append_singleton back_eq_of_push_eq back_mk cast_rfl countP_toArray count_mk count_toArray eq_mk eraseIdx_mk ext find?_mk find?_toList findRev?_eq_find?_reverse findSome?_mk findSome?_toArray findSome?_toList findSomeRev?_eq_findSome?_reverse flatMap_replicate flatten_mk flatten_replicate_replicate flatten_replicate_singleton foldlM_toArray foldlM_toList foldl_congr foldl_map foldl_toList foldr_congr foldr_map getElem?_eq_getElem getElem?_eq_some_iff getElem?_extract getElem?_flatMap getElem?_flatten getElem?_map getElem?_mk getElem?_toArray getElem_cast getElem_extract getElem_flatMap getElem_flatten getElem_map getElem_mem getElem_mk getElem_of_mem getElem_pop getElem_pop' getElem_push_eq getElem_push_lt getElem_replicate getElem_reverse getElem_zipWith map_append map_flatten map_id map_inj_right map_map map_push map_replicate map_reverse mem_append mem_append_left mem_append_right mem_iff_getElem mem_iff_getElem? mem_map mem_map_of_mem mem_mk mem_of_back? mem_of_getElem? mem_push mem_push_of_mem mem_reverse mem_toList_iff mk_eq mk_isEqv_mk pop_eq_of_push_eq prod_eq_foldr prod_reverse prod_toArray prod_toList push_eq_push push_pop_back replicate_eq_mk_replicate sum_eq_foldr sum_reverse sum_toArray sum_toList toArray_beq_toArray toArray_eq_empty_iff toArray_inj toArray_map toArray_toList toList_reverse toList_toArray)
end Omega.Vector
