module
public import Init.Data.List.Find
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Option.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.finIdxOf?.eq_1 List.findFinIdx?.eq_1 List.findFinIdx?.go.eq_def List.findIdx.go.eq_def List.findIdx?.go.eq_def List.findIdx?_eq_findSome?_zipIdx.match_1 List.idxOf.eq_1 List.idxOf?.eq_1)
end Omega
namespace Omega.List
export _root_.List (exists_of_findSome?_eq_some finIdxOf?_cons finIdxOf?_eq_none_iff finIdxOf?_eq_some_iff finIdxOf?_nil find?_cons_of_neg find?_cons_of_pos find?_eq_bind_findIdx?_getElem? find?_eq_getElem?_findIdx find?_eq_map_findFinIdx?_getElem find?_eq_none find?_eq_some_iff_append find?_filter find?_filterMap find?_flatMap find?_flatten find?_isSome find?_map find?_replicate find?_replicate_eq_none_iff find?_replicate_eq_some_iff find?_replicate_of_length_pos find?_some findFinIdx?_cons findFinIdx?_eq_none_iff findFinIdx?_eq_some_iff findFinIdx?_nil findFinIdx?_singleton findFinIdx?_subtype findIdx?_append findIdx?_cons findIdx?_eq_bind_find?_idxOf? findIdx?_eq_findSome?_zipIdx findIdx?_eq_fst_find?_zipIdx findIdx?_eq_map_findFinIdx?_val findIdx?_eq_none_iff findIdx?_eq_none_of_findIdx?_eq_none findIdx?_eq_some_iff_findIdx_eq findIdx?_eq_some_iff_getElem findIdx?_eq_some_of_exists findIdx?_flatten findIdx?_go_eq_map_findFinIdx?_go_val findIdx?_isNone findIdx?_isSome findIdx?_map findIdx?_nil findIdx?_replicate findIdx?_singleton findIdx?_subtype findIdx_append findIdx_cons findIdx_eq findIdx_eq_getD_findIdx? findIdx_eq_length findIdx_getElem findIdx_le_findIdx findIdx_le_length findIdx_lt_length findIdx_lt_length_of_exists findIdx_of_getElem?_eq_some findIdx_singleton findIdx_subtype findSome?_cons_of_isNone findSome?_cons_of_isSome findSome?_eq_none_iff findSome?_eq_some_iff findSome?_guard findSome?_isSome_iff findSome?_map findSome?_replicate getElem_idxOf getLast?_filter getLast?_filterMap get_find?_mem get_find?_replicate head?_filter head?_filterMap head_filter idxOf?_cons idxOf?_eq_map_finIdxOf?_val idxOf?_eq_none_iff idxOf?_nil idxOf_cons idxOf_cons_self idxOf_eq_length idxOf_le_length idxOf_lt_length_iff idxOf_lt_length_of_mem isNone_finIdxOf? isNone_findFinIdx? isSome_finIdxOf? isSome_find? isSome_findFinIdx? isSome_findSome? isSome_idxOf? le_findIdx_of_not lt_findIdx_iff lt_findIdx_of_not map_findSome? mem_of_find?_eq_some not_of_lt_findIdx)
end Omega.List
