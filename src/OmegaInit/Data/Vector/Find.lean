module
public import Init.Data.Vector.Find
public import OmegaInit.Data.Vector.Attach

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector.find?_pmap.match_1 Vector.getElem_zero_flatten.proof)
end Omega
namespace Omega.Vector
export _root_.Vector (exists_of_findSome?_eq_some finRev?_push find?_append find?_empty find?_eq_findSome?_guard find?_eq_map_findFinIdx?_getElem find?_eq_none find?_eq_some_iff_append find?_eq_some_iff_getElem find?_flatMap find?_flatMap_eq_none_iff find?_flatten find?_flatten_eq_none_iff find?_isSome find?_map find?_pmap find?_push find?_push_eq_some find?_replicate find?_replicate_eq_none_iff find?_replicate_eq_some_iff find?_replicate_of_neg find?_replicate_of_pos find?_replicate_of_size_pos find?_singleton find?_some findFinIdx?_append findFinIdx?_congr findFinIdx?_empty findFinIdx?_eq_bind_find?_finIdxOf? findFinIdx?_eq_none_iff findFinIdx?_push findFinIdx?_singleton findFinIdx?_subtype findRev?_push_of_neg findRev?_push_of_pos findSome?_append findSome?_empty findSome?_eq_none_iff findSome?_eq_some_iff findSome?_guard findSome?_isSome_iff findSome?_map findSome?_push findSome?_replicate findSome?_replicate_of_isNone findSome?_replicate_of_isSome findSome?_replicate_of_pos findSome?_singleton findSomeRev?_push findSomeRev?_push_of_isNone findSomeRev?_push_of_isSome getElem?_zero_flatten getElem_zero_flatten get_find?_mem get_find?_replicate isNone_findFinIdx? isSome_find? isSome_findFinIdx? isSome_findSome? map_findSome? mem_of_find?_eq_some)
end Omega.Vector
