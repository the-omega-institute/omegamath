module
public import Init.Data.Array.Lemmas
public import OmegaInit.Core
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.ToArray

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.anyM.eq_1 Array.extract.loop.eq_1 Array.extract.loop.eq_def Option.getD.eq_1 Option.getD.eq_2)
end Omega
namespace Omega.Array
export _root_.Array (all_eq_not_any_not any_toList append_eq_empty_iff append_eq_toArray_iff append_singleton append_singleton_assoc array₂_induction array₃_induction beq_empty_eq empty_beq_eq empty_eq_append_iff eq_empty_iff_size_eq_zero eq_empty_of_append_eq_empty eq_empty_of_map_eq_empty eq_empty_of_size_eq_zero extract_empty_of_size_le_start extract_loop_of_ge extract_loop_succ extract_loop_zero extract_size getElem?_eq_getElem getElem?_set getElem?_set_ne getElem?_set_self getElem?_swap getElem_push_eq getElem_push_lt getElem_set_ne getElem_set_self getElem_singleton isEmpty_empty length_toList lt_of_getElem map_append map_empty map_eq_empty_iff map_id map_id' map_id'' map_map map_push map_replicate map_singleton mem_map mem_map_of_mem push_beq_push push_empty push_eq_append push_eq_append_singleton replicate_append_replicate replicate_beq_replicate replicate_one replicate_succ replicate_succ' replicate_zero singleton_eq_toArray_singleton size_append size_empty size_eq_of_beq size_eq_zero_iff size_map size_ofFn size_pos_iff size_replicate size_reverse size_singleton toArray_eq_append_iff toList_eq_nil_iff toList_eraseIdxIfInBounds toList_extract toList_filter toList_filter' toList_filterMap toList_filterMap' toList_inj toList_map toList_replicate toList_reverse)
end Omega.Array
namespace Omega.List
export _root_.List (extract_toArray map_toArray)
end Omega.List
