module
public import Init.Data.List.Nat.Range
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (count_range count_range' count_range_1' drop_range' erase_range erase_range' find?_range'_eq_none find?_range'_eq_some find?_range_eq_none find?_range_eq_some fst_eq_of_mem_zipIdx fst_mem_of_mem_zipIdx getLast?_range' getLast?_zipIdx getLast_range' head?_zipIdx le_snd_of_mem_zipIdx map_sub_range' map_zipIdx mem_range mem_range'_1 mem_zipIdx mem_zipIdx' mem_zipIdx_iff_getElem? mem_zipIdx_iff_le_and_getElem?_sub mk_add_mem_zipIdx_iff_getElem? mk_mem_zipIdx_iff_getElem? mk_mem_zipIdx_iff_le_and_getElem?_sub nodup_range nodup_range' not_mem_range_self pairwise_le_range pairwise_le_range' pairwise_lt_range pairwise_lt_range' range'_eq_append_iff range'_eq_singleton_iff reverse_range' self_mem_range_succ snd_lt_add_of_mem_zipIdx snd_lt_of_mem_zipIdx sum_range' take_range take_range'_of_length_ge take_range'_of_length_le zipIdx_append zipIdx_eq_append_iff zipIdx_eq_cons_iff zipIdx_map zipIdx_singleton)
end Omega.List
