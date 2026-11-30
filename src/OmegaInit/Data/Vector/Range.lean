module
public import Init.Data.Vector.Range
public import OmegaInit.BinderPredicates
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector.range'.eq_1 Vector.range.eq_1 Vector.zipIdx_succ.match_1)
end Omega
namespace Omega.Vector
export _root_.Vector (count_range count_range' count_range_1' find?_range'_eq_none find?_range'_eq_some find?_range_eq_none find?_range_eq_some fst_eq_of_mem_zipIdx fst_mem_of_mem_zipIdx getElem?_range' getElem?_zipIdx getElem_range getElem_range' le_snd_of_mem_zipIdx map_add_range' map_snd_add_zipIdx_eq_zipIdx map_sub_range' map_zipIdx mem_range mem_range' mem_range'_1 mem_zipIdx mem_zipIdx' mk_add_mem_zipIdx_iff_getElem? not_mem_range_self pop_range' range'_1_concat range'_append range'_append_1 range'_concat range'_eq_append_iff range'_eq_map_range range'_eq_mk_range' range'_inj range'_one range'_succ range'_succ_left range'_zero range_add range_eq_range' range_succ range_succ_eq_map reverse_range' self_mem_range_succ snd_lt_add_of_mem_zipIdx snd_lt_of_mem_zipIdx take_range toArray_range' unzip_zipIdx_eq_prod zipIdx_append zipIdx_eq_append_iff zipIdx_eq_map_add zipIdx_eq_zip_range' zipIdx_map zipIdx_map_fst zipIdx_map_snd zipIdx_singleton zipIdx_succ)
end Omega.Vector
