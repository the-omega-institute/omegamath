module
public import Init.Data.List.Range
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.range'.eq_1 List.range'.eq_2 List.range'.eq_def List.zipIdx_succ.match_1)
end Omega
namespace Omega.List
export _root_.List (getElem?_range getElem?_range' getElem?_zipIdx getElem_range getElem_range' getElem_zipIdx getLast?_range getLast_range head?_range head?_range' head_range head_range' length_range length_range' length_zipIdx map_add_range' map_snd_add_zipIdx_eq_zipIdx mem_range' range'_1_concat range'_append range'_append_1 range'_concat range'_eq_cons_iff range'_eq_map_range range'_eq_nil_iff range'_inj range'_ne_nil_iff range'_sublist_right range'_subset_right range'_subset_right_1 range'_succ_left range_add range_eq_nil range_eq_range' range_loop_range' range_ne_nil range_one range_sublist range_subset range_succ range_succ_eq_map tail_range tail_range' tail_zipIdx unzip_zipIdx_eq_prod zipIdx_cons' zipIdx_eq_map_add zipIdx_eq_nil_iff zipIdx_eq_zip_range' zipIdx_map_fst zipIdx_map_snd zipIdx_succ)
end Omega.List
