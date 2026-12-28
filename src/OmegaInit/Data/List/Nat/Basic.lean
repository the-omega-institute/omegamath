module
public import Init.Data.List.Nat.Basic
public import OmegaInit.Data.List.MinMax

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.dropLast.match_1.congr_eq_1 List.dropLast.match_1.congr_eq_2 List.dropLast.match_1.congr_eq_3 List.eraseIdx.eq_1 List.eraseIdx.eq_2 List.eraseIdx.eq_3 List.eraseIdx.eq_def List.intersperse.induct_unfolding)
end Omega
namespace Omega.List
export _root_.List (append_eq_append_iff_of_size_eq_left append_eq_append_iff_of_size_eq_right dropLast_reverse getElem?_intersperse getElem?_intersperse_two_mul getElem?_intersperse_two_mul_add_one getElem_eq_getElem_intersperse_two_mul getElem_eq_getElem_reverse getElem_intersperse getElem_intersperse_two_mul getElem_intersperse_two_mul_add_one le_max?_getD_of_mem le_max?_get_of_mem length_filterMap_lt_length_iff_exists length_filterMap_pos_iff length_filter_lt_length_iff_exists length_filter_pos_iff length_intersperse length_leftpad length_rightpad max?_eq_some_iff' mem_eraseIdx_iff_getElem mem_eraseIdx_iff_getElem? min?_eq_some_iff' min?_getD_le_of_mem min?_get_le_of_mem tail_dropLast)
end Omega.List
