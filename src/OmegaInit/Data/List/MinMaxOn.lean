module
public import Init.Data.List.MinMaxOn
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.List.TakeDrop
public import OmegaInit.Data.Option.Lemmas
public import OmegaInit.Data.Order.MinMaxOn

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.foldl.eq_def List.foldl.induct_unfolding List.foldl.match_1.congr_eq_1 List.foldl.match_1.congr_eq_2 List.maxOn.congr_simp List.maxOn?.congr_simp List.minOn.congr_simp List.minOn?.congr_simp List.minOn?_cons_eq_some_minOn.match_1)
end Omega
namespace Omega.List
export _root_.List (apply_get_minOn?_le_of_mem apply_maxOn_le_apply_maxOn_of_subset apply_maxOn_le_iff apply_maxOn_lt_iff apply_maxOn_take_le apply_minOn_append_le_left apply_minOn_append_le_right apply_minOn_le_apply_minOn_of_subset apply_minOn_le_iff apply_minOn_le_of_mem apply_minOn_lt_iff get_maxOn? get_minOn? isSome_maxOn?_iff isSome_maxOn?_of_mem isSome_minOn?_iff isSome_minOn?_of_mem le_apply_get_maxOn?_of_mem le_apply_maxOn_append_left le_apply_maxOn_append_right le_apply_maxOn_iff le_apply_maxOn_of_mem le_apply_minOn_iff le_apply_minOn_take lt_apply_maxOn_iff lt_apply_minOn_iff max?_eq_min? maxOn maxOn? maxOn?_append maxOn?_cons maxOn?_cons_eq_some_maxOn maxOn?_eq_if maxOn?_eq_ite maxOn?_eq_minOn? maxOn?_eq_some_maxOn maxOn?_id maxOn?_mem maxOn?_nil maxOn?_replicate maxOn?_replicate_of_pos maxOn?_singleton maxOn_append maxOn_cons maxOn_cons_cons maxOn_cons_cons_nil maxOn_eq_get_maxOn? maxOn_eq_head maxOn_eq_max maxOn_eq_minOn maxOn_eq_of_maxOn?_eq_some maxOn_id maxOn_mem maxOn_replicate maxOn_singleton max_eq_min max_map max_map_eq_max minOn minOn? minOn?_append minOn?_cons minOn?_cons_eq_some_minOn minOn?_eq_if minOn?_eq_ite minOn?_eq_some_minOn minOn?_id minOn?_mem minOn?_nil minOn?_replicate minOn?_replicate_of_pos minOn?_singleton minOn_append minOn_cons minOn_cons_cons minOn_cons_cons_nil minOn_eq_get_minOn? minOn_eq_head minOn_eq_min minOn_eq_of_minOn?_eq_some minOn_id minOn_mem minOn_replicate minOn_singleton min_eq_max min_map min_map_eq_min)
end Omega.List
