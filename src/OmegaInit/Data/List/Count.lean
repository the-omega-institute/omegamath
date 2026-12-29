module
public import Init.Data.List.Count
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Data.Zero
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.IsInfix.countP_le List.IsInfix.count_le List.IsPrefix.countP_le List.IsPrefix.count_le List.IsSuffix.countP_le List.IsSuffix.count_le List.count.eq_1 List.countP.eq_1 List.countP.go.eq_1 List.countP.go.eq_2 List.countP.go.eq_def)
end Omega
namespace Omega.List
export _root_.List (boole_getElem_le_count boole_getElem_le_countP countP_append countP_congr countP_cons countP_cons_of_neg countP_cons_of_pos countP_eq_length countP_eq_length_filter countP_eq_zero countP_filter countP_filterMap countP_flatMap countP_flatten countP_go_eq_add countP_le_length countP_map countP_mono_left countP_nil countP_pos_iff countP_replicate countP_reverse countP_singleton countP_tail_le count_append count_concat_self count_cons count_cons_of_ne count_cons_self count_eq_countP count_eq_countP' count_eq_length count_eq_length_filter count_eq_zero count_eq_zero_of_not_mem count_erase count_erase_of_ne count_erase_self count_filter count_filterMap count_flatMap count_flatten count_le_count_cons count_le_count_map count_le_length count_nil count_pos_iff count_replicate count_replicate_self count_reverse count_singleton count_singleton_self count_tail count_tail_le filter_beq filter_eq length_eq_countP_add_countP length_filterMap_eq_countP not_mem_of_count_eq_zero one_le_countP_iff one_le_count_iff replicate_count_eq_of_count_eq_length replicate_sublist_iff)
end Omega.List
namespace Omega.List.Sublist
export _root_.List.Sublist (countP_le count_le)
end Omega.List.Sublist
namespace Omega.Std.Internal.List
export _root_.Std.Internal.List (countP_eq_zero_of_forall not_of_countP_eq_zero_of_mem)
end Omega.Std.Internal.List
