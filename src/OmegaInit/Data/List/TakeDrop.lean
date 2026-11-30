module
public import Init.Data.List.TakeDrop
public import OmegaInit.BinderPredicates
public import OmegaInit.Data.List.Basic
public import OmegaInit.Ext
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.drop.eq_1 List.drop.eq_2 List.drop.eq_3 List.drop.eq_def List.dropWhile.eq_1 List.dropWhile.eq_2 List.dropWhile.eq_def List.head?_dropWhile_not.match_1 List.rotateLeft.eq_1 List.rotateRight.eq_1 List.splitAt.eq_1 List.take.eq_1 List.take.eq_2 List.take.eq_3 List.take.eq_def List.takeWhile.eq_1 List.takeWhile.eq_2 List.takeWhile.eq_def Option.toList.eq_1 Option.toList.eq_2)
end Omega
namespace Omega.List
export _root_.List (all_takeWhile any_dropWhile dropLast_eq_take dropWhile_append dropWhile_append_of_pos dropWhile_beq_eq_self_of_head?_ne dropWhile_cons dropWhile_cons_of_neg dropWhile_cons_of_pos dropWhile_filter dropWhile_filterMap dropWhile_map dropWhile_replicate dropWhile_replicate_eq_filter_not drop_add_one_eq_tail_drop drop_cons drop_drop drop_eq_extract drop_eq_getElem_cons drop_eq_nil_iff drop_eq_nil_of_eq_nil drop_left drop_left' drop_length drop_of_length_le drop_one drop_set drop_tail getElem?_take_of_lt getElem?_take_of_succ head?_dropWhile_not head?_takeWhile head_dropWhile_not head_takeWhile length_drop length_lt_of_drop_ne_nil lt_length_of_take_ne_self map_drop map_take ne_nil_of_drop_ne_nil ne_nil_of_take_ne_nil replace_takeWhile rotateLeft_zero rotateRight_zero set_drop splitAt_eq tail_drop takeWhile_append takeWhile_append_dropWhile takeWhile_append_of_pos takeWhile_cons takeWhile_cons_of_neg takeWhile_cons_of_pos takeWhile_filter takeWhile_filterMap takeWhile_map takeWhile_replicate takeWhile_replicate_eq_filter take_add_one take_append_drop take_append_getElem take_append_getLast take_append_getLast? take_concat_get take_cons take_drop take_eq_nil_iff take_eq_nil_of_eq_nil take_left take_left' take_length take_of_length_le take_set take_succ take_succ_eq_append_getElem take_takeWhile)
end Omega.List
