module
public import Init.Data.List.TakeDrop
public import OmegaInit.Data.List.Basic
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.splitAt.eq_1)
end Omega
namespace Omega.List
export _root_.List (drop_add_one_eq_tail_drop drop_drop drop_eq_getElem_cons drop_eq_nil_iff drop_left drop_length drop_of_length_le drop_one getElem?_take_of_lt length_drop map_drop map_take ne_nil_of_take_ne_nil splitAt_eq takeWhile_append_of_pos takeWhile_cons takeWhile_cons_of_neg takeWhile_cons_of_pos take_append_drop take_append_getElem take_append_getLast take_concat_get take_drop take_eq_nil_of_eq_nil take_left take_length take_of_length_le take_succ_eq_append_getElem)
end Omega.List
