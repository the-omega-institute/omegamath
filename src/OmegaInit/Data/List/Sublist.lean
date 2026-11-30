module
public import Init.Data.List.Sublist
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.IsInfix.sublist List.IsPrefix.getElem List.IsPrefix.isInfix List.IsPrefix.length_le List.IsPrefix.map List.IsPrefix.sublist List.IsPrefix.trans List.IsSuffix.isInfix List.IsSuffix.length_le List.IsSuffix.map List.IsSuffix.reverse List.IsSuffix.sublist List.Subset.refl)
end Omega
namespace Omega.List
export _root_.List (append_sublist_append_left cons_prefix_cons cons_sublist_cons drop_sublist drop_subset drop_suffix eq_nil_of_infix_nil eq_nil_of_prefix_nil infix_cons infix_cons_iff infix_iff_suffix_prefix infix_nil infix_refl infix_rfl isInfixOf_internal_iff_isInfix isPrefixOf_iff_prefix mem_of_mem_drop mem_of_mem_take nil_infix nil_prefix nil_sublist nil_suffix prefix_append prefix_cons_iff prefix_iff_eq_take prefix_iff_exists_append_eq prefix_iff_getElem? prefix_nil prefix_refl prefix_rfl replicate_sublist_replicate reverse_prefix reverse_suffix singleton_sublist singleton_suffix_iff_getLast?_eq_some sublist_append_iff sublist_append_left sublist_append_of_sublist_right sublist_append_right sublist_cons_self sublist_nil sublist_of_cons_sublist subset_append_left subset_append_right subset_nil suffix_append suffix_iff_exists_append_eq suffix_iff_exists_eq_append tail_sublist take_prefix take_sublist take_subset)
end Omega.List
namespace Omega.List.Sublist
export _root_.List.Sublist (append append_left append_right eq_of_length eq_of_length_le length_eq length_le mem middle of_sublist_append_right refl subset trans)
end Omega.List.Sublist
