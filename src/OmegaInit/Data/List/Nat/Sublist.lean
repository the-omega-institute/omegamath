module
public import Init.Data.List.Nat.Sublist
public import OmegaInit.Data.Function
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.IsSuffix.getElem)
end Omega
namespace Omega.List
export _root_.List (append_left_sublist_self append_right_sublist_self append_sublist_of_sublist_left append_sublist_of_sublist_right infix_iff_getElem? prefix_map_iff_of_injective prefix_take_iff prefix_take_le_iff suffix_iff_eq_append suffix_iff_eq_drop suffix_iff_getElem suffix_iff_getElem? suffix_map_iff_of_injective)
end Omega.List
