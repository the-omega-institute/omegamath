module
public import Init.Data.List.Sublist
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.IsInfix.sublist List.IsPrefix.isInfix List.IsPrefix.sublist List.IsSuffix.isInfix List.IsSuffix.sublist List.Subset.refl)
end Omega
namespace Omega.List
export _root_.List (append_sublist_append_left cons_sublist_cons drop_sublist drop_subset drop_suffix mem_of_mem_drop nil_sublist replicate_sublist_replicate singleton_sublist sublist_append_iff sublist_append_left sublist_append_right sublist_cons_self sublist_nil sublist_of_cons_sublist subset_append_left subset_append_right subset_nil tail_sublist take_prefix take_sublist take_subset)
end Omega.List
namespace Omega.List.Sublist
export _root_.List.Sublist (append append_left append_right eq_of_length length_eq length_le mem refl subset trans)
end Omega.List.Sublist
