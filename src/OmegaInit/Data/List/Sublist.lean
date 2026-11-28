module
public import Init.Data.List.Sublist
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.IsInfix.sublist List.IsPrefix.isInfix List.IsPrefix.sublist List.IsSuffix.isInfix List.IsSuffix.sublist)
end Omega
namespace Omega.List
export _root_.List (nil_sublist replicate_sublist_replicate sublist_append_left sublist_append_right sublist_cons_self tail_sublist)
end Omega.List
namespace Omega.List.Sublist
export _root_.List.Sublist (eq_of_length length_le refl trans)
end Omega.List.Sublist
