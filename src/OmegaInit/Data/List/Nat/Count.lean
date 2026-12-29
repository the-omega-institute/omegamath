module
public import Init.Data.List.Nat.Count
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.IsInfix.le_count List.IsInfix.le_countP List.IsPrefix.le_count List.IsPrefix.le_countP List.IsSuffix.le_count List.IsSuffix.le_countP)
end Omega
namespace Omega.List
export _root_.List (countP_replace countP_set count_insert count_replace count_set le_countP_tail le_count_tail)
end Omega.List
namespace Omega.List.Sublist
export _root_.List.Sublist (le_count le_countP)
end Omega.List.Sublist
