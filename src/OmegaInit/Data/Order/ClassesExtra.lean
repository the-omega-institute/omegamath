module
public import Init.Data.Order.ClassesExtra
public import OmegaInit.Data.Ord.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std
export _root_.Std (LawfulOrderCmp LawfulOrderOrd)
end Omega.Std
namespace Omega.Std.LawfulOrderOrd
export _root_.Std.LawfulOrderOrd (casesOn isGE_compare isGE_compare_eq_false isLE_compare isLE_compare_eq_false mk rec recOn)
end Omega.Std.LawfulOrderOrd
