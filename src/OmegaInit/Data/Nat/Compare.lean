module
public import Init.Data.Nat.Compare
public import OmegaInit.Data.Order.ClassesExtra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (compare_eq_ite_lt compare_eq_ite_le compare_swap compare_eq_eq compare_eq_lt compare_eq_gt
  compare_ne_gt compare_ne_lt isLE_compare isGE_compare instLawfulOrderOrd)
end Omega.Nat
