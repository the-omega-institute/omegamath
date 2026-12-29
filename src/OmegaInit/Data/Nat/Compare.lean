module
public import Init.Data.Nat.Compare
public import OmegaInit.Data.Order.ClassesExtra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Nat
export _root_.Nat (compare_eq_eq compare_eq_gt compare_eq_ite_le compare_eq_ite_lt compare_eq_lt compare_ne_gt compare_ne_lt compare_swap instLawfulOrderOrd isGE_compare isLE_compare)
end Omega.Nat
