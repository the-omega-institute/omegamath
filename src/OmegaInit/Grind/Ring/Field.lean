module
public import Init.Grind.Ring.Field
public import OmegaInit.Data.Nat.Div.Basic
public import OmegaInit.Grind.Ring.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.Field.mk.noConfusion)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (Field)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.Field
export _root_.Lean.Grind.Field (add_div casesOn ctorIdx div_add div_eq_mul_inv div_mul div_mul_cancel div_zero eq_inv_of_mul_eq_one intCast_div_of_dvd inv_eq_iff_eq_iff inv_eq_zero_iff inv_inv inv_mul_cancel inv_one inv_zero mk mul_div mul_inv_cancel natCast_div_of_dvd natCast_ne_zero noConfusion noConfusionType rec recOn toCommRing toDiv toInv zero_eq_inv_iff zero_ne_one zpow zpow_add zpow_add_one zpow_natCast zpow_neg zpow_neg_one zpow_one zpow_sub_one zpow_succ zpow_zero)
end Omega.Lean.Grind.Field
namespace Omega.Lean.Grind.Field.noNatZeroDivisors
export _root_.Lean.Grind.Field.noNatZeroDivisors (ofIsCharPZero)
end Omega.Lean.Grind.Field.noNatZeroDivisors
