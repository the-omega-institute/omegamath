module
public import Init.Grind.Norm
public import OmegaInit.Data.BitVec.Bootstrap
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.Int.Linear
public import OmegaInit.Data.Int.Pow
public import OmegaInit.Data.Rat.Lemmas
public import OmegaInit.Grind.Ring.OfScientific
public import OmegaInit.Omega

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.lt.eq_1 Nat.lt.eq_1)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (beq_eq_decide_eq bne_eq_decide_not_eq cond_eq_ite imp_false_eq natCast_add natCast_div natCast_id natCast_mod natCast_mul natCast_pow not_ite smul_int_eq_mul smul_nat_eq_mul zero_sub)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.Int
export _root_.Lean.Grind.Int (lt_eq pow_one sign_eq subNatNat_eq)
end Omega.Lean.Grind.Int
namespace Omega.Lean.Grind.Nat
export _root_.Lean.Grind.Nat (lt_eq pow_one)
end Omega.Lean.Grind.Nat
