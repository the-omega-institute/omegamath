module
public import Init.GrindInstances.Ring.Fin
public import OmegaInit.Data.Fin.Lemmas
public import OmegaInit.Grind.Ring.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.intCast.eq_1)
end Omega
namespace Omega.Lean.Grind.Fin
export _root_.Lean.Grind.Fin (add_assoc add_comm add_zero instCommRingFinOfNeZeroNat instIsCharPFin instPowIdentityFinOfNatNat intCast_neg left_distrib mul_assoc mul_comm mul_one neg_add_cancel neg_mul ofNat_succ sub_eq_add_neg zero_mul)
end Omega.Lean.Grind.Fin
namespace Omega.Nat
export _root_.Nat (sub_sub_right)
end Omega.Nat
