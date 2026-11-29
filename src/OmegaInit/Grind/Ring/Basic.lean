module
public import Init.Grind.Ring.Basic
public import OmegaInit.Grind.Module.Basic
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.CommRing.mk.noConfusion Lean.Grind.CommSemiring.mk.noConfusion Lean.Grind.Ring.mk.noConfusion Lean.Grind.Semiring.mk.noConfusion)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (CommRing CommSemiring IsCharP PowIdentity Ring Semiring no_int_zero_divisors)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.CommRing
export _root_.Lean.Grind.CommRing (casesOn ctorIdx mk mul_comm noConfusion noConfusionType rec recOn toCommSemiring toRing)
end Omega.Lean.Grind.CommRing
namespace Omega.Lean.Grind.CommSemiring
export _root_.Lean.Grind.CommSemiring (casesOn ctorIdx mk mul_comm mul_left_comm mul_pow noConfusion noConfusionType rec recOn toSemiring)
end Omega.Lean.Grind.CommSemiring
namespace Omega.Lean.Grind.IsCharP
export _root_.Lean.Grind.IsCharP (casesOn intCast_emod intCast_eq_zero_iff intCast_ext_iff mk mk' natCast_emod natCast_eq_iff_of_lt natCast_eq_zero_iff natCast_eq_zero_iff_of_lt natCast_ext natCast_ext_iff ofNat_emod ofNat_eq_iff_of_lt ofNat_eq_zero_iff ofNat_eq_zero_iff_of_lt ofNat_ext ofNat_ext_iff rec recOn)
end Omega.Lean.Grind.IsCharP
namespace Omega.Lean.Grind.PowIdentity
export _root_.Lean.Grind.PowIdentity (casesOn mk pow pow_eq rec recOn)
end Omega.Lean.Grind.PowIdentity
namespace Omega.Lean.Grind.Ring
export _root_.Lean.Grind.Ring (casesOn ctorIdx intCast intCast_add intCast_eq_ofNat_of_nonneg intCast_eq_ofNat_of_nonpos intCast_mul intCast_mul_comm intCast_mul_left_comm intCast_natCast intCast_natCast_add_one intCast_nat_add intCast_nat_sub intCast_neg intCast_negSucc intCast_neg_one intCast_ofNat intCast_one intCast_pow intCast_sub intCast_zero mk mul_neg neg_add_cancel neg_eq_mul_neg_one neg_eq_neg_one_mul neg_mul neg_ofNat_sub neg_zsmul noConfusion noConfusionType ofNat_sub rec recOn sub_eq_add_neg toAddCommGroup toIntModule toNeg toSemiring toSub zsmul zsmul_eq_intCast_mul zsmul_natCast_eq_nsmul)
end Omega.Lean.Grind.Ring
namespace Omega.Lean.Grind.Semiring
export _root_.Lean.Grind.Semiring (add_assoc add_comm add_zero casesOn ctorIdx left_distrib mk mul_assoc mul_one mul_zero natCast natCast_add natCast_eq_ofNat natCast_mul natCast_mul_comm natCast_mul_left_comm natCast_one natCast_pow natCast_succ natCast_zero noConfusion noConfusionType npow nsmul nsmul_eq_natCast_mul nsmul_eq_ofNat_mul ofNat ofNat_add ofNat_eq_natCast ofNat_mul ofNat_succ one_mul one_pow pow_add pow_add_congr pow_one pow_succ pow_two pow_zero rec recOn right_distrib toAdd toMul toNatModule zero_mul)
end Omega.Lean.Grind.Semiring
