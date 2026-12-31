module
public import Init.Grind.Ring.Envelope
public import OmegaInit.Core
public import OmegaInit.Grind.Ordered.Ring

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.Ring.OfSemiring.Q.ind Lean.Grind.Ring.OfSemiring.Q.liftOn₂ Lean.Grind.Ring.OfSemiring.Q.liftOn₂.eq_1 Lean.Grind.Ring.OfSemiring.Q.mk Lean.Grind.Ring.OfSemiring.Q.mk.eq_1 Lean.Grind.Ring.OfSemiring.intCast.eq_1 Lean.Grind.Ring.OfSemiring.natCast.eq_1 Lean.Grind.Ring.OfSemiring.npow.match_1 Lean.Grind.Ring.OfSemiring.r.eq_1 Lean.Grind.Ring.OfSemiring.r.match_1 Lean.Grind.Ring.OfSemiring.sub.match_1 Lean.Grind.Ring.OfSemiring.toQ.eq_1 Quot.lift.congr_simp)
end Omega
namespace Omega.Lean.Grind.CommRing.OfCommSemiring
export _root_.Lean.Grind.CommRing.OfCommSemiring (instAddQ instAssociativeHAdd instAssociativeHMul instCommutativeHAdd instCommutativeHMul instHPowQNat instIntCastQ instMulQ instNatCastQ instOfNatQ toQUnexpander)
end Omega.Lean.Grind.CommRing.OfCommSemiring
namespace Omega.Lean.Grind.Ring.OfSemiring
export _root_.Lean.Grind.Ring.OfSemiring (Q instAssociativeHAdd instAssociativeHMul instCommutativeHAdd intCast intCast_ofNat natCast r r_rfl r_sym r_trans toQ)
end Omega.Lean.Grind.Ring.OfSemiring
