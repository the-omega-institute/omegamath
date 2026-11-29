module
public import Init.Grind.Ring.Envelope
public import OmegaInit.Core
public import OmegaInit.Grind.Ordered.Ring

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.Ring.OfSemiring.Q.mk Lean.Grind.Ring.OfSemiring.npow.match_1 Lean.Grind.Ring.OfSemiring.r.match_1 Lean.Grind.Ring.OfSemiring.sub.match_1 Quot.lift.congr_simp)
end Omega
namespace Omega.Lean.Grind.Ring.OfSemiring
export _root_.Lean.Grind.Ring.OfSemiring (Q natCast r toQ)
end Omega.Lean.Grind.Ring.OfSemiring
