module
public import Init.Grind.Util
public import OmegaInit.Data.Cast
public import OmegaInit.Grind.Tactics
public meta import OmegaInit.Grind.Tactics
public meta import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Decidable.isFalse.congr_simp Decidable.isTrue.congr_simp)
end Omega
namespace Omega.Lean.Grind
export _root_.Lean.Grind (EqMatch Marker MatchCond PreMatchCond abstractFn alreadyNorm eqBwdPattern eqMatchUnexpander markerUnexpander matchCondUnexpander natCastUnexpander nestedDecidable nestedDecidable_congr nestedProof nestedProofUnexpander nestedProof_congr offset offsetUnexpander simpMatchDiscrsOnly)
end Omega.Lean.Grind
