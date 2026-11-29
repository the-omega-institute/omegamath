module
public import Init.GrindInstances.Ring.BitVec
public import OmegaInit.Data.BitVec.Lemmas
public import OmegaInit.Grind.Ring.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (instCommRingBitVec instIsCharPBitVecHPowNatOfNat)
end Omega.Lean.Grind
