module
public import Init.GrindInstances.Ring.Int
public import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.Int.Pow
public import OmegaInit.Grind.Ring.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (instCommRingInt instIsCharPIntOfNatNat instNoNatZeroDivisorsInt)
end Omega.Lean.Grind
