module
public import Init.Grind.Ordered.Rat
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.GrindInstances.Ring.Rat

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (instIsLinearOrderRat instLawfulOrderLTRat instOrderedAddRat instOrderedRingRat)
end Omega.Lean.Grind
