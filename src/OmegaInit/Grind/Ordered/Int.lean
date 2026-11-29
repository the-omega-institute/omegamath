module
public import Init.Grind.Ordered.Int
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.GrindInstances.Ring.Int

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (instIsLinearOrderInt instLawfulOrderLTInt instOrderedAddInt instOrderedRingInt)
end Omega.Lean.Grind
