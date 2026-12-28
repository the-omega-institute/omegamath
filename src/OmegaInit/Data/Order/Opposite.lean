module
public import Init.Data.Order.Opposite
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Order.ClassesExtra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.LE
export _root_.LE (le_opposite_iff opposite opposite_def)
end Omega.LE
namespace Omega.LT
export _root_.LT (lt_opposite_iff opposite opposite_def)
end Omega.LT
namespace Omega.Max
export _root_.Max (min_oppositeMin oppositeMin oppositeMin_def)
end Omega.Max
namespace Omega.Min
export _root_.Min (max_oppositeMax oppositeMax oppositeMax_def)
end Omega.Min
namespace Omega.Std.OppositeOrderInstances
export _root_.Std.OppositeOrderInstances (instDecidableLEOpposite instDecidableLTOpposite instIsLinearOrderOpposite instIsLinearPreorderOpposite instIsPartialOrderOpposite instIsPreorderOpposite instLEAntisymmOpposite instLEAsymmOpposite instLEIrreflOpposite instLEReflOpposite instLESymmOpposite instLETotalOpposite instLETransOpposite instLawfulOrderBEqOpposite instLawfulOrderInfOpposite instLawfulOrderLTOpposite instLawfulOrderLeftLeaningMaxOpposite instLawfulOrderLeftLeaningMinOpposite instLawfulOrderMaxOpposite instLawfulOrderMinOpposite instLawfulOrderOrdOpposite instLawfulOrderSupOpposite)
end Omega.Std.OppositeOrderInstances
