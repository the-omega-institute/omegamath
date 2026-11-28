module
public import Init.Data.Order.FactoriesExtra
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Order.ClassesExtra

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.LE
export _root_.LE (ofOrd)
end Omega.LE
namespace Omega.LT
export _root_.LT (ofOrd)
end Omega.LT
namespace Omega.Std
export _root_.Std (isGE_compare isLE_compare)
end Omega.Std
