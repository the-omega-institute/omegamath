module
public import Init.Data.Ord.SInt
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.SInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.ISize
export _root_.ISize (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.Int8
