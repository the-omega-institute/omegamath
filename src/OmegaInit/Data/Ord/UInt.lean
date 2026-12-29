module
public import Init.Data.Ord.UInt
public import OmegaInit.Data.Order.ClassesExtra
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.UInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.UInt16
export _root_.UInt16 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (instLawfulEqOrd instLawfulOrderOrd instOrd instTransOrd)
end Omega.USize
