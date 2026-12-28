module
public import Init.Data.SInt.Float32
public import OmegaInit.Data.Float.Float32
public import OmegaInit.Data.SInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Float32
export _root_.Float32 (toISize toInt16 toInt32 toInt64 toInt8)
end Omega.Float32
namespace Omega.ISize
export _root_.ISize (toFloat32)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (toFloat32)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (toFloat32)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (toFloat32)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (toFloat32)
end Omega.Int8
