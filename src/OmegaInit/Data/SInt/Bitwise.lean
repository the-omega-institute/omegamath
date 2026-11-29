module
public import Init.Data.SInt.Bitwise
public import OmegaInit.Data.SInt.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Bool
export _root_.Bool (toBitVec_toISize)
end Omega.Bool
namespace Omega.ISize
export _root_.ISize (toBitVec_abs toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.Int8
