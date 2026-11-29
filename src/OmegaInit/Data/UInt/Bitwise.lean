module
public import Init.Data.UInt.Bitwise
public import OmegaInit.Data.Nat.Bitwise
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.UInt.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Bool
export _root_.Bool (toBitVec_toUSize)
end Omega.Bool
namespace Omega.UInt16
export _root_.UInt16 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toNat_or toNat_shiftLeft)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toNat_and)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor)
end Omega.USize
