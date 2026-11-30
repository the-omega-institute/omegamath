module
public import Init.Data.UInt.Bitwise
public import OmegaInit.Data.Nat.Bitwise
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.UInt.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Bool.toUSize.eq_1)
end Omega
namespace Omega.Bool
export _root_.Bool (toBitVec_toUSize)
end Omega.Bool
namespace Omega.UInt16
export _root_.UInt16 (and_zero ofBitVec_and ofBitVec_not ofBitVec_or ofBitVec_xor or_zero toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUSize_and toUSize_or toUSize_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (and_zero ofBitVec_and ofBitVec_not ofBitVec_or ofBitVec_xor or_zero toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toNat_or toNat_shiftLeft toUSize_and toUSize_or toUSize_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (and_zero ofBitVec_and ofBitVec_not ofBitVec_or ofBitVec_xor or_zero toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (and_zero not_neg_one not_zero ofBitVec_and ofBitVec_not ofBitVec_or ofBitVec_xor or_zero toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toNat_and toUInt16_and toUInt16_or toUInt16_xor toUInt32_and toUInt32_or toUInt32_xor toUInt64_and toUInt64_or toUInt64_xor toUSize_and toUSize_or toUSize_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (and_zero ofBitVec_and ofBitVec_not ofBitVec_or ofBitVec_xor or_zero toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUInt64_and toUInt64_or toUInt64_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.USize
