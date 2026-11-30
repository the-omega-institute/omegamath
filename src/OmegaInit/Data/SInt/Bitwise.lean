module
public import Init.Data.SInt.Bitwise
public import OmegaInit.Data.SInt.Basic
public import OmegaInit.Ext

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Bool.toISize.eq_1 commandDeclare_bitwise_int_theorems__)
end Omega
namespace Omega.Bool
export _root_.Bool (toBitVec_toISize)
end Omega.Bool
namespace Omega.ISize
export _root_.ISize (and_zero ofBitVec_and ofBitVec_intMax ofBitVec_not ofBitVec_or ofBitVec_xor or_zero shiftLeft_or toBitVec_abs toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUSize_and toUSize_not toUSize_or toUSize_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (and_zero or_zero shiftLeft_or toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUInt16_and toUInt16_not toUInt16_or toUInt16_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (and_zero or_zero shiftLeft_or toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUInt32_and toUInt32_not toUInt32_or toUInt32_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (and_zero or_zero shiftLeft_or toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUInt64_and toUInt64_not toUInt64_or toUInt64_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (and_zero not_neg_one not_zero or_zero shiftLeft_or toBitVec_and toBitVec_not toBitVec_or toBitVec_shiftLeft toBitVec_shiftRight toBitVec_xor toUInt8_and toUInt8_not toUInt8_or toUInt8_xor xor_self xor_zero zero_and zero_or zero_xor)
end Omega.Int8
namespace Omega.UInt16
export _root_.UInt16 (toInt16_and toInt16_not toInt16_or toInt16_xor)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (toInt32_and toInt32_not toInt32_or toInt32_xor)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toInt64_and toInt64_not toInt64_or toInt64_xor)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toInt8_and toInt8_not toInt8_or toInt8_xor)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toISize_and toISize_not toISize_or toISize_xor)
end Omega.USize
