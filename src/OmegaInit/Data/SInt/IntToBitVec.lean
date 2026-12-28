module
public import Init.Data.SInt.IntToBitVec
public import OmegaInit.Data.SInt.Bitwise
public import OmegaInit.Data.SInt.Lemmas
public import OmegaInit.Data.UInt.IntToBitVec

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ISize.toBitVec32.congr_simp ISize.toBitVec64.congr_simp)
end Omega
namespace Omega.Bool
export _root_.Bool (toBitVec32_toISize toBitVec64_toISize)
end Omega.Bool
namespace Omega.ISize
export _root_.ISize (eq_iff_toBitVec32_eq eq_iff_toBitVec64_eq le_iff_toBitVec32_sle le_iff_toBitVec64_sle lt_iff_toBitVec32_slt lt_iff_toBitVec64_slt ne_iff_toBitVec32_ne ne_iff_toBitVec64_ne toBitVec32_abs toBitVec32_add toBitVec32_and toBitVec32_div toBitVec32_eq_toBitVec toBitVec32_max toBitVec32_maxValue toBitVec32_min toBitVec32_minValue toBitVec32_mod toBitVec32_mul toBitVec32_neg toBitVec32_not toBitVec32_ofBitVec toBitVec32_ofInt toBitVec32_ofNat toBitVec32_or toBitVec32_shiftLeft toBitVec32_shiftRight toBitVec32_sub toBitVec32_toInt16 toBitVec32_toInt32 toBitVec32_toInt64 toBitVec32_toInt8 toBitVec32_toUSize toBitVec32_xor toBitVec64_abs toBitVec64_add toBitVec64_and toBitVec64_div toBitVec64_eq_toBitVec toBitVec64_max toBitVec64_maxValue toBitVec64_min toBitVec64_minValue toBitVec64_mod toBitVec64_mul toBitVec64_neg toBitVec64_not toBitVec64_ofBitVec toBitVec64_ofInt toBitVec64_ofNat toBitVec64_or toBitVec64_shiftLeft toBitVec64_shiftRight toBitVec64_sub toBitVec64_toInt16 toBitVec64_toInt32 toBitVec64_toInt64 toBitVec64_toInt8 toBitVec64_toUSize toBitVec64_xor)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (toBitVec32_toISize toBitVec64_toISize)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (toBitVec32_toISize toBitVec64_toISize)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (toBitVec32_toISize toBitVec64_toISize)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (toBitVec32_toISize toBitVec64_toISize)
end Omega.Int8
namespace Omega.USize
export _root_.USize (toBitVec32_toISize toBitVec64_toISize)
end Omega.USize
