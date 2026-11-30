module
public import Init.Data.UInt.Basic
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.UInt.BasicAux

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (UInt8.pow.match_1 instAddUInt16 instAddUInt64 instAddUInt8 instAndOpUInt16 instAndOpUInt32 instAndOpUInt64 instAndOpUInt8 instAndOpUSize instComplementUInt16 instComplementUInt32 instComplementUInt64 instComplementUInt8 instComplementUSize instDivUInt16 instDivUInt32 instDivUInt64 instDivUInt8 instDivUSize instHModUInt16Nat instHModUInt32Nat instHModUInt64Nat instHModUInt8Nat instHModUSizeNat instLEUInt16 instLEUInt64 instLTUInt16 instLTUInt64 instMaxUInt16 instMaxUInt64 instMaxUInt8 instMaxUSize instMinUInt16 instMinUInt64 instMinUInt8 instMinUSize instModUInt16 instModUInt32 instModUInt64 instModUInt8 instModUSize instMulUInt16 instMulUInt32 instMulUInt64 instMulUInt8 instMulUSize instNegUInt16 instNegUInt32 instNegUInt64 instNegUInt8 instNegUSize instOrOpUInt16 instOrOpUInt32 instOrOpUInt64 instOrOpUInt8 instOrOpUSize instPowUInt16Nat instPowUInt32Nat instPowUInt64Nat instPowUInt8Nat instPowUSizeNat instShiftLeftUInt16 instShiftLeftUInt32 instShiftLeftUInt64 instShiftLeftUInt8 instShiftLeftUSize instShiftRightUInt16 instShiftRightUInt32 instShiftRightUInt64 instShiftRightUInt8 instShiftRightUSize instSubUInt16 instSubUInt64 instSubUInt8 instXorOpUInt16 instXorOpUInt32 instXorOpUInt64 instXorOpUInt8 instXorOpUSize)
end Omega
namespace Omega.Bool
export _root_.Bool (toUInt16 toUInt32 toUInt64 toUInt8 toUSize)
end Omega.Bool
namespace Omega.UInt16
export _root_.UInt16 (add complement decLe decLt div land le lor lt mod modn mul neg ofFin ofInt pow shiftLeft shiftRight sub toUSize xor)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (complement div land le lor lt mod modn mul neg ofFin ofInt pow shiftLeft shiftRight toUSize xor)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (add complement decLe decLt div land le lor lt mod modn mul neg ofFin ofInt pow shiftLeft shiftRight sub toUSize xor)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (add complement div land lor mod modn mul neg ofFin ofInt pow shiftLeft shiftRight sub toAsciiLower toAsciiUpper toUSize xor)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (complement div land le_size lor mod modn mul neg ofFin ofInt ofNat32 pow shiftLeft shiftRight size_le toBitVec32 toBitVec64 toUInt16 toUInt32 toUInt64 toUInt8 xor)
end Omega.USize
