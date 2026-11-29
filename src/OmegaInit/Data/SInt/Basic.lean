module
public import Init.Data.SInt.Basic
public import OmegaInit.Data.ToString.Extra
public import OmegaInit.Data.UInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ISize ISize.decEq.match_1 ISize.toBitVec.inj Int16 Int16.decEq.match_1 Int16.toBitVec.inj Int32 Int32.decEq.match_1 Int32.toBitVec.inj Int64 Int64.decEq.match_1 Int64.toBitVec.inj Int8 Int8.decEq.match_1 Int8.pow.match_1 Int8.toBitVec.inj instAddISize instAddInt16 instAddInt32 instAddInt64 instAddInt8 instAndOpISize instAndOpInt16 instAndOpInt32 instAndOpInt64 instAndOpInt8 instComplementISize instComplementInt16 instComplementInt32 instComplementInt64 instComplementInt8 instDecidableEqISize instDecidableEqInt16 instDecidableEqInt32 instDecidableEqInt64 instDecidableEqInt8 instDivISize instDivInt16 instDivInt32 instDivInt64 instDivInt8 instLEISize instLEInt16 instLEInt32 instLEInt64 instLEInt8 instLTISize instLTInt16 instLTInt32 instLTInt64 instLTInt8 instMaxISize instMaxInt16 instMaxInt32 instMaxInt64 instMaxInt8 instMinISize instMinInt16 instMinInt32 instMinInt64 instMinInt8 instModISize instModInt16 instModInt32 instModInt64 instModInt8 instMulISize instMulInt16 instMulInt32 instMulInt64 instMulInt8 instOrOpISize instOrOpInt16 instOrOpInt32 instOrOpInt64 instOrOpInt8 instPowISizeNat instPowInt16Nat instPowInt32Nat instPowInt64Nat instPowInt8Nat instShiftLeftISize instShiftLeftInt16 instShiftLeftInt32 instShiftLeftInt64 instShiftLeftInt8 instShiftRightISize instShiftRightInt16 instShiftRightInt32 instShiftRightInt64 instShiftRightInt8 instSubISize instSubInt16 instSubInt32 instSubInt64 instSubInt8 instXorOpISize instXorOpInt16 instXorOpInt32 instXorOpInt64 instXorOpInt8)
end Omega
namespace Omega.Bool
export _root_.Bool (toISize)
end Omega.Bool
namespace Omega.ISize
export _root_.ISize (abs add casesOn complement decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofBitVec ofInt ofIntClamp ofIntLE ofNat ofUSize pow rec recOn shiftLeft shiftRight size sub toBitVec toBitVec32 toBitVec64 toInt toInt16 toInt32 toInt64 toInt8 toUSize xor)
end Omega.ISize
namespace Omega.Int16
export _root_.Int16 (add casesOn complement decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofInt ofIntClamp ofIntLE ofNat ofUInt16 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt32 toInt64 toInt8 toUInt16 xor)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (add casesOn complement decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofInt ofIntClamp ofIntLE ofNat ofUInt32 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt16 toInt64 toInt8 toUInt32 xor)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (add casesOn complement decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofInt ofIntClamp ofIntLE ofNat ofUInt64 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt16 toInt32 toInt8 toUInt64 xor)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (add casesOn complement decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofInt ofIntClamp ofIntLE ofNat ofUInt8 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt16 toInt32 toInt64 toUInt8 xor)
end Omega.Int8
namespace Omega.UInt16
export _root_.UInt16 (toInt16)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (toInt32)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toInt64)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toInt8)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toISize)
end Omega.USize
