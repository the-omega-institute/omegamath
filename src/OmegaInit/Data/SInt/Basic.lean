module
public import Init.Data.SInt.Basic
public import OmegaInit.Data.ToString.Extra
public import OmegaInit.Data.UInt.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (ISize ISize.decEq.match_1 ISize.ofUSize.inj ISize.ofUSize.noConfusion ISize.ofUSize.sizeOf_spec ISize.toBitVec.inj Int16 Int16.decEq.match_1 Int16.ofUInt16.inj Int16.ofUInt16.noConfusion Int16.ofUInt16.sizeOf_spec Int16.toBitVec.inj Int32 Int32.decEq.match_1 Int32.ofUInt32.inj Int32.ofUInt32.noConfusion Int32.ofUInt32.sizeOf_spec Int32.toBitVec.inj Int64 Int64.decEq.match_1 Int64.ofUInt64.inj Int64.ofUInt64.noConfusion Int64.ofUInt64.sizeOf_spec Int64.toBitVec.inj Int8 Int8.decEq.match_1 Int8.ofUInt8.inj Int8.ofUInt8.noConfusion Int8.ofUInt8.sizeOf_spec Int8.pow.match_1 Int8.toBitVec.inj instAddISize instAddInt16 instAddInt32 instAddInt64 instAddInt8 instAndOpISize instAndOpInt16 instAndOpInt32 instAndOpInt64 instAndOpInt8 instComplementISize instComplementInt16 instComplementInt32 instComplementInt64 instComplementInt8 instDecidableEqISize instDecidableEqInt16 instDecidableEqInt32 instDecidableEqInt64 instDecidableEqInt8 instDivISize instDivInt16 instDivInt32 instDivInt64 instDivInt8 instHashableISize instHashableInt16 instHashableInt32 instHashableInt64 instHashableInt8 instInhabitedISize instInhabitedInt16 instInhabitedInt32 instInhabitedInt64 instInhabitedInt8 instLEISize instLEInt16 instLEInt32 instLEInt64 instLEInt8 instLTISize instLTInt16 instLTInt32 instLTInt64 instLTInt8 instMaxISize instMaxInt16 instMaxInt32 instMaxInt64 instMaxInt8 instMinISize instMinInt16 instMinInt32 instMinInt64 instMinInt8 instModISize instModInt16 instModInt32 instModInt64 instModInt8 instMulISize instMulInt16 instMulInt32 instMulInt64 instMulInt8 instOrOpISize instOrOpInt16 instOrOpInt32 instOrOpInt64 instOrOpInt8 instPowISizeNat instPowInt16Nat instPowInt32Nat instPowInt64Nat instPowInt8Nat instReprAtomISize instReprAtomInt16 instReprAtomInt32 instReprAtomInt64 instReprAtomInt8 instReprISize instReprInt16 instReprInt32 instReprInt64 instReprInt8 instShiftLeftISize instShiftLeftInt16 instShiftLeftInt32 instShiftLeftInt64 instShiftLeftInt8 instShiftRightISize instShiftRightInt16 instShiftRightInt32 instShiftRightInt64 instShiftRightInt8 instSubISize instSubInt16 instSubInt32 instSubInt64 instSubInt8 instToStringISize instToStringInt16 instToStringInt32 instToStringInt64 instToStringInt8 instXorOpISize instXorOpInt16 instXorOpInt32 instXorOpInt64 instXorOpInt8)
end Omega
namespace Omega.Bool
export _root_.Bool (toISize toInt16 toInt32 toInt64 toInt8)
end Omega.Bool
namespace Omega.ISize
export _root_.ISize (abs add casesOn complement ctorIdx decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofBitVec ofInt ofIntClamp ofIntLE ofIntTruncate ofNat ofUSize pow rec recOn shiftLeft shiftRight size sub toBitVec toBitVec32 toBitVec64 toInt toInt16 toInt32 toInt64 toInt8 toNatClampNeg toUSize xor)
end Omega.ISize
namespace Omega.Int
export _root_.Int (toISize toInt16 toInt32 toInt64 toInt8)
end Omega.Int
namespace Omega.Int16
export _root_.Int16 (abs add casesOn complement ctorIdx decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofBitVec ofInt ofIntClamp ofIntLE ofIntTruncate ofNat ofUInt16 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt32 toInt64 toInt8 toNatClampNeg toUInt16 xor)
end Omega.Int16
namespace Omega.Int32
export _root_.Int32 (abs add casesOn complement ctorIdx decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofBitVec ofInt ofIntClamp ofIntLE ofIntTruncate ofNat ofUInt32 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt16 toInt64 toInt8 toNatClampNeg toUInt32 xor)
end Omega.Int32
namespace Omega.Int64
export _root_.Int64 (abs add casesOn complement ctorIdx decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofBitVec ofInt ofIntClamp ofIntLE ofIntTruncate ofNat ofUInt64 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt16 toInt32 toInt8 toNatClampNeg toUInt64 xor)
end Omega.Int64
namespace Omega.Int8
export _root_.Int8 (abs add casesOn complement ctorIdx decEq decLe decLt div instNeg instOfNat land le lor lt maxValue minValue mod mul neg noConfusion noConfusionType ofBitVec ofInt ofIntClamp ofIntLE ofIntTruncate ofNat ofUInt8 pow rec recOn shiftLeft shiftRight size sub toBitVec toISize toInt toInt16 toInt32 toInt64 toNatClampNeg toUInt8 xor)
end Omega.Int8
namespace Omega.Nat
export _root_.Nat (toISize toInt16 toInt32 toInt64 toInt8)
end Omega.Nat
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
