module
public import Init.Data.Float.Float
public import OmegaInit.Data.Float.Model.Float
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float Float.ofModel.inj Float.ofModel.noConfusion Float.ofModel.sizeOf_spec instAddFloat instBEqFloat instDecidableEqFloat instDecidableEqFloat.decEq instDecidableEqFloat.decEq.match_1 instDivFloat instInhabitedFloat instLEFloat instLTFloat instMaxFloat instMinFloat instMulFloat instNegFloat instNonemptyFloat instReprAtomFloat instReprFloat instSubFloat instToStringFloat)
end Omega
namespace Omega.Float
export _root_.Float (abs add beq casesOn ctorIdx decLe decLt div fma inf isFinite isInf isNaN le lt mul nan neg noConfusion noConfusionType ofBits ofModel rec recOn repr sqrt sub toBits toModel toString toUInt16 toUInt32 toUInt64 toUInt8 toUSize)
end Omega.Float
namespace Omega.UInt16
export _root_.UInt16 (toFloat)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (toFloat)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toFloat)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toFloat)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toFloat)
end Omega.USize
