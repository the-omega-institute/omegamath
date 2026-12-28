module
public import Init.Data.Float.Float32
public import OmegaInit.Data.Float.Float
public import OmegaInit.Data.Float.Model.Float32

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float32 Float32.ofModel.inj Float32.ofModel.noConfusion Float32.ofModel.sizeOf_spec instAddFloat32 instBEqFloat32 instDecidableEqFloat32 instDecidableEqFloat32.decEq instDecidableEqFloat32.decEq.match_1 instDivFloat32 instInhabitedFloat32 instLEFloat32 instLTFloat32 instMaxFloat32 instMinFloat32 instMulFloat32 instNegFloat32 instNonemptyFloat32 instReprAtomFloat32 instSubFloat32)
end Omega
namespace Omega.Float32
export _root_.Float32 (abs add beq casesOn ctorIdx decLe decLt div fma inf isFinite isInf isNaN le lt mul nan neg noConfusion noConfusionType ofBits ofModel rec recOn sqrt sub toBits toModel toUInt16 toUInt32 toUInt64 toUInt8 toUSize)
end Omega.Float32
namespace Omega.UInt16
export _root_.UInt16 (toFloat32)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (toFloat32)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (toFloat32)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (toFloat32)
end Omega.UInt8
namespace Omega.USize
export _root_.USize (toFloat32)
end Omega.USize
