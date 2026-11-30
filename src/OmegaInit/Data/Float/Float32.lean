module
public import Init.Data.Float.Float32
public import OmegaInit.Data.Float.Float
public import OmegaInit.Data.Float.Model.Float32

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float32 Float32.ofModel.inj Float32.ofModel.noConfusion Float32.ofModel.sizeOf_spec instDecidableEqFloat32 instDecidableEqFloat32.decEq instDecidableEqFloat32.decEq.match_1 instDivFloat32 instMulFloat32 instNonemptyFloat32)
end Omega
namespace Omega.Float32
export _root_.Float32 (casesOn ctorIdx div inf mul nan neg noConfusion noConfusionType ofBits ofModel rec recOn toBits toModel)
end Omega.Float32
namespace Omega.UInt64
export _root_.UInt64 (toFloat32)
end Omega.UInt64
