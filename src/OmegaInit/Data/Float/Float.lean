module
public import Init.Data.Float.Float
public import OmegaInit.Data.Float.Model.Float
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float Float.ofModel.inj Float.ofModel.noConfusion Float.ofModel.sizeOf_spec instBEqFloat instDecidableEqFloat instDecidableEqFloat.decEq instDecidableEqFloat.decEq.match_1 instDivFloat instInhabitedFloat instMulFloat instNonemptyFloat instToStringFloat)
end Omega
namespace Omega.Float
export _root_.Float (beq casesOn ctorIdx div inf mul nan neg noConfusion noConfusionType ofBits ofModel rec recOn toBits toModel toString)
end Omega.Float
namespace Omega.UInt64
export _root_.UInt64 (toFloat)
end Omega.UInt64
