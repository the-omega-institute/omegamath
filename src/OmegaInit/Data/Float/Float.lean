module
public import Init.Data.Float.Float
public import OmegaInit.Data.Float.Model.Float
public import OmegaInit.Data.ToString.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float Float.ofModel.inj Float.ofModel.noConfusion Float.ofModel.sizeOf_spec instDecidableEqFloat instDecidableEqFloat.decEq instDecidableEqFloat.decEq.match_1 instNonemptyFloat)
end Omega
namespace Omega.Float
export _root_.Float (casesOn ctorIdx inf nan noConfusion noConfusionType ofBits ofModel rec recOn toBits toModel)
end Omega.Float
