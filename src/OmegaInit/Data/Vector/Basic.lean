module
public import Init.Data.Vector.Basic
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector Vector.mk.inj Vector.mk.noConfusion)
end Omega
namespace Omega.Vector
export _root_.Vector (casesOn cast flatMap flatten get instBEq instGetElemNatLt isEqv mk noConfusion noConfusionType rec recOn replicate size_toArray toArray toList)
end Omega.Vector
