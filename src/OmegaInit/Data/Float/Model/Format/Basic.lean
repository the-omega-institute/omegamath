module
public import Init.Data.Float.Model.Format.Basic
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Nat.Log2
public import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.Model.Format.mk.inj Float.Model.Format.mk.noConfusion Float.Model.Format.mk.sizeOf_spec)
end Omega
namespace Omega.Float.Model
export _root_.Float.Model (Format totalExponent)
end Omega.Float.Model
namespace Omega.Float.Model.Format
export _root_.Float.Model.Format (binary32 binary64 casesOn ctorIdx exponentBias exponentBits he hm mantissaBits mantissaBitsWithoutImplicit minExponent mk noConfusion noConfusionType numBits rec recOn targetExponent)
end Omega.Float.Model.Format
