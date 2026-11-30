module
public import Init.Data.OfScientific
public import OmegaInit.Data.Float.Float32
public import OmegaInit.Data.OfScientific.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Float.exactlyRepresentablePowersOfTen.eq_1 Float.ofInt.match_1 Float32.exactlyRepresentablePowersOfTen.eq_1 instOfNatFloat instOfNatFloat32 instOfScientificFloat instOfScientificFloat32)
end Omega
namespace Omega.Float
export _root_.Float (exactlyRepresentablePowersOfTen ofInt ofNat ofScientific)
end Omega.Float
namespace Omega.Float32
export _root_.Float32 (exactlyRepresentablePowersOfTen ofInt ofNat ofScientific)
end Omega.Float32
namespace Omega.Int
export _root_.Int (toFloat toFloat32)
end Omega.Int
namespace Omega.Nat
export _root_.Nat (toFloat toFloat32)
end Omega.Nat
