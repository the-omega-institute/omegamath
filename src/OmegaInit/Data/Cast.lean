module
public import Init.Data.Cast
public import OmegaInit.Coe

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (NatCast NatCast.mk.noConfusion instCoeHTCTNatOfNatCast instCoeTailNatOfNatCast instNatCastNat)
end Omega
namespace Omega.Nat
export _root_.Nat (cast)
end Omega.Nat
namespace Omega.NatCast
export _root_.NatCast (casesOn ctorIdx mk natCast noConfusion noConfusionType rec recOn)
end Omega.NatCast
