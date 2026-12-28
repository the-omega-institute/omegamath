module
public import Init.Data.Int.Basic
public import OmegaInit.Data.Cast
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int Int.add.match_1 Int.decEq.match_1 Int.neg.match_1 Int.negOfNat.match_1 Int.negSucc.elim Int.negSucc.inj Int.negSucc.noConfusion Int.negSucc.sizeOf_spec Int.ofNat.elim Int.ofNat.inj Int.ofNat.noConfusion Int.ofNat.sizeOf_spec Int.pow.match_1 Int.sign.match_1 Int.toNat.match_1 IntCast IntCast.mk.noConfusion instCoeHTCTIntOfIntCast instCoeTailIntOfIntCast instIntCastInt instNatCastInt instOfNat)
end Omega
namespace Omega.Int
export _root_.Int (NonNeg add beq' ble' blt' casesOn cast cast_eq ctorElim ctorElimType ctorIdx decEq decLe decLt decNonneg default_eq_zero instAdd instDecidableEq instDvd instInhabited instLEInt instLTInt instLawfulBEq instMax instMin instMul instNatPow instNegInt instSub le lt mul natAbs neg negOfNat negSucc noConfusion noConfusionType ofNat ofNat_eq_coe ofNat_eq_natCast ofNat_one ofNat_two ofNat_zero pow rec recOn sign sub subNatNat toNat toNat? zero_ne_one «term-[_+1]»)
end Omega.Int
namespace Omega.Int.NonNeg
export _root_.Int.NonNeg (casesOn mk rec recOn)
end Omega.Int.NonNeg
namespace Omega.IntCast
export _root_.IntCast (casesOn ctorIdx intCast mk noConfusion noConfusionType rec recOn)
end Omega.IntCast
