module
public import Init.Data.Dyadic.Basic
public import OmegaInit.Data.Int.Bitwise.Basic
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Rat.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Dyadic Dyadic.add.eq_1 Dyadic.add.eq_2 Dyadic.add.eq_3 Dyadic.add.match_1 Dyadic.add.match_3 Dyadic.ble.eq_1 Dyadic.ble.eq_2 Dyadic.ble.eq_3 Dyadic.ble.eq_4 Dyadic.blt.eq_1 Dyadic.blt.eq_2 Dyadic.blt.eq_3 Dyadic.blt.eq_4 Dyadic.mul.eq_1 Dyadic.mul.eq_2 Dyadic.mul.eq_3 Dyadic.neg.eq_1 Dyadic.neg.eq_2 Dyadic.ofInt.eq_1 Dyadic.ofIntWithPrec.eq_1 Dyadic.ofOdd.congr_simp Dyadic.ofOdd.elim Dyadic.ofOdd.inj Dyadic.ofOdd.noConfusion Dyadic.ofOdd.sizeOf_spec Dyadic.pow.eq_1 Dyadic.pow.eq_2 Dyadic.pow.match_1 Dyadic.precision.eq_1 Dyadic.precision.eq_2 Dyadic.roundDown.eq_1 Dyadic.roundDown.eq_2 Dyadic.roundUp.eq_1 Dyadic.roundUp.eq_2 Dyadic.toRat.eq_1 Dyadic.toRat.eq_2 Dyadic.toRat.eq_3 Dyadic.toRat.match_1 Dyadic.zero.elim Dyadic.zero.sizeOf_spec Int.trailingZeros.aux Int.trailingZeros.aux.congr_simp Int.trailingZeros.aux.eq_1 Int.trailingZeros.aux.eq_def Int.trailingZeros.aux.fun_cases_unfolding Int.trailingZeros.aux.induct_unfolding Int.trailingZeros.aux.match_1 Int.trailingZeros.aux.match_1.congr_eq_1 Int.trailingZeros.eq_1 Rat.toDyadic.eq_1 Rat.toDyadic.eq_2 Rat.toDyadic.match_1 instDecidableEqDyadic instDecidableEqDyadic.decEq instDecidableEqDyadic.decEq.match_1)
end Omega
namespace Omega.Dyadic
export _root_.Dyadic (add add_assoc add_comm add_mul add_zero ble ble_iff_toRat blt blt_eq_false_iff blt_iff_toRat casesOn ctorElim ctorElimType ctorIdx instAdd instDecidableLE instDecidableLT instHShiftLeftInt instHShiftLeftNat instHShiftRightInt instHShiftRightNat instIntCast instIsLinearOrder instIsLinearPreorder instIsPartialOrder instIsPreorder instLE instLT instLawfulOrderLT instMul instNatCast instNeg instOfNat instPowNat instSub le_antisymm le_refl le_total le_trans mul mul_add mul_assoc mul_comm mul_one mul_zero neg neg_add_cancel neg_mul neg_ofIntWithPrec neg_ofOdd neg_zero noConfusion noConfusionType not_le not_lt ofInt ofIntWithPrec ofIntWithPrec_shiftLeft_add ofIntWithPrec_zero ofOdd ofOdd_eq_ofIntWithPrec of_ne_zero one_mul pow pow_succ pow_zero precision precision_neg precision_ofIntWithPrec_le precision_zero rec recOn roundDown roundDown_eq_self_of_le roundUp roundUp_eq_neg_roundDown_neg shiftLeft shiftRight sub toDyadic_toRat toRat toRat_add toRat_eq_zero_iff toRat_inj toRat_intCast toRat_le_toRat_iff toRat_lt_toRat_iff toRat_mul toRat_natCast toRat_neg toRat_ofIntWithPrec_eq_mkRat toRat_ofIntWithPrec_eq_mul_two_pow toRat_ofOdd_eq_mkRat toRat_ofOdd_eq_mul_two_pow toRat_pow toRat_sub toRat_zero zero zero_add zero_eq zero_mul zero_ne_of)
end Omega.Dyadic
namespace Omega.Eq
export _root_.Eq (congr_simp)
end Omega.Eq
namespace Omega.HEq
export _root_.HEq (congr_simp)
end Omega.HEq
namespace Omega.Int
export _root_.Int (natAbs_emod_two shiftRight_trailingZeros_mod_two trailingZeros trailingZeros_eq_zero_of_mod_eq trailingZeros_neg trailingZeros_shiftLeft trailingZeros_two_mul trailingZeros_two_mul_add_one trailingZeros_zero two_pow_trailingZeros_dvd)
end Omega.Int
namespace Omega.Rat
export _root_.Rat (lt_toRat_toDyadic_add mkRat_one toDyadic toDyadic_eq_ofIntWithPrec toDyadic_mkRat toRat_toDyadic toRat_toDyadic_le)
end Omega.Rat
