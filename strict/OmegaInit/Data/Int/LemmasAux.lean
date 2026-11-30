/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.ByCases
import OmegaInit.Data.Int.Pow
import OmegaInit.Omega

port_proof Int.zero_le_ofNat
namespace Omega.Int

private theorem negativeBelow (n m : Nat) : (ofNat n).neg.le (ofNat m) :=
  Int.le_trans (le.intro n (Int.add_left_neg (ofNat n))) (natCast_nonneg m)

private theorem castNonpos {n : Nat} : Iff ((ofNat n).le (ofNat Nat.zero)) (Eq n Nat.zero) :=
  Iff.intro (fun h => Nat.eq_zero_of_le_zero (ofNat_le.mp h))
    (fun h => ofNat_le.mpr (Nat.le_of_eq h))

private theorem castNonzero {n : Nat} : Iff (Ne (ofNat n) (ofNat Nat.zero)) (Ne n Nat.zero) :=
  Iff.intro (fun h same => h (congrArg ofNat same)) (fun h same => h (ofNat_inj.mp same))

private theorem castNonzeroIffPos {n : Nat} : Iff (Ne (ofNat n) (ofNat Nat.zero)) (Nat.lt Nat.zero n) :=
  castNonzero.trans Nat.pos_iff_ne_zero.symm

end Omega.Int

port_proof Int.neg_natCast_le_natCast using Omega.Int.negativeBelow
port_proof Int.neg_natCast_le_ofNat using Omega.Int.negativeBelow
port_proof Int.neg_ofNat_le_ofNat using Omega.Int.negativeBelow
port_proof Int.neg_ofNat_le_natCast using Omega.Int.negativeBelow
port_proof Int.ofNat_add_out by_reflexivity
port_proof Int.ofNat_mul_out by_reflexivity
port_proof Int.ofNat_add_one_out by_reflexivity
port_proof Int.natCast_inj
port_proof Int.natCast_sub
port_proof Int.natCast_le_zero using Omega.Int.castNonpos
port_proof Int.natCast_nonpos_iff using Omega.Int.castNonpos
port_proof Int.natCast_ne_zero using Omega.Int.castNonzero
port_proof Int.natCast_ne_zero_iff_pos using Omega.Int.castNonzeroIffPos
port_proof Int.natCast_succ_pos using Omega.Int.ofNat_succ_pos

/- Open comparison interfaces. Int.ble'_eq_true, Int.ble'_eq_false, Int.blt'_eq_true
and Int.blt'_eq_false each imply that logically equivalent instances of the corresponding
integer relation have equal proposition types (IntegerComparison in EqualityNormalization). -/

private theorem integerNaturalSub (a : Omega.Int) (b : Nat) :
    Omega.Eq ((a.sub (Omega.Int.ofNat b)).toNat) (Nat.sub a.toNat b) :=
  Omega.Int.casesOn (motive := fun x => Omega.Eq ((x.sub (Omega.Int.ofNat b)).toNat) (Nat.sub x.toNat b)) a
    (fun n => Omega.Int.toNat_sub n b)
    (fun n => (Nat.casesOn (motive := fun k => Omega.Eq (((Omega.Int.negSucc n).sub (Omega.Int.ofNat k)).toNat) 0)
      b Omega.rfl (fun _ => Omega.rfl)).trans (Omega.Nat.zero_sub b).symm)

port_proof Int.toNat_sub' using integerNaturalSub

port_alternative_proof Int.toNat_eq_zero from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules

port_private_declaration Int.toNat.match_1.splitter by_constructive_rules keeping_private_names
port_proof Int.mul_le_mul_of_le_of_le_of_nonneg_of_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_le_mul_of_le_of_le_of_nonpos_of_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.cast_id by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.blt'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_le_mul_of_le_of_le_of_nonneg_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_le_mul_of_le_of_le_of_nonpos_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ble'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.natAbs_pow_two by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Int.neg_nonpos_iff from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_le from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_lt' from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.lt_toNat from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.pos_iff_toNat_pos from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_le_toNat from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.lt_of_toNat_lt from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_lt_toNat from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_sub_of_le from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.natCast_toNat_eq_self from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.eq_natCast_toNat from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_sub_max_self from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.toNat_sub_self_max from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.min_assoc from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.max_assoc from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_proof Int.min_self_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.min_self_assoc' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_self_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_self_assoc' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.instAssociativeMin by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.instAssociativeMax by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Int.neg_lt_self_iff from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.mul_le_mul_of_natAbs_le from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.neg_mul_le_mul from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.max_min_distrib_left from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.min_max_distrib_left from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.max_min_distrib_right from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.min_max_distrib_right from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.sub_min_sub_right from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.sub_max_sub_right from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.sub_min_sub_left from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules
port_alternative_proof Int.sub_max_sub_left from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules

port_direct_simp_rules
port_defeq_tags

attribute [instance] Omega.Int.instAssociativeMin
attribute [instance] Omega.Int.instAssociativeMax
