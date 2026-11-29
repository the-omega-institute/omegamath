/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Mario Carneiro, Kim Morrison, Markus Himmel
-/
module
prelude
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.Nat.Div.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.DivMod.Bootstrap
import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.Data.Nat.Dvd

public section
namespace Omega.Int

theorem natAbs_tdiv (a b : Int) : Eq (a.tdiv b).natAbs (Nat.div a.natAbs b.natAbs) :=
  Int.rec (motive := fun a => Eq (a.tdiv b).natAbs (Nat.div a.natAbs b.natAbs))
    (fun m => Int.rec (motive := fun b => Eq ((ofNat m).tdiv b).natAbs (Nat.div m b.natAbs))
      (fun _ => rfl) (fun n => natAbs_negOfNat (Nat.div m n.succ)) b)
    (fun m => Int.rec (motive := fun b => Eq ((negSucc m).tdiv b).natAbs (Nat.div m.succ b.natAbs))
      (fun n => natAbs_negOfNat (Nat.div m.succ n)) (fun _ => rfl) b) a

theorem tdiv_eq_zero_iff_natAbs_lt_or_eq_zero {a b : Int} :
    Iff (Eq (a.tdiv b) (ofNat Nat.zero)) (Or (Nat.lt a.natAbs b.natAbs) (Eq b (ofNat Nat.zero))) :=
  let absolute := natAbs_tdiv a b
  Iff.intro
    (fun zero => (Nat.eq_zero_or_pos b.natAbs).elim
      (fun h => Or.inr (natAbs_eq_zero.mp h))
      (fun pos =>
        let divZero := absolute.symm.trans (natAbs_eq_zero.mpr zero)
        let small := Eq.subst (motive := fun n => Nat.lt n Nat.zero.succ) divZero.symm Nat.zero_lt_one
        Or.inl (Eq.subst (motive := Nat.lt a.natAbs) (Nat.one_mul b.natAbs)
          ((Nat.div_lt_iff_lt_mul pos).mp small))))
    (fun cases => natAbs_eq_zero.mp (absolute.trans (cases.elim Nat.div_eq_of_lt
      (fun zero => (congrArg (Nat.div a.natAbs) (natAbs_eq_zero.mpr zero)).trans (Nat.div_zero a.natAbs)))))

end Omega.Int

port_proof Int.decidableDvd._proof_1
port_definition Int.decidableDvd with_native_code
attribute [instance] Omega.Int.decidableDvd
namespace Omega.Int
private theorem nonnegativeQuotient {a b : Int} :
    (ofNat 0).le a → Eq (a.tdiv b) (a.ediv b) :=
  Int.rec (motive := fun a => (ofNat 0).le a → Eq (a.tdiv b) (a.ediv b))
    (fun n _ => Int.rec (motive := fun b => Eq ((ofNat n).tdiv b) ((ofNat n).ediv b))
      (fun _ => rfl) (fun _ => rfl) b)
    (fun n h => False.elim ((negSucc_not_nonneg n).mp h)) a
end Omega.Int
port_proof Int.tdiv_eq_ediv_of_nonneg using Omega.Int.nonnegativeQuotient
port_proof Int.tdiv_zero by_constructive_casts
port_alternative_proof Int.tdiv_eq_ediv from OmegaChecks.InitPort.Alternatives.Integer
port_proof Int.tmod_add_mul_tdiv by_constructive_casts
port_proof Int.tmod_add_tdiv_mul

port_alternative_proof Int.emod_eq_emod_iff_emod_sub_eq_zero from OmegaChecks.InitPort.Alternatives.Integer

port_proof Int.eq_zero_of_ediv_eq_zero by_constructive_casts
port_alternative_proof Int.natAbs_ediv_of_dvd from OmegaChecks.InitPort.Alternatives.Integer
port_proof Int.ofNat_dvd_right by_constructive_casts

port_proof Int.dvd_add by_constructive_casts
port_proof Int.dvd_sub by_constructive_casts
port_proof Int.dvd_add_left by_constructive_casts
port_proof Int.dvd_add_mul_self by_constructive_casts
port_proof Int.dvd_add_self_mul by_constructive_casts
port_proof Int.mul_dvd_mul by_constructive_casts

port_proof Int.dvd_add_right by_constructive_casts
port_alternative_proof Int.le_of_mul_le_mul_left from OmegaChecks.InitPort.Alternatives.Integer
port_proof Int.ediv_one by_constructive_casts
port_alternative_proof Int.ediv_pos_of_pos_of_dvd from OmegaChecks.InitPort.Alternatives.Integer


/- The pinned simp entries for Int.dvd_add_mul_self, Int.dvd_add_self_mul and
Int.tdiv_eq_zero_iff_natAbs_lt_or_eq_zero use generated proposition equalities.
The corresponding implications and equivalences are available directly. -/

port_proof Int.le_of_mul_le_mul_right by_constructive_rules
port_proof Int.lt_of_mul_lt_mul_left by_constructive_rules
port_proof Int.lt_of_mul_lt_mul_right by_constructive_rules
port_proof Int.ediv_mul_le by_constructive_rules
port_proof Int.lt_ediv_add_one_mul_self by_constructive_rules

port_proof Int.le_ediv_of_mul_le by_constructive_rules
port_proof Int.ediv_le_of_le_mul by_constructive_rules

port_proof Int.emod_sub_emod by_constructive_rules with_pinned_visibility
port_proof Int.sub_emod_emod by_constructive_rules with_pinned_visibility


port_proof Int.bmod_eq_emod_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.emod_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_mul_bmod_self_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.bdiv_add_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.bmod_add_bdiv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.bmod_add_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_bmod_eq_add_bmod_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.bmod_add_cancel_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_bmod_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_bmod_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.emod_mul_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.bmod_mul_bmod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_bmod_bmod by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.add_emod_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_bmod_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.bmod_sub_bmod by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.bmod_neg by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.emod_eq_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_le_of_le_ediv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ediv_lt_of_lt_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Int.bmod_eq_of_le_mul_two from OmegaChecks.InitPort.Alternatives.Word.BitVec by_constructive_rules

attribute [simp] Omega.Int.tdiv_zero
attribute [simp] Omega.Int.add_emod_right
attribute [simp] Omega.Int.emod_sub_emod
attribute [simp] Omega.Int.sub_emod_emod
attribute [simp] Omega.Int.ediv_one
attribute [simp] Omega.Int.natAbs_tdiv
attribute [simp] Omega.Int.emod_bmod
attribute [simp] Omega.Int.add_bmod_right
attribute [simp] Omega.Int.add_mul_bmod_self_left
attribute [simp] Omega.Int.emod_mul_bmod
attribute [simp] Omega.Int.bmod_add_bmod
attribute [simp] Omega.Int.bmod_sub_bmod
attribute [simp] Omega.Int.add_bmod_bmod
attribute [simp] Omega.Int.sub_bmod_bmod
attribute [simp] Omega.Int.bmod_mul_bmod
attribute [simp] Omega.Int.mul_bmod_bmod
