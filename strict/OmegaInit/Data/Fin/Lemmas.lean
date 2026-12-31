/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Robert Y. Lewis, Keeley Hoek, Mario Carneiro
-/
module
prelude
import OmegaInit.Grind.Util
public import OmegaInit.Data.Order.Classes
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Nat.PowMod
public import OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Grind.Util

port_proof Fin.ext
port_proof Fin.val_cast by_reflexivity
port_proof Fin.val_natAdd by_reflexivity
port_proof Fin.coe_natAdd by_reflexivity
port_proof Fin.natAdd_mk by_reflexivity
port_proof Fin.natAdd_cast by_reflexivity
private theorem castZero {n n' : Nat} (i : Omega.Fin n) (h : Omega.Eq (Nat.add 0 n) n') :
    Omega.Eq (Omega.Fin.cast h (Omega.Fin.natAdd 0 i))
      (Omega.Fin.cast ((Omega.Nat.zero_add n).symm.trans h) i) :=
  Omega.Fin.eq_of_val_eq (Omega.Nat.zero_add i.val)

port_proof Fin.cast_natAdd_zero using castZero

/- Fin.natAdd_zero compares two functions. Their value projections reduce to
`fun i : Fin n => 0 + i.val` and `fun i => i.val`. Zero addition proves agreement
at each input. The original function equality is equivalent to equality of these
two projections for every bound. See OmegaChecks.InitInventory.FinAddition.
Specializing the definition of natAdd at zero would change the public reduction
of val_natAdd at a variable offset. -/

port_proof Fin.natAdd_last by_reflexivity
port_proof Fin.castSucc_natAdd by_reflexivity

port_proof Fin.ext_iff by_constructive_rules
port_proof Fin.mk.inj_iff by_constructive_rules
port_proof Fin.mk_eq_zero by_constructive_rules
port_proof Fin.zero_eq_mk by_constructive_rules
port_definition Fin.NatCast.instNatCast with_native_code with_pinned_visibility
port_definition Fin.intCast with_native_code with_pinned_visibility
port_definition Fin.IntCast.instIntCast with_native_code with_pinned_visibility
port_proof Fin.npow._proof_1 by_constructive_rules
port_definition Fin.npow with_native_code with_pinned_visibility
port_definition Fin.instNatPow with_native_code with_pinned_visibility

port_proof Fin.val_pow by_constructive_rules
port_proof Fin.pow_zero by_constructive_rules
port_proof Fin.pow_succ by_constructive_rules
port_proof Fin.ofNat.congr_simp by_constructive_rules

namespace Omega.Fin.NatCast
attribute [scoped instance] instNatCast
end Omega.Fin.NatCast

namespace Omega.Fin.IntCast
attribute [scoped instance] instIntCast
end Omega.Fin.IntCast


namespace Omega.Fin

public theorem zero_le [NeZero n] (a : Fin n) : Nat.le Nat.zero a.val := Nat.zero_le _

attribute [local instance] Omega.instLEFin Omega.instLTFin

public instance instIsLinearOrder {n : Nat} : @Std.IsLinearOrder (Fin n) (@instLEFin n) where
  le_refl a := Nat.le_refl a.val
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h k := Fin.ext (Nat.le_antisymm h k)
  le_total a b := Nat.le_total a.val b.val

public instance instLawfulOrderLT {n : Nat} : @Std.LawfulOrderLT (Fin n) (@instLTFin n) (@instLEFin n) where
  lt_iff _ _ := Iff.intro (fun h => And.intro (Nat.le_of_lt h) (Nat.not_le_of_lt h))
    (fun h => Nat.lt_of_not_ge h.right)

end Omega.Fin

port_proof Fin.le_def by_constructive_rules
port_proof Fin.lt_def by_constructive_rules


port_proof Fin.is_lt by_constructive_casts

port_proof Fin.is_le' by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Fin.val_add by_reflexivity with_pinned_visibility
port_proof Fin.val_mul by_reflexivity with_pinned_visibility
port_proof Fin.val_sub by_reflexivity with_pinned_visibility
port_proof Fin.val_mod by_reflexivity with_pinned_visibility
port_proof Fin.val_succ by_reflexivity with_pinned_visibility
port_proof Fin.div_val by_reflexivity with_pinned_visibility

port_private_declaration Fin.mul_assoc._simp_1_1 by_constructive_rules keeping_private_names
port_proof Fin.mul_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_add by_constructive_rules keeping_private_names with_pinned_visibility


port_proof Fin.le_antisymm_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_antisymm by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Fin.ne_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_of_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Fin.cast_refl by_reflexivity with_pinned_visibility

port_proof Fin.val_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility

port_proof False.elim.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_castLT by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addCases._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.natAdd_subNat_cast from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.addCases._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.addCases with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.addCases.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addCases_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.subNat.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.le_coe_natAdd from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.le_coe_addNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.subNat_addNat by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.cast_natAdd from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.addCases_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addNat_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addNat_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addNat_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addNat_subNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.addNat_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.add_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.add_ofNat by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.add_one_lt_iff.match_1_5 by_constructive_rules keeping_private_names
port_private_declaration Fin.add_one_lt_iff.match_1_3 by_constructive_rules keeping_private_names
port_proof Fin.add_one_lt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.val_add_one_of_lt.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.val_add_one_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.add_one_pos from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.add_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.induction.go.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.mk_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.induction.go._f with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.succRec._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.induction.go keeping_private_names with_pinned_visibility
port_structural_code Fin.induction.go on_arg 5 keeping_private_names
port_definition Fin.induction.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Fin.induction with_native_code keeping_private_names with_pinned_visibility
port_definition Fin.cases with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.cases_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cases_succ' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cases_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_castAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_natAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castAdd_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE_castLE by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE_comp_castLE by_reflexivity with_pinned_visibility
port_proof Fin.castLE_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE_of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE_refl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLE_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLT.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLT_castAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLT_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castLT_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_castLT by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_eq_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_fin_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_lt_castSucc_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_lt_iff_succ_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_lt_last by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_lt_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_ne_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.castSucc_pos._simp_1_1 by_reflexivity keeping_private_names
port_proof Fin.castSucc_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.castSucc_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.cast_addNat from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.cast_addNat_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_addNat_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_addNat_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_castAdd_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_castAdd_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_castLE by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_castLT by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_last by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_last by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.cast_natAdd_left from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.cast_natAdd_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_succ_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.cast_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coeSucc_eq_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_addNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_castAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_castLE by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_castLT by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.coe_mul.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.coe_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_pred by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.coe_subNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.dite_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_last by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.eq_last_of_not_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.eq_mk_iff_val_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.eq_or_lt_of_le from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_private_declaration Fin.eq_zero_or_eq_succ.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.eq_zero_or_eq_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.eq_succ_of_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.eta by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.exists_fin_succ.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Fin.exists_fin_succ.match_1_3 by_constructive_rules keeping_private_names
port_proof Fin.exists_fin_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.forall_fin_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.forall_fin_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.exists_fin_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.forall_fin_succ.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.forall_fin_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.forall_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.forall_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ge_of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.inductionOn with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.induction_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.induction_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instAssociativeHMul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instCommutativeHMul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.intCast_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.is_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ite_val by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.last_add_one.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.val_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.last_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.last_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.zero_eq_last_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.last_eq_zero_iff from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.last_le_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.last_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.le_castSucc_iff._simp_1_1 by_reflexivity keeping_private_names
port_private_declaration Fin.le_castSucc_iff._simp_1_2 by_reflexivity keeping_private_names
port_proof Fin.le_castSucc_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_or_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_or_lt by_constructive_rules keeping_private_names with_pinned_visibility
private theorem finLeRefl {n : Nat} (a : Omega.Fin n) : Nat.le a.val a.val := Nat.le_refl _
port_proof Fin.le_refl using finLeRefl
port_proof Fin.le_rfl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_total by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_trans by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.le_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_asymm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_ne_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_iff_le_and_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_iff_val_lt_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.not_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_irrefl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_of_le_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_of_lt_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.lt_or_eq_of_le from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.val_castAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.lt_trans by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_le_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_le_of_le_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_lt_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_lt_of_lt_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_succ_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mk_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mod_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mod_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.modn_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_ofNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.natAdd_castAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.natAdd_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.natAdd_eq_addNat from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_alternative_proof Fin.natAdd_natAdd from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.ne_of_gt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.not_le by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.not_lt_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.not_lt_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_ofNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_val_eq_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.ofNat_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.one_lt_succ_succ from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.one_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.pos'.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.pos' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pos_iff_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.pos_iff_nonempty.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.pos_iff_nonempty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_pred by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_castLT by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_castSucc_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.succ_pred.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.succ_pred by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_eq_iff_eq_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.pred_inj.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.pred_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_le_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_le_pred_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_lt_succ_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_lt_pred_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_mk_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_mk_succ' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.zero_lt_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.pred_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_rev by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_rev by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_addNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_castAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_addNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_last by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.rev_le_rev from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_alternative_proof Fin.rev_lt_rev from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.rev_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.rev_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.reverseInduction.go.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.subNat_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.subNat_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.sub_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.sub_ofNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.sub_self by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.succRec.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Fin.succRec._f with_native_code keeping_private_names with_pinned_visibility
port_definition Fin.succRec keeping_private_names with_pinned_visibility
port_structural_code Fin.succRec on_arg 4 keeping_private_names
port_definition Fin.succRecOn with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.succRecOn_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succRecOn_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_cast_eq._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_cast_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_last by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.succ_eq_last_succ from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names
port_proof Fin.succ_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.succ_ne_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.succ_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_one_eq_two by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_succ_ne_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.succ_zero_eq_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.val_add_one.match_1_1 by_constructive_rules keeping_private_names
port_proof Fin.val_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_castLE by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_castSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_eq_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_ne_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_subNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_two by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Fin.add_one_le_iff from OmegaChecks.InitPort.Alternatives.Fin by_constructive_rules keeping_private_names

namespace Omega.Fin

private theorem finTwoCases {p : Fin 2 → Prop} (zero : p 0) (one : p 1) (i : Fin 2) : p i :=
  Fin.cases zero (fun j =>
    Eq.mpr (congrArg (fun k : Fin 1 => p k.succ)
      (Fin.ext (Nat.lt_one_iff.mp j.isLt) : Eq j 0)) one) i

private theorem forallTwo {p : Fin 2 → Prop} :
    Omega.Iff (∀ i, p i) (Omega.And (p 0) (p 1)) :=
  Omega.Iff.intro (fun h => ⟨h 0, h 1⟩) (fun h => finTwoCases h.left h.right)

private theorem existsTwo {p : Fin 2 → Prop} :
    Omega.Iff (Omega.Exists p) (Omega.Or (p 0) (p 1)) :=
  Omega.Iff.intro
    (fun h => h.elim (finTwoCases (p := fun i => p i → Omega.Or (p 0) (p 1)) Omega.Or.inl Omega.Or.inr))
    (fun h => h.elim (fun h₀ => ⟨0, h₀⟩) (fun h₁ => ⟨1, h₁⟩))

private theorem mulIdentity {n : Nat} [Omega.NeZero n] :
    Omega.Std.LawfulIdentity (α := Fin n) (fun a b => HMul.hMul a b) (1 : Fin n) := by
  have right (k : Fin n) : Eq (HMul.hMul k 1) k :=
    (Fin.mul_ofNat k 1).trans
      ((congrArg (Fin.ofNat n) (Nat.mul_one k.val)).trans (Fin.ofNat_val_eq_self k))
  exact { left_id := fun k => (Fin.mul_comm 1 k).trans (right k), right_id := right }

end Omega.Fin

port_proof Fin.forall_fin_two using Omega.Fin.forallTwo
port_proof Fin.exists_fin_two using Omega.Fin.existsTwo
port_proof Fin.instLawfulIdentityHMulOfNat using Omega.Fin.mulIdentity

port_proof Fin.zero_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.zero_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.zero_ne_one by_constructive_rules keeping_private_names with_pinned_visibility

private theorem finSubsingletonIff {n : Nat} :
    Omega.Iff (Omega.Subsingleton (Omega.Fin n)) (Nat.le n 1) :=
  Omega.Iff.intro
    (fun h => Omega.Nat.le_of_not_gt fun lt =>
      Omega.Nat.zero_ne_one
        (congrArg (fun i : Omega.Fin n => i.val)
          (@Omega.Subsingleton.elim (Omega.Fin n) h
            ⟨0, Omega.Nat.lt_trans Omega.Nat.zero_lt_one lt⟩ ⟨1, lt⟩)))
    (fun h => Omega.Subsingleton.intro fun a b =>
      Omega.Fin.ext ((Omega.Nat.lt_one_iff.mp (Omega.Nat.lt_of_lt_of_le a.isLt h)).trans
        (Omega.Nat.lt_one_iff.mp (Omega.Nat.lt_of_lt_of_le b.isLt h)).symm))

port_proof Fin.subsingleton_iff_le_one using finSubsingletonIff
port_proof Fin.subsingleton_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.subsingleton_one by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Fin.subsingleton_zero Omega.Fin.subsingleton_one

attribute [instance] Omega.Fin.instCommutativeHMul
attribute [instance] Omega.Fin.instAssociativeHMul
attribute [instance] Omega.Fin.instLawfulIdentityHMulOfNat
attribute [instance] Omega.Fin.instNatPow




port_proof Fin.lt_or_lt_of_ne by_constructive_rules keeping_private_names with_pinned_visibility

port_proof cast.congr_simp by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility

private theorem finNegVal {n : Nat} [Omega.NeZero n] (x : Omega.Fin n) :
    Eq (Omega.Neg.neg x).val (Omega.ite (Eq x 0) 0 (Nat.sub n x.val)) :=
  (Omega.Fin.val_neg' x).trans (Omega.Decidable.byCases (p := Eq x 0)
    (fun h =>
      (congrArg (fun v => Nat.mod (Nat.sub n v) n) (Omega.Fin.val_eq_zero_iff.mpr h)).trans
        ((congrArg (fun v => Nat.mod v n) (Omega.Nat.sub_zero n)).trans
          ((Omega.Nat.mod_self n).trans (Omega.ite_eq_left h).symm)))
    (fun h =>
      (Omega.Nat.mod_eq_of_lt (Omega.Nat.sub_lt (Omega.Nat.pos_of_ne_zero (Omega.NeZero.ne n))
        (Omega.Nat.pos_of_ne_zero (Omega.Fin.val_ne_zero_iff.mpr h)))).trans
          (Omega.ite_eq_right h).symm))

port_proof Fin.val_neg using finNegVal
port_proof Fin.sub_eq_add_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.val_lt_last by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.mul_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.one_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.fin_one_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.forall_fin_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.exists_fin_one by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_defeq_tags

port_grind_pattern Fin.ofNat_zero
port_grind_pattern Fin.val_sub
port_grind_pattern Fin.pos'
port_grind_pattern Fin.val_ofNat
port_grind_pattern Fin.ofNat_self
port_grind_pattern Fin.modn_val
port_grind_pattern Fin.val_rev
port_grind_pattern Fin.val_last
port_grind_pattern Fin.val_succ
port_grind_pattern Fin.val_castLT
port_grind_pattern Fin.val_castLE
port_grind_pattern Fin.val_cast
port_grind_pattern Fin.cast_cast
port_grind_pattern Fin.val_castAdd
port_grind_pattern Fin.val_castSucc
port_grind_pattern Fin.castSucc_succ
port_grind_pattern Fin.val_addNat
port_grind_pattern Fin.val_natAdd
port_grind_pattern Fin.castLE_refl
port_grind_pattern Fin.castSucc_natAdd
port_grind_pattern Fin.val_pred
port_grind_pattern Fin.val_subNat
port_grind_pattern Fin.succRecOn_zero
port_grind_pattern Fin.succRecOn_succ
port_grind_pattern Fin.induction_zero
port_grind_pattern Fin.induction_succ
port_grind_pattern Fin.cases_zero
port_grind_pattern Fin.cases_succ
port_grind_pattern Fin.cases_succ'
port_grind_pattern Fin.addCases_left
port_grind_pattern Fin.addCases_right
port_grind_pattern Fin.val_neg

port_ext Omega.Fin.ext

public section
namespace Omega.cast
export _root_.cast (congr_simp)
end Omega.cast
