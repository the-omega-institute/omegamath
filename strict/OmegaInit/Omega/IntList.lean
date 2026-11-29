/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Int.DivMod.Bootstrap
public import OmegaInit.Data.Nat.Gcd
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Dvd
import OmegaInit.PropLemmas
import all OmegaInit.Data.List.Basic
import all OmegaInit.GetElem
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.SimpLemmas

port_private_declaration List.mem_cons_of_mem keeping_private_names
port_private_declaration List.mem_cons_self keeping_private_names

port_definition Lean.Omega.IntList with_pinned_visibility

port_definition Lean.Omega.IntList.get with_native_code with_pinned_visibility
port_proof Lean.Omega.IntList.get.eq_1 by_constructive_casts
port_proof Lean.Omega.IntList.get_nil by_constructive_casts
port_proof Lean.Omega.IntList.get_cons_zero by_reflexivity
port_proof Lean.Omega.IntList.get_cons_succ by_constructive_casts
port_alternative_proof Lean.Omega.IntList.get_map from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_alternative_proof Lean.Omega.IntList.get_of_length_le from OmegaChecks.InitPort.Alternatives.OmegaIntList

port_definition Lean.Omega.IntList.set.match_1 with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.set._f with_pinned_visibility

port_definition Lean.Omega.IntList.set with_pinned_visibility
port_proof Lean.Omega.IntList.set_nil_zero by_constructive_casts
port_proof Lean.Omega.IntList.set_nil_succ by_constructive_casts
port_proof Lean.Omega.IntList.set_cons_zero by_constructive_casts
port_proof Lean.Omega.IntList.set_cons_succ by_constructive_casts

namespace Omega.Lean.Omega.IntList

private def setAt (xs : IntList) (i : Nat) (y : Int) : IntList :=
  let start := fun zs : IntList => List.casesOn zs (List.cons y List.nil) (fun _ rest => List.cons y rest)
  let step := fun (recur : IntList → IntList) (zs : IntList) =>
    List.casesOn zs (List.cons (Int.ofNat 0) (recur List.nil)) (fun z rest => List.cons z (recur rest))
  Nat.repeat step i start xs

private theorem setAt_eq (xs : IntList) (i : Nat) (y : Int) : Eq (set xs i y) (setAt xs i y) :=
  Nat.rec (motive := fun n => ∀ zs, Eq (set zs n y) (setAt zs n y))
    (fun zs => List.casesOn (motive := fun ws => Eq (set ws 0 y) (setAt ws 0 y))
      zs Omega.rfl (fun _ _ => Omega.rfl))
    (fun n ih zs => List.casesOn
      (motive := fun ws => Eq (set ws (Nat.succ n) y) (setAt ws (Nat.succ n) y)) zs
      (congrArg (List.cons (Int.ofNat 0)) (ih List.nil))
      (fun z rest => congrArg (List.cons z) (ih rest))) i xs

end Omega.Lean.Omega.IntList

port_pointwise_code Lean.Omega.IntList.set using Omega.Lean.Omega.IntList.setAt_eq

port_definition Lean.Omega.IntList.leading with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.add with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.instAdd with_native_code with_pinned_visibility
attribute [instance] Omega.Lean.Omega.IntList.instAdd
port_proof Lean.Omega.IntList.add_def by_constructive_casts
port_alternative_proof Lean.Omega.IntList.add_nil from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_alternative_proof Lean.Omega.IntList.nil_add from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_alternative_proof Lean.Omega.IntList.add_get from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_proof Lean.Omega.IntList.cons_add_cons by_constructive_casts

port_definition Lean.Omega.IntList.mul with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.instMul with_native_code with_pinned_visibility
attribute [instance] Omega.Lean.Omega.IntList.instMul
port_proof Lean.Omega.IntList.mul_def by_constructive_casts
port_proof Lean.Omega.IntList.mul_nil_left by_constructive_casts
port_proof Lean.Omega.IntList.mul_nil_right by_constructive_casts
port_alternative_proof Lean.Omega.IntList.mul_get from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_proof Lean.Omega.IntList.mul_cons_cons by_constructive_casts
port_proof Lean.Omega.IntList.mul_cons₂ by_constructive_casts
port_deprecation Lean.Omega.IntList.mul_cons₂

port_definition Lean.Omega.IntList.neg with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.instNeg with_native_code with_pinned_visibility
attribute [instance] Omega.Lean.Omega.IntList.instNeg
port_proof Lean.Omega.IntList.neg_def by_constructive_casts
port_alternative_proof Lean.Omega.IntList.neg_get from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_proof Lean.Omega.IntList.neg_nil by_constructive_casts
port_proof Lean.Omega.IntList.neg_cons by_constructive_casts

port_definition Lean.Omega.IntList.sub with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.instSub with_native_code with_pinned_visibility
attribute [instance] Omega.Lean.Omega.IntList.instSub
port_proof Lean.Omega.IntList.sub_def by_constructive_casts

port_definition Lean.Omega.IntList.smul with_native_code with_pinned_visibility

port_definition Lean.Omega.IntList.instHMulInt with_native_code with_pinned_visibility
attribute [instance] Omega.Lean.Omega.IntList.instHMulInt
port_proof Lean.Omega.IntList.smul_def by_constructive_casts
port_alternative_proof Lean.Omega.IntList.smul_get from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_proof Lean.Omega.IntList.smul_nil by_constructive_casts
port_proof Lean.Omega.IntList.smul_cons by_constructive_casts

port_definition Lean.Omega.IntList.combo with_native_code with_pinned_visibility
port_alternative_proof Lean.Omega.IntList.combo_eq_smul_add_smul from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_alternative_proof Lean.Omega.IntList.mul_distrib_left from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_proof Lean.Omega.IntList.mul_neg_left by_constructive_casts
port_alternative_proof Lean.Omega.IntList.sub_eq_add_neg from OmegaChecks.InitPort.Alternatives.Constraint
port_proof Lean.Omega.IntList.mul_smul_left by_constructive_casts

port_definition Lean.Omega.IntList.sum with_native_code with_pinned_visibility
port_proof Lean.Omega.IntList.sum.eq_1 by_constructive_casts
port_proof Lean.Omega.IntList.sum_nil by_constructive_casts
port_proof Lean.Omega.IntList.sum_cons by_constructive_casts
port_alternative_proof Lean.Omega.IntList.sum_add from OmegaChecks.InitPort.Alternatives.OmegaIntList
port_proof Lean.Omega.IntList.sum_neg by_constructive_casts
port_proof Lean.Omega.IntList.sum_smul by_constructive_casts

port_definition Lean.Omega.IntList.dot with_native_code with_pinned_visibility
port_proof Lean.Omega.IntList.dot.eq_1 by_constructive_casts
port_proof Lean.Omega.IntList.dot_nil_left by_constructive_casts
port_proof Lean.Omega.IntList.dot_nil_right by_constructive_casts
port_proof Lean.Omega.IntList.dot_cons_cons by_constructive_casts
port_proof Lean.Omega.IntList.dot_cons₂ by_constructive_casts
port_deprecation Lean.Omega.IntList.dot_cons₂
port_proof Lean.Omega.IntList.dot_set_left by_constructive_casts
port_proof Lean.Omega.IntList.dot_distrib_left by_constructive_casts
port_proof Lean.Omega.IntList.dot_neg_left by_constructive_casts
port_proof Lean.Omega.IntList.dot_smul_left by_constructive_casts
port_proof Lean.Omega.IntList.dot_of_left_zero by_constructive_casts

port_definition Lean.Omega.IntList.sdiv with_native_code with_pinned_visibility
port_proof Lean.Omega.IntList.sdiv_nil by_constructive_casts
port_proof Lean.Omega.IntList.sdiv_cons by_constructive_casts

port_definition Lean.Omega.IntList.gcd with_native_code with_pinned_visibility
port_proof Lean.Omega.IntList.gcd.eq_1 by_constructive_casts
port_proof Lean.Omega.IntList.gcd_nil by_constructive_casts
port_proof Lean.Omega.IntList.gcd_cons by_constructive_casts
port_proof Lean.Omega.IntList.gcd_cons_div_left by_constructive_casts
port_proof Lean.Omega.IntList.gcd_cons_div_right by_constructive_casts
port_proof Lean.Omega.IntList.gcd_cons_div_right' by_constructive_casts
port_proof Lean.Omega.IntList.gcd_dvd by_constructive_casts
port_proof Lean.Omega.IntList.dvd_gcd by_constructive_casts
port_proof Lean.Omega.IntList.gcd_eq_iff by_constructive_casts
port_proof Lean.Omega.IntList.gcd_eq_zero by_constructive_casts
port_proof Lean.Omega.IntList.dot_mod_gcd_left by_constructive_casts
port_proof Lean.Omega.IntList.gcd_dvd_dot_left by_constructive_casts
port_proof Lean.Omega.IntList.dot_eq_zero_of_left_eq_zero by_constructive_casts
port_proof Lean.Omega.IntList.nil_dot by_constructive_casts
port_proof Lean.Omega.IntList.dot_sdiv_left by_constructive_casts

port_definition Lean.Omega.IntList.bmod with_native_code with_pinned_visibility
port_alternative_proof Lean.Omega.IntList.bmod_length from OmegaChecks.InitPort.Alternatives.OmegaIntList

port_definition Lean.Omega.IntList.bmod_dot_sub_dot_bmod with_native_code with_pinned_visibility
port_proof Lean.Omega.IntList.dvd_bmod_dot_sub_dot_bmod by_constructive_casts
