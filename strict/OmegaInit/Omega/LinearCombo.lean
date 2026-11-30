/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Omega.Coeffs
import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.ToString.Basic
import all OmegaInit.Data.ToString.Basic
import all OmegaInit.Data.List.Basic
import all OmegaInit.GetElem
import all OmegaInit.Omega.Coeffs

port_native_records Lean.Omega.LinearCombo
port_definition Lean.Omega.LinearCombo._sizeOf_1 with_pinned_visibility
port_definition Lean.Omega.LinearCombo._sizeOf_inst with_pinned_visibility
port_definition Lean.Omega.LinearCombo.ctorIdx with_native_code with_pinned_visibility
port_definition Lean.Omega.LinearCombo.instInhabited with_native_code with_pinned_visibility
port_private_declaration Lean.Omega.LinearCombo.instToString.match_1 keeping_private_names
port_proof Lean.Omega.LinearCombo.mk.sizeOf_spec by_constructive_casts
port_definition Lean.Omega.LinearCombo.noConfusionType with_pinned_visibility
port_definition Lean.Omega.LinearCombo.noConfusion with_pinned_visibility
port_definition Lean.Omega.LinearCombo.mk.noConfusion with_pinned_visibility
port_proof Lean.Omega.LinearCombo.mk.inj by_constructive_casts
port_private_declaration Lean.Omega.instAppendString keeping_private_names
port_proof Lean.Omega.instDecidableEqLinearCombo.decEq._proof_1 by_constructive_casts
port_proof Lean.Omega.instDecidableEqLinearCombo.decEq._proof_3 by_constructive_casts
port_proof Lean.Omega.instDecidableEqLinearCombo.decEq._proof_4 by_constructive_casts
port_definition Lean.Omega.instDecidableEqLinearCombo.decEq.match_1 with_native_code with_pinned_visibility
port_definition Lean.Omega.instDecidableEqLinearCombo.decEq with_native_code with_pinned_visibility
port_definition Lean.Omega.instDecidableEqLinearCombo with_native_code with_pinned_visibility
port_private_declaration Lean.Omega.instToStringInt.match_1 keeping_private_names
port_private_declaration Lean.Omega.instToStringInt keeping_private_names
port_private_declaration Lean.Omega.instReprInt keeping_private_names
port_definition Lean.Omega.instReprLinearCombo.repr with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Omega.instReprLinearCombo with_native_code with_pinned_visibility
port_private_declaration Lean.Omega.LinearCombo.join keeping_private_names
port_definition Lean.Omega.LinearCombo.instToString._private_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Omega.LinearCombo.instToString with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Omega.LinearCombo.ext by_constructive_casts
port_definition Lean.Omega.LinearCombo.isAtom with_native_code with_pinned_visibility
port_definition Lean.Omega.LinearCombo.eval with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.eval.eq_1 by_constructive_casts
port_proof Lean.Omega.LinearCombo.eval_nil by_constructive_casts
port_definition Lean.Omega.LinearCombo.coordinate with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.coordinate.eq_1 by_constructive_casts

open Omega Omega.Lean.Omega in
private theorem coordinateEval (i : Nat) (v : Coeffs) :
    Eq (LinearCombo.eval (LinearCombo.coordinate i) v) (Coeffs.get v i) :=
  let one : Int := Int.ofNat 1
  let x := Coeffs.get v i
  let factor : Eq (Int.sub one (Coeffs.get .nil i)) one :=
    (congrArg (Int.sub one) (Coeffs.get_nil (i := i))).trans (Int.sub_zero one)
  let scalar := (congrArg (fun y => Int.mul y x) factor).trans (Int.one_mul x)
  (Int.zero_add _).trans ((Coeffs.dot_set_left .nil v i one).trans
    ((congrArg (fun y => Int.add y _) IntList.dot_nil_left).trans ((Int.zero_add _).trans scalar)))

port_proof Lean.Omega.LinearCombo.coordinate_eval using coordinateEval
port_proof Lean.Omega.LinearCombo.coordinate_eval_0 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_1 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_2 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_3 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_4 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_5 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_6 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_7 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_8 by_constructive_casts
port_proof Lean.Omega.LinearCombo.coordinate_eval_9 by_constructive_casts
port_definition Lean.Omega.LinearCombo.add with_native_code with_pinned_visibility
port_definition Lean.Omega.LinearCombo.instAdd with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.add_const by_constructive_casts
port_proof Lean.Omega.LinearCombo.add_coeffs by_constructive_casts
port_definition Lean.Omega.LinearCombo.sub with_native_code with_pinned_visibility
port_definition Lean.Omega.LinearCombo.instSub with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.sub_const by_constructive_casts
port_proof Lean.Omega.LinearCombo.sub_coeffs by_constructive_casts
port_definition Lean.Omega.LinearCombo.neg with_native_code with_pinned_visibility
port_definition Lean.Omega.LinearCombo.instNeg with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.neg_const by_constructive_casts
port_proof Lean.Omega.LinearCombo.neg_coeffs by_constructive_casts
port_alternative_proof Lean.Omega.LinearCombo.sub_eq_add_neg from OmegaChecks.InitPort.Alternatives.Constraint
port_definition Lean.Omega.LinearCombo.smul with_native_code with_pinned_visibility
port_definition Lean.Omega.LinearCombo.instHMulInt with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.smul_const by_constructive_casts
port_proof Lean.Omega.LinearCombo.smul_coeffs by_constructive_casts
port_proof Lean.Omega.LinearCombo.add_eval by_constructive_casts
port_proof Lean.Omega.LinearCombo.neg_eval by_constructive_casts
port_alternative_proof Lean.Omega.LinearCombo.sub_eval from OmegaChecks.InitPort.Alternatives.Constraint
port_proof Lean.Omega.LinearCombo.smul_eval by_constructive_casts
port_proof Lean.Omega.LinearCombo.smul_eval_comm by_constructive_casts
port_definition Lean.Omega.LinearCombo.mul with_native_code with_pinned_visibility
port_proof Lean.Omega.LinearCombo.mul.eq_1 by_constructive_casts
port_alternative_proof Lean.Omega.LinearCombo.mul_eval_of_const_left from OmegaChecks.InitPort.Alternatives.Constraint
port_alternative_proof Lean.Omega.LinearCombo.mul_eval_of_const_right from OmegaChecks.InitPort.Alternatives.Constraint
port_proof Lean.Omega.LinearCombo.mul_eval by_constructive_casts

/- Open: LinearCombo.mk.injEq identifies equality of two linear combinations with
the conjunction of equality of their fields. The pinned proof uses propext. -/

attribute [instance] Omega.Lean.Omega.LinearCombo._sizeOf_inst
attribute [instance] Omega.Lean.Omega.instDecidableEqLinearCombo
attribute [instance] Omega.Lean.Omega.instReprLinearCombo
attribute [instance] Omega.Lean.Omega.LinearCombo.instToString
attribute [instance] Omega.Lean.Omega.LinearCombo.instInhabited
attribute [instance] Omega.Lean.Omega.LinearCombo.instAdd
attribute [instance] Omega.Lean.Omega.LinearCombo.instSub
attribute [instance] Omega.Lean.Omega.LinearCombo.instNeg
attribute [instance] Omega.Lean.Omega.LinearCombo.instHMulInt

/- Open constructor proposition equalities at their pinned types.
Lean.Omega.LinearCombo.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
