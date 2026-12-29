/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dany Fabian
-/

module

prelude
public import OmegaInit.GetElem
public import OmegaInit.SizeOf
import OmegaInit.Data.Repr
import OmegaInit.Data.Option.Basic
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.ByCases
import OmegaInit.PropLemmas

port_inductive Lean.Data.AC.Expr
port_constructor_eliminators Lean.Data.AC.Expr
port_native_records Lean.Data.AC.Variable, Lean.Data.AC.Context
port_native_records Lean.Data.AC.ContextInformation, Lean.Data.AC.EvalInformation
port_definition Lean.Data.AC.Context.var with_native_code with_pinned_visibility

port_definition Lean.Data.AC.instContextInformationContext with_native_code with_pinned_visibility
port_definition Lean.Data.AC.instEvalInformationContext with_native_code with_pinned_visibility
port_definition Lean.Data.AC.Expr.below with_pinned_visibility
port_definition Lean.Data.AC.Expr.brecOn.go with_pinned_visibility
port_definition Lean.Data.AC.Expr.brecOn with_pinned_visibility
port_definition Lean.Data.AC.eval.match_1 with_pinned_visibility
port_definition Lean.Data.AC.eval._f with_pinned_visibility
port_definition Lean.Data.AC.eval with_pinned_visibility
port_structural_code Lean.Data.AC.eval on_arg 5
port_definition Lean.Data.AC.Expr.toList._f with_pinned_visibility
port_definition Lean.Data.AC.Expr.toList with_pinned_visibility
port_structural_code Lean.Data.AC.Expr.toList on_arg 1
port_definition Lean.Data.AC.evalList._sparseCasesOn_1 with_pinned_visibility
port_definition Lean.Data.AC.evalList.match_1 with_pinned_visibility
port_definition Lean.Data.AC.evalList._f with_pinned_visibility
port_definition Lean.Data.AC.evalList with_pinned_visibility
port_structural_code Lean.Data.AC.evalList on_arg 5
port_definition Lean.Data.AC.insert.match_1 with_pinned_visibility
port_definition Lean.Data.AC.insert._f with_pinned_visibility
port_definition Lean.Data.AC.insert with_pinned_visibility
port_structural_code Lean.Data.AC.insert on_arg 2
port_definition Lean.Data.AC.sort.loop.match_1 with_pinned_visibility
port_definition Lean.Data.AC.sort.loop._f with_pinned_visibility
port_definition Lean.Data.AC.sort.loop with_pinned_visibility
port_structural_code Lean.Data.AC.sort.loop on_arg 2
port_definition Lean.Data.AC.sort with_native_code with_pinned_visibility
port_definition Lean.Data.AC.mergeIdem.loop.match_1 with_pinned_visibility
port_definition Lean.Data.AC.mergeIdem.loop._f with_pinned_visibility
port_definition Lean.Data.AC.mergeIdem.loop with_pinned_visibility
port_structural_code Lean.Data.AC.mergeIdem.loop on_arg 2
port_definition Lean.Data.AC.mergeIdem with_native_code with_pinned_visibility
port_definition Lean.Data.AC.removeNeutrals.loop.match_3 with_pinned_visibility
port_definition Lean.Data.AC.removeNeutrals.loop.match_1 with_pinned_visibility
port_definition Lean.Data.AC.removeNeutrals.loop._f with_pinned_visibility
port_definition Lean.Data.AC.removeNeutrals.loop with_pinned_visibility
port_structural_code Lean.Data.AC.removeNeutrals.loop on_arg 4
port_definition Lean.Data.AC.removeNeutrals.match_1 with_pinned_visibility
port_definition Lean.Data.AC.removeNeutrals with_native_code with_pinned_visibility
port_definition Lean.Data.AC.norm with_native_code with_pinned_visibility

port_proof Lean.Data.AC.mergeIdem.loop.eq_def by_constructive_casts
port_proof Lean.Data.AC.removeNeutrals.loop.eq_def by_constructive_casts

port_proof Lean.Data.AC.List.two_step_induction._proof_1 by_constructive_casts
port_proof Lean.Data.AC.List.two_step_induction._proof_2 by_constructive_casts
port_proof Lean.Data.AC.List.two_step_induction._proof_3 by_constructive_casts
port_definition Lean.Data.AC.List.two_step_induction with_pinned_visibility
port_alternative_proof Lean.Data.AC.Context.mergeIdem_nonEmpty from OmegaChecks.InitPort.Alternatives.AC
port_proof Lean.Data.AC.Context.mergeIdem_head by_constructive_casts
port_proof Lean.Data.AC.Context.mergeIdem_head2 by_constructive_casts
port_alternative_proof Lean.Data.AC.Context.evalList_mergeIdem from OmegaChecks.InitPort.Alternatives.AC
port_proof Lean.Data.AC.insert_nonEmpty by_constructive_casts
port_proof Lean.Data.AC.Context.sort_loop_nonEmpty by_constructive_casts
port_proof Lean.Data.AC.Context.evalList_insert by_constructive_casts
port_alternative_proof Lean.Data.AC.Context.evalList_sort_congr from OmegaChecks.InitPort.Alternatives.AC
port_alternative_proof Lean.Data.AC.Context.evalList_sort_loop_swap from OmegaChecks.InitPort.Alternatives.AC
port_alternative_proof Lean.Data.AC.Context.evalList_sort_cons from OmegaChecks.InitPort.Alternatives.AC
port_alternative_proof Lean.Data.AC.Context.evalList_sort from OmegaChecks.InitPort.Alternatives.AC
port_proof Lean.Data.AC.Context.toList_nonEmpty by_constructive_casts
port_proof Lean.Data.AC.Context.unwrap_isNeutral by_constructive_casts
port_alternative_proof Lean.Data.AC.Context.evalList_removeNeutrals from OmegaChecks.InitPort.Alternatives.AC
port_alternative_proof Lean.Data.AC.Context.evalList_append from OmegaChecks.InitPort.Alternatives.AC
port_proof Lean.Data.AC.Context.eval_toList by_constructive_casts
port_proof Lean.Data.AC.Context.eval_norm by_constructive_casts
port_proof Lean.Data.AC.Context.eq_of_norm by_constructive_casts

/- Open at the pinned proposition equalities:
Lean.Data.AC.Expr.var.injEq identifies equality of variable nodes with equality of indices.
Lean.Data.AC.Expr.op.injEq identifies equality of binary nodes with the conjunction of the two child equalities.
Lean.Data.AC.Variable.mk.injEq compares both the value and its dependent neutral-element field.
Lean.Data.AC.Context.mk.injEq compares all data fields, including the operations and variables.
The pinned constructor-injectivity equations use propositional extensionality. -/

port_definition Lean.Data.AC.Variable._sizeOf_1 with_pinned_visibility
port_definition Lean.Data.AC.Variable._sizeOf_inst with_pinned_visibility
port_definition Lean.Data.AC.Context._sizeOf_1 with_pinned_visibility
port_definition Lean.Data.AC.Context._sizeOf_inst with_pinned_visibility
port_definition Lean.Data.AC.Context.ctorIdx with_native_code with_pinned_visibility
port_definition Lean.Data.AC.Context.noConfusionType with_pinned_visibility
port_definition Lean.Data.AC.Context.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.Context.mk.noConfusion with_pinned_visibility
port_proof Lean.Data.AC.Context.mk.inj by_constructive_casts
port_proof Lean.Data.AC.Context.mk.sizeOf_spec by_reflexivity
port_definition Lean.Data.AC.ContextInformation.ctorIdx with_native_code with_pinned_visibility
port_definition Lean.Data.AC.ContextInformation.noConfusionType with_pinned_visibility
port_definition Lean.Data.AC.ContextInformation.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.ContextInformation.mk.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.EvalInformation.ctorIdx with_native_code with_pinned_visibility
port_definition Lean.Data.AC.EvalInformation.noConfusionType with_pinned_visibility
port_definition Lean.Data.AC.EvalInformation.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.EvalInformation.mk.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.Expr._sizeOf_1 with_pinned_visibility
port_definition Lean.Data.AC.Expr._sizeOf_inst with_pinned_visibility
port_proof Lean.Data.AC.Expr.brecOn.eq by_constructive_casts
port_definition Lean.Data.AC.Expr.noConfusionType with_pinned_visibility
port_definition Lean.Data.AC.Expr.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.Expr.op.noConfusion with_pinned_visibility
port_proof Lean.Data.AC.Expr.op.inj by_constructive_casts
port_proof Lean.Data.AC.Expr.op.sizeOf_spec by_reflexivity
port_proof Lean.Data.AC.Expr.toList.eq_1 by_reflexivity
port_proof Lean.Data.AC.Expr.toList.eq_2 by_reflexivity
port_proof Lean.Data.AC.Expr.toList.eq_def by_constructive_casts
port_definition Lean.Data.AC.Expr.var.noConfusion with_pinned_visibility
port_proof Lean.Data.AC.Expr.var.inj by_constructive_casts
port_proof Lean.Data.AC.Expr.var.sizeOf_spec by_reflexivity
port_definition Lean.Data.AC.Variable.ctorIdx with_native_code with_pinned_visibility
port_definition Lean.Data.AC.Variable.noConfusionType with_pinned_visibility
port_definition Lean.Data.AC.Variable.noConfusion with_pinned_visibility
port_definition Lean.Data.AC.Variable.mk.noConfusion with_pinned_visibility
port_proof Lean.Data.AC.Variable.mk.inj by_constructive_casts
port_proof Lean.Data.AC.Variable.mk.sizeOf_spec by_reflexivity
port_proof Lean.Data.AC.eval.eq_1 by_reflexivity
port_proof Lean.Data.AC.eval.eq_2 by_reflexivity
port_proof Lean.Data.AC.eval.eq_def by_constructive_casts
port_proof Lean.Data.AC.evalList.eq_1 by_reflexivity
port_proof Lean.Data.AC.evalList.eq_2 by_reflexivity
port_proof Lean.Data.AC.evalList._sparseCasesOn_1.else_eq by_sparse_cases
port_proof Lean.Data.AC.evalList.eq_def by_sparse_cases
port_proof Lean.Data.AC.evalList.eq_3 by_sparse_cases
port_proof Lean.Data.AC.insert.eq_1 by_reflexivity
port_proof Lean.Data.AC.insert.eq_2 by_reflexivity
port_proof Lean.Data.AC.insert.eq_def by_constructive_casts
port_definition Lean.Data.AC.instBEqExpr.beq._sparseCasesOn_1 with_pinned_visibility
port_definition Lean.Data.AC.instBEqExpr.beq._sparseCasesOn_2 with_pinned_visibility
port_definition Lean.Data.AC.instBEqExpr.beq.match_1 with_pinned_visibility
port_definition Lean.Data.AC.instBEqExpr.beq._f with_pinned_visibility
port_definition Lean.Data.AC.instBEqExpr.beq with_pinned_visibility
port_structural_code Lean.Data.AC.instBEqExpr.beq on_arg 1
port_definition Lean.Data.AC.instBEqExpr with_native_code with_pinned_visibility
port_definition Lean.Data.AC.instInhabitedExpr.default with_native_code with_pinned_visibility
port_definition Lean.Data.AC.instInhabitedExpr with_native_code with_pinned_visibility
port_private_declaration Lean.Data.AC.instReprExpr.repr.match_1 keeping_private_names
port_definition Lean.Data.AC.instReprExpr.repr._f with_pinned_visibility
port_definition Lean.Data.AC.instReprExpr.repr with_pinned_visibility
port_structural_code Lean.Data.AC.instReprExpr.repr on_arg 1
port_definition Lean.Data.AC.instReprExpr with_native_code with_pinned_visibility
port_proof Lean.Data.AC.mergeIdem.eq_1 by_reflexivity
port_proof Lean.Data.AC.mergeIdem.eq_2 by_reflexivity
port_proof Lean.Data.AC.mergeIdem.loop.eq_1 by_reflexivity
port_proof Lean.Data.AC.mergeIdem.loop.eq_2 by_reflexivity
port_proof Lean.Data.AC.norm.eq_1 by_reflexivity
port_proof Lean.Data.AC.removeNeutrals.eq_1 by_reflexivity
port_proof Lean.Data.AC.removeNeutrals.eq_2 by_reflexivity
port_proof Lean.Data.AC.removeNeutrals.loop.eq_1 by_reflexivity
port_proof Lean.Data.AC.removeNeutrals.loop.eq_2 by_reflexivity
port_proof Lean.Data.AC.sort.eq_1 by_reflexivity
port_proof Lean.Data.AC.sort.loop.eq_1 by_reflexivity
port_proof Lean.Data.AC.sort.loop.eq_2 by_reflexivity
port_proof Lean.Data.AC.sort.loop.eq_def by_constructive_casts
port_proof Option.isSome.eq_1 by_reflexivity exposing_proof
port_proof Option.isSome.eq_2 by_reflexivity exposing_proof

attribute [instance] Omega.Lean.Data.AC.Expr._sizeOf_inst
attribute [instance] Omega.Lean.Data.AC.instInhabitedExpr
attribute [instance] Omega.Lean.Data.AC.instReprExpr
attribute [instance] Omega.Lean.Data.AC.instBEqExpr
attribute [instance] Omega.Lean.Data.AC.Variable._sizeOf_inst
attribute [instance] Omega.Lean.Data.AC.Context._sizeOf_inst
attribute [instance] Omega.Lean.Data.AC.instContextInformationContext
attribute [instance] Omega.Lean.Data.AC.instEvalInformationContext
