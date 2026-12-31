/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.RArray
import OmegaInit.Data.Bool
import OmegaInit.PropLemmas
import all OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.Data.List.Basic
import OmegaInit.Data.Prod
import OmegaInit.LawfulBEqTactics

port_definition Nat.Internal.Linear.Var
port_definition Nat.Internal.Linear.Context
port_definition Nat.Internal.Linear.fixedVar with_native_code
port_definition Nat.Internal.Linear.Var.denote
port_structural_code Nat.Internal.Linear.Var.denote on_arg 2 using
  fun ctx v => Bool.casesOn (motive := fun _ => Nat) (Nat.beq v Omega.Nat.Internal.Linear.fixedVar)
    (Omega.Lean.RArray.get ctx v) (Nat.succ Nat.zero)
port_definition Nat.Internal.Linear.Poly
port_definition Nat.Internal.Linear.hugeFuel with_native_code
port_inductive Nat.Internal.Linear.Expr
port_constructor_eliminators Nat.Internal.Linear.Expr
port_definition Nat.Internal.Linear.Expr.below
port_definition Nat.Internal.Linear.Expr.brecOn.go
port_definition Nat.Internal.Linear.Expr.brecOn
port_definition Nat.Internal.Linear.Expr.denote.match_1
port_definition Nat.Internal.Linear.Expr.denote._f
port_definition Nat.Internal.Linear.Expr.denote
open Omega.Nat.Internal.Linear in
port_structural_code Nat.Internal.Linear.Expr.denote on_arg 2 using
  fun ctx e => Expr.casesOn (motive := fun _ => Nat) e
    (fun n => n) (fun v => Var.denote ctx v)
    (fun a b => Nat.add (Expr.denote ctx a) (Expr.denote ctx b))
    (fun k a => Nat.mul k (Expr.denote ctx a))
    (fun a k => Nat.mul (Expr.denote ctx a) k)
port_definition Nat.Internal.Linear.Expr.inc with_native_code

port_definition Nat.Internal.Linear.Poly.denote.match_1
port_definition Nat.Internal.Linear.Poly.denote._f
port_definition Nat.Internal.Linear.Poly.denote
open Omega.Nat.Internal.Linear in
port_structural_code Nat.Internal.Linear.Poly.denote on_arg 2 using
  fun ctx p => Omega.List.casesOn (motive := fun _ => Nat) p Nat.zero
    (fun kv rest => Nat.add (Nat.mul kv.fst (Var.denote ctx kv.snd)) (Poly.denote ctx rest))
port_definition Nat.Internal.Linear.Poly.denote_eq
port_definition Nat.Internal.Linear.Poly.denote_le
port_definition Nat.Internal.Linear.Poly.isNum?._sparseCasesOn_1 by_constructive_casts
port_definition Nat.Internal.Linear.Poly.isZero.match_1 with_native_code
port_definition Nat.Internal.Linear.Poly.isZero with_native_code
port_proof Nat.Internal.Linear.Poly.isZero.eq_1 by_constructive_casts
namespace Omega.Nat.Internal.Linear

private theorem isZeroOfNeNil (p : Poly) (h : Eq p Omega.List.nil → Omega.False) :
    Eq (Poly.isZero p) Bool.false :=
  Omega.List.casesOn (motive := fun xs => (Eq xs Omega.List.nil → Omega.False) →
      Eq (Poly.isZero xs) Bool.false) p
    (fun impossible => Omega.False.elim (impossible rfl)) (fun _ _ _ => rfl) h

private theorem denoteZero (ctx : Context) {p : Poly} (h : Eq (Poly.isZero p) Bool.true) :
    Eq (Poly.denote ctx p) Nat.zero :=
  Omega.List.casesOn (motive := fun xs => Eq (Poly.isZero xs) Bool.true →
      Eq (Poly.denote ctx xs) Nat.zero) p
    (fun _ => rfl) (fun _ _ impossible => Bool.noConfusion impossible) h

end Omega.Nat.Internal.Linear

port_proof Nat.Internal.Linear.Poly.isZero.eq_2 using Omega.Nat.Internal.Linear.isZeroOfNeNil
port_proof Nat.Internal.Linear.Poly.of_isZero using Omega.Nat.Internal.Linear.denoteZero
port_proof Nat.Internal.Linear.Poly.denote_cons by_reflexivity
port_definition Nat.Internal.Linear.Poly.isNonZero._f
port_definition Nat.Internal.Linear.Poly.isNonZero
port_structural_code Nat.Internal.Linear.Poly.isNonZero on_arg 1
port_proof Nat.Internal.Linear.Poly.isNonZero.eq_1 by_reflexivity
port_proof Nat.Internal.Linear.Poly.isNonZero.eq_2 by_reflexivity

port_native_records Nat.Internal.Linear.PolyCnstr, Nat.Internal.Linear.ExprCnstr
port_definition Nat.Internal.Linear.PolyCnstr.isValid with_native_code
port_definition Nat.Internal.Linear.PolyCnstr.isUnsat with_native_code
port_definition Nat.Internal.Linear.PolyCnstr.denote
port_definition Nat.Internal.Linear.ExprCnstr.denote
port_proof Nat.Internal.Linear.PolyCnstr.isValid.eq_1 by_reflexivity
port_proof Nat.Internal.Linear.PolyCnstr.isUnsat.eq_1 by_reflexivity
port_definition Nat.Internal.elimOffset with_native_code

/- The following pinned public types use equality between propositions.
Poly.denote_eq_cancel_eq and Poly.denote_le_cancel_eq identify the predicates
before and after cancellation. Expr.of_cancel_eq, Expr.of_cancel_le,
Expr.of_cancel_lt, ExprCnstr.denote_toNormPoly and ExprCnstr.eq_of_toNormPoly_eq
transport those predicate identities across expression normalisation.
PolyCnstr.eq_true_of_isValid, PolyCnstr.eq_false_of_isUnsat,
ExprCnstr.eq_true_of_isValid and ExprCnstr.eq_false_of_isUnsat identify the
denotation with True or False. The necessary arithmetic identities are checked
in OmegaChecks.InitInventory.OrderedAlgebra.
The pinned proofs of Expr.num.injEq, Expr.var.injEq, Expr.add.injEq,
Expr.mulL.injEq, Expr.mulR.injEq, PolyCnstr.mk.injEq and ExprCnstr.mk.injEq
identify constructor and field equality propositions using propext. -/

/- Open constructor proposition equalities at their pinned types.
Nat.Internal.Linear.Expr.add.injEq, Nat.Internal.Linear.Expr.mulL.injEq,
Nat.Internal.Linear.Expr.mulR.injEq, Nat.Internal.Linear.Expr.num.injEq,
Nat.Internal.Linear.Expr.var.injEq, Nat.Internal.Linear.ExprCnstr.mk.injEq,
Nat.Internal.Linear.PolyCnstr.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition Nat.Internal.Linear.Expr.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.add.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.add.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.add.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.brecOn.eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.mulL.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.mulL.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.mulL.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.mulR.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.mulR.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.mulR.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.num.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.num.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.num.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.insert._f with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.insert keeping_private_names with_pinned_visibility
port_structural_code Nat.Internal.Linear.Poly.insert on_arg 3 keeping_private_names
port_definition Nat.Internal.Linear.Poly.norm.go._f keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.norm.go keeping_private_names with_pinned_visibility
port_structural_code Nat.Internal.Linear.Poly.norm.go on_arg 1 keeping_private_names
port_definition Nat.Internal.Linear.Poly.norm with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.toPoly.go.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.toPoly.go._f with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.toPoly.go keeping_private_names with_pinned_visibility
port_structural_code Nat.Internal.Linear.Expr.toPoly.go on_arg 2 keeping_private_names
port_definition Nat.Internal.Linear.Expr.toPoly with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.toNormPoly with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toNormPoly.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toPoly.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toPoly.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toPoly.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toPoly.go.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toPoly.go.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.toPoly.go.eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Expr.var.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.var.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Expr.var.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.ExprCnstr.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.ExprCnstr.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.cancelAux.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.cancelAux.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.cancelAux._f with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.cancelAux keeping_private_names with_pinned_visibility
port_structural_code Nat.Internal.Linear.Poly.cancelAux on_arg 1 keeping_private_names
port_definition Nat.Internal.Linear.Poly.cancel with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.norm.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr.toNormPoly with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.ExprCnstr.toNormPoly.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.ExprCnstr.toPoly with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.ExprCnstr.toPoly.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.norm with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.ExprCnstr.toPoly_norm_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.cancelAux.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.cancelAux.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.cancelAux.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.denote_eq.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.denote_le.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.insert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.insert.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.isNum?.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.isNum? with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.norm.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.norm.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.norm.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.monomialToExpr with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.toExpr.go._f with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.Poly.toExpr.go keeping_private_names with_pinned_visibility
port_structural_code Nat.Internal.Linear.Poly.toExpr.go on_arg 2 keeping_private_names
port_definition Nat.Internal.Linear.Poly.toExpr with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.PolyCnstr.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.PolyCnstr.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.PolyCnstr.toExpr with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq._sparseCasesOn_5 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq._sparseCasesOn_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq._sparseCasesOn_2 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq._sparseCasesOn_4 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq._sparseCasesOn_3 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq._f with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqExpr.beq keeping_private_names with_pinned_visibility
port_structural_code Nat.Internal.Linear.instBEqExpr.beq on_arg 1 keeping_private_names
port_definition Nat.Internal.Linear.instBEqExpr with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqPolyCnstr.beq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqPolyCnstr.beq with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instBEqPolyCnstr with_native_code keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instInhabitedExpr.default with_native_code keeping_private_names with_pinned_visibility
port_definition Nat.Internal.Linear.instInhabitedExpr with_native_code keeping_private_names with_pinned_visibility


port_private_declaration Nat.Internal.Linear.eq_of_not_blt_eq_true by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Poly.denote_append.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Poly.cancelAux.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Poly.cancelAux.match_1.eq_2 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Poly.denote_insert.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Poly.of_isNonZero.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Poly.denote_norm_go.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.Expr.toPoly.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof Nat.Internal.Linear.Expr.toPoly.go.induct by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Nat.Internal.Linear.Expr.denote_toPoly_go from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Expr.denote_toPoly from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.ExprCnstr.denote_toPoly from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_private_declaration Nat.Internal.Linear.PolyCnstr.eq_true_of_isValid.match_1_4 by_constructive_rules keeping_private_names
port_proof Nat.Internal.Linear.instBEqPolyCnstr.beq_spec_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.Internal.Linear.Poly.denote.match_1.splitter by_constructive_rules keeping_private_names
port_proof Nat.Internal.Linear.Poly.insert.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.Internal.Linear.PolyCnstr.eq_false_of_isUnsat.match_1_6 by_constructive_rules keeping_private_names
port_private_declaration Nat.Internal.Linear.PolyCnstr.eq_false_of_isUnsat.match_1_4 by_constructive_rules keeping_private_names
port_proof Nat.Internal.Linear.Expr.toPoly.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.Internal.Linear.Poly.cancelAux.match_3.splitter by_constructive_rules keeping_private_names
port_proof Nat.Internal.Linear.Poly.cancelAux.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.cancelAux.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instBEqPolyCnstr.beq_spec_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instBEqPolyCnstr.beq_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.norm.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.isNonZero.eq_def by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Nat.Internal.Linear.Poly.denote_append from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.denote_reverse from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.denote_eq_cancelAux from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.of_denote_eq_cancelAux from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.denote_le_cancelAux from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.of_denote_le_cancelAux from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules

port_proof Nat.Internal.Linear.Poly.of_denote_le_cancel by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.of_denote_eq_cancel by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.denote_eq_cancel by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.Poly.denote_le_cancel by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Nat.Internal.Linear.Poly.denote_insert from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.of_isNonZero from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.denote_norm_go from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Poly.denote_sort from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules
port_alternative_proof Nat.Internal.Linear.Expr.eq_of_toNormPoly from OmegaChecks.InitPort.Alternatives.NatLinear by_constructive_rules

port_direct_simp_rules
port_defeq_tags

attribute [defeq] Omega.Nat.Internal.Linear.Poly.denote_eq.eq_1
attribute [defeq] Omega.Nat.Internal.Linear.ExprCnstr.toPoly_norm_eq
attribute [defeq] Omega.Nat.Internal.Linear.Poly.denote_le.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toPoly.go.eq_3
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.isNonZero.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.isZero.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toPoly.go.eq_2
attribute [backward_defeq] Omega.Nat.Internal.Linear.PolyCnstr.isUnsat.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.norm.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.cancelAux.eq_2
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.insert.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.cancelAux.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toPoly.go.eq_5
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toPoly.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.PolyCnstr.isValid.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toPoly.go.eq_4
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toNormPoly.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.norm.go.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.ExprCnstr.toPoly.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.isNonZero.eq_2
attribute [backward_defeq] Omega.Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_def
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.insert.eq_2
attribute [backward_defeq] Omega.Nat.Internal.Linear.ExprCnstr.toNormPoly.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Expr.toPoly.go.eq_1
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.norm.go.eq_2
attribute [backward_defeq] Omega.Nat.Internal.Linear.Poly.cancelAux.eq_4
attribute [backward_defeq] Omega.Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_1
attribute [instance] Omega.Nat.Internal.Linear.instInhabitedExpr
attribute [instance] Omega.Nat.Internal.Linear.instBEqExpr
attribute [instance] Omega.Nat.Internal.Linear.instBEqPolyCnstr
port_proof Nat.Internal.Linear.Expr.eq_of_toNormPoly_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instReflBEqPolyCnstr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.Internal.Linear.instLawfulBEqPolyCnstr by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Nat.Internal.Linear.instReflBEqPolyCnstr
attribute [instance] Omega.Nat.Internal.Linear.instLawfulBEqPolyCnstr

port_grind_pattern Nat.Internal.Linear.Expr.num.sizeOf_spec
port_grind_pattern Nat.Internal.Linear.Expr.var.sizeOf_spec
port_grind_pattern Nat.Internal.Linear.Expr.add.sizeOf_spec
port_grind_pattern Nat.Internal.Linear.Expr.mulL.sizeOf_spec
port_grind_pattern Nat.Internal.Linear.Expr.mulR.sizeOf_spec
port_grind_pattern Nat.Internal.Linear.PolyCnstr.mk.sizeOf_spec
port_grind_pattern Nat.Internal.Linear.ExprCnstr.mk.sizeOf_spec
