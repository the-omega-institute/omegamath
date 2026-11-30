/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
import OmegaInit.LawfulBEqTactics
import OmegaInit.Data.BEq
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.SizeOf
import OmegaInit.Data.Nat.Bitwise.Lemmas
public import OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.Data.RArray
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Prelude

/- Open at their pinned types. `Lean.Grind.CommRing.Power.beq'_eq`,
`Lean.Grind.CommRing.Mon.beq'_eq` and `Lean.Grind.CommRing.Poly.beq'_eq` each identify
the truth of a Boolean comparison with the proposition that its operands are equal.
For each carrier the original statement is equivalent to both of these conditions:
every self-equality proposition equals `true = true`, and every equality proposition
for distinct operands equals `false = true`. See `OmegaChecks.InitBoundaries.RingEquality`
and its `powerComparisonIff`, `monomialComparisonIff` and `polynomialComparisonIff`. -/

port_proof cond.eq_1 by_reflexivity
port_proof cond.eq_2 by_reflexivity

public section
namespace Omega.cond
export _root_.cond (eq_1 eq_2)
end Omega.cond

/- The signature of `Lean.Grind.CommRing.inv_split` fixes the selector
`Classical.propDecidable (a = 0)`. With any supplied zero decision its conditional
has a constructive proof. Even returning just the disjunction of the two equations,
uniformly in a field, is equivalent to excluded middle for that field's equalities.
In the two-stage residue model both equations fail at the root on two.
See `OmegaChecks.InitBoundaries.FieldNormalization.inverseBranchesIffEquality` and
`FiniteStages.inverseSplitCounterexample`. -/

/- `Lean.Grind.CommRing.eq_norm_expr` and `eq_norm_expr_nc` are equivalent, for
commutative rings and arbitrary rings respectively, to the identity of propositions
`(a = b) = (a - b = 0)` for all pairs. A true comparison certificate identifies
the two differences. The converse uses the two-variable certificate comparing
`a = b` with `a - b = 0`. See `OmegaChecks.InitBoundaries.RingEquality`. -/

/- `Lean.Grind.CommRing.not_lt_norm` is equivalent to double-negation elimination given
propositional extensionality and quotient soundness. In the two-world polynomial
model, ε ≤ 0 holds at the leaf and fails at the root. See
`OmegaChecks.InitBoundaries.OrderedFieldModel.ringCone`. -/

port_definition Lean.Grind.CommRing.Var with_pinned_visibility
port_inductive Lean.Grind.CommRing.Expr
port_definition Lean.Grind.CommRing.Expr.ctorIdx with_native_code
port_native_records Lean.Grind.CommRing.Power
port_inductive Lean.Grind.CommRing.Mon
port_inductive Lean.Grind.CommRing.Poly
port_definition Lean.Grind.CommRing.Mon.below with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.brecOn.go with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.brecOn with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denote.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.below with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.brecOn.go with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.brecOn with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.below with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.brecOn.eq by_constructive_casts
port_definition Lean.Grind.CommRing.Context with_pinned_visibility
port_definition Lean.Grind.CommRing.Var.denote with_native_code with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.brecOn.go with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.brecOn with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.denote.match_3 with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.denote.match_1 with_native_code with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.denote with_native_code with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denote._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denote with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.denote on_arg 4
port_proof Lean.Grind.CommRing.Expr.brecOn.eq by_constructive_casts

port_definition Lean.Grind.CommRing.Mon.degree._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.degree with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.degree on_arg 1
port_definition Lean.Grind.CommRing.powerRevlex with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.revlexWF.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Power._sizeOf_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Power._sizeOf_inst with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon._sizeOf_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon._sizeOf_inst with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Mon.revlexWF._unary._proof_3 from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.CommRing.Mon.revlexWF._unary._proof_1 by_constructive_casts
port_alternative_proof Lean.Grind.CommRing.Mon.revlexWF._unary._proof_2 from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.CommRing.Mon.revlexWF._unary._proof_4 from OmegaChecks.InitPort.Alternatives.GrindRing
port_definition Lean.Grind.CommRing.Mon.revlexWF._unary with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.revlexWF with_native_code with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Mon.revlexWF._unary.eq_def from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.CommRing.Mon.revlexWF.eq_def by_pointwise_recursion
port_definition Lean.Grind.CommRing.Mon.mul.go.match_3 with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.revlexFuel._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.revlexFuel with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.revlexFuel on_arg 1
port_definition Lean.Grind.CommRing.hugeFuel with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.revlex with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.grevlex with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.combine.go.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.insert.go.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denote.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.addConst.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.addConst.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.addConst.go on_arg 2
port_definition Lean.Grind.CommRing.Poly.addConst with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.concat._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.concat with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.concat on_arg 1
port_definition Lean.Grind.CommRing.Poly.combine.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.combine.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.combine.go on_arg 1
port_definition Lean.Grind.CommRing.Poly.combine with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.pow.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulConst.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulConst.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulConst.go on_arg 2
port_definition Lean.Grind.CommRing.Poly.mulConst with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.varLt with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.concat._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.concat with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.concat on_arg 1
port_definition Lean.Grind.CommRing.Mon.mul.go.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mul.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mul.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.mul.go on_arg 1
port_definition Lean.Grind.CommRing.Mon.mul with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMon.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMon.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulMon.go on_arg 3
port_definition Lean.Grind.CommRing.instBEqPower.beq.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPower.beq with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPower with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.ctorIdx with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqMon.beq._sparseCasesOn_2 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqMon.beq._sparseCasesOn_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqMon.beq.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqMon.beq._f with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqMon.beq with_pinned_visibility
port_structural_code Lean.Grind.CommRing.instBEqMon.beq on_arg 1
port_definition Lean.Grind.CommRing.instBEqMon with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMon with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mul.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mul.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mul.go on_arg 2
port_definition Lean.Grind.CommRing.Poly.mul with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.pow._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.pow with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.pow on_arg 2
port_definition Lean.Grind.CommRing.Poly.ofMon with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.ofVar with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.ofVar with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.insert.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.insert.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.insert.go on_arg 3
port_definition Lean.Grind.CommRing.Poly.insert with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mul_nc.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mulPow_nc with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mul_nc._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mul_nc with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.mul_nc on_arg 1
port_definition Lean.Grind.CommRing.Poly.mulMon_nc.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMon_nc.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulMon_nc.go on_arg 3
port_definition Lean.Grind.CommRing.Poly.mulMon_nc with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mul_nc.go._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mul_nc.go with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mul_nc.go on_arg 2
port_definition Lean.Grind.CommRing.Poly.mul_nc with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.pow_nc._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.pow_nc with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.pow_nc on_arg 2
port_definition Lean.Grind.CommRing.Poly.ctorIdx with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPoly.beq._sparseCasesOn_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPoly.beq._sparseCasesOn_2 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPoly.beq.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPoly.beq._f with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqPoly.beq with_pinned_visibility
port_structural_code Lean.Grind.CommRing.instBEqPoly.beq on_arg 1
port_definition Lean.Grind.CommRing.instBEqPoly with_pinned_visibility


port_private_declaration Lean.Grind.CommRing.Power.denote.match_1.splitter
port_proof Lean.Grind.CommRing.Power.denote_eq by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.denote_ofVar by_constructive_casts
port_definition Lean.Grind.CommRing.Poly.noConfusionType with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.noConfusion with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.add.noConfusion with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.num.noConfusion with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Poly.denote.match_1.splitter
port_proof Lean.Grind.CommRing.Poly.denote.match_1.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.addConst.go.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.denote.match_1.congr_eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.addConst.go.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mulConst.go.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mulConst.go.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.concat.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.concat.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_1 by_constructive_casts
port_private_declaration Lean.Grind.CommRing.Mon.mul.go.match_3.splitter
port_proof Lean.Grind.CommRing.Poly.combine.go.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_4 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.insert.go.match_1.congr_eq_3 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.insert.go.match_1.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_3 by_constructive_casts
port_private_declaration Lean.Grind.CommRing.Poly.insert.go.match_1.splitter
port_proof Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.insert.go.match_1.congr_eq_1 by_constructive_casts
port_private_declaration Lean.Grind.CommRing.Poly.combine.go.match_1.splitter
port_proof Lean.Grind.CommRing.Mon.mul.go.match_3.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.mul.go.match_3.congr_eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.combine.go.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_3 by_constructive_casts
port_private_declaration Lean.Grind.CommRing.Mon.revlexWF.match_1.splitter
port_proof Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexFuel.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_4 by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexFuel.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexWF._unary.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.revlexWF.induct_unfolding by_constructive_casts
port_alternative_proof Lean.Grind.CommRing.eq_of_powerRevlex from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.CommRing.Mon.eq_of_revlexWF from OmegaChecks.InitPort.Alternatives.GrindRing
port_alternative_proof Lean.Grind.CommRing.Mon.eq_of_revlexFuel from OmegaChecks.InitPort.Alternatives.GrindRing
port_proof Lean.Grind.CommRing.Mon.eq_of_revlex by_constructive_casts
port_proof Lean.Grind.CommRing.Mon.eq_of_grevlex by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mul.go.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mul.go.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mulMon.go.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mulMon.go.induct_unfolding by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.pow.match_1.congr_eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.pow.match_1.congr_eq_2 by_constructive_casts
port_private_declaration Lean.Grind.CommRing.Poly.pow.match_1.splitter
port_proof Lean.Grind.CommRing.Poly.pow.match_1.congr_eq_3 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.pow.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.pow.induct_unfolding by_constructive_casts

port_proof Lean.Grind.CommRing.Mon.denote_concat by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.mul.go.eq_def by_constructive_rules
port_private_declaration Lean.Grind.CommRing.Mon.mul.go.match_1.splitter
port_proof Lean.Grind.CommRing.Mon.mul.go.match_1.congr_eq_3 by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.mul.go.match_1.congr_eq_2 by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.mul.go.match_1.congr_eq_1 by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.mul.go.induct_unfolding by_constructive_rules
port_alternative_proof Lean.Grind.CommRing.Mon.denote_mul from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqMon.beq.eq_1 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqMon.beq_spec_1 by_constructive_rules
port_definition Lean.Grind.CommRing.Mon.noConfusionType with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.noConfusion with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mult.noConfusion with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.instBEqMon.beq.match_1.splitter._sparseCasesOn_3 by_sparse_cases
port_private_declaration Lean.Grind.CommRing.instBEqMon.beq.match_1.splitter._sparseCasesOn_5 by_sparse_cases
port_private_declaration Lean.Grind.CommRing.instBEqMon.beq.match_1.splitter by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.brecOn.eq by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqMon.beq._sparseCasesOn_1.else_eq by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqMon.beq._sparseCasesOn_2.else_eq by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqMon.beq.eq_def by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqMon.beq.eq_3 by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqMon.beq_spec_3 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqPower.beq.eq_1 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqPower.beq_spec_1 by_constructive_rules
port_proof Lean.Grind.CommRing.instReflBEqPower by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqMon.beq.eq_2 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqMon.beq_spec_2 by_constructive_rules
port_proof Lean.Grind.CommRing.instReflBEqMon by_constructive_rules
port_proof Lean.Grind.CommRing.instLawfulBEqPower by_constructive_rules
port_proof Lean.Grind.CommRing.instLawfulBEqMon by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqPoly.beq.eq_2 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqPoly.beq_spec_2 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqPoly.beq.eq_1 by_constructive_rules
port_proof Lean.Grind.CommRing.instBEqPoly.beq_spec_1 by_constructive_rules
port_proof Lean.Grind.CommRing.instReflBEqPoly by_constructive_rules
port_private_declaration Lean.Grind.CommRing.instBEqPoly.beq.match_1.splitter._sparseCasesOn_3 by_sparse_cases
port_private_declaration Lean.Grind.CommRing.instBEqPoly.beq.match_1.splitter._sparseCasesOn_5 by_sparse_cases
port_private_declaration Lean.Grind.CommRing.instBEqPoly.beq.match_1.splitter by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqPoly.beq._sparseCasesOn_2.else_eq by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqPoly.beq._sparseCasesOn_1.else_eq by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqPoly.beq.eq_def by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqPoly.beq.eq_3 by_sparse_cases
port_proof Lean.Grind.CommRing.instBEqPoly.beq_spec_3 by_constructive_rules
port_proof Lean.Grind.CommRing.instLawfulBEqPoly by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.pow_nc.eq_def by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.pow_nc.induct_unfolding by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mul_nc.go.eq_def by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mul_nc.go.induct_unfolding by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.insert.go.eq_def by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.insert.go.induct_unfolding by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mulMon_nc.go.eq_def by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mulMon_nc.go.induct_unfolding by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.mulPow_nc.eq_def by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.denote.match_1.congr_eq_2 by_constructive_rules
port_private_declaration Lean.Grind.CommRing.Mon.denote.match_1.splitter
port_proof Lean.Grind.CommRing.Mon.denote.match_1.congr_eq_1 by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.mulPow_nc.fun_cases_unfolding by_constructive_rules
port_proof Lean.Grind.CommRing.Mon.denote_mulPow_nc by_constructive_rules
port_private_declaration Lean.Grind.CommRing.Mon.mul_nc.match_1.splitter._sparseCasesOn_3 by_sparse_cases
port_private_declaration Lean.Grind.CommRing.Mon.mul_nc.match_1.splitter by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.mul_nc.eq_def by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.mul_nc.match_1.congr_eq_2 by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.mul_nc.match_1.congr_eq_1 by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.mul_nc.match_1.congr_eq_3 by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.mul_nc.induct_unfolding by_sparse_cases
port_proof Lean.Grind.CommRing.Mon.denote_mul_nc by_constructive_rules

namespace Omega.Lean.Grind.CommRing
attribute [instance] Power._sizeOf_inst instBEqPower instReflBEqPower instLawfulBEqPower
attribute [instance] Mon._sizeOf_inst instBEqMon instReflBEqMon instLawfulBEqMon
attribute [instance] instBEqPoly instReflBEqPoly instLawfulBEqPoly
end Omega.Lean.Grind.CommRing

/- Lean.Grind.CommRing.le_norm_expr
The reduction EnvelopeOrder.propextFromLeNorm yields propext. -/

/- Lean.Grind.CommRing.le_norm_expr_nc
The reduction EnvelopeOrder.propextFromLeNormNC yields propext. -/

/- Lean.Grind.CommRing.lt_norm_expr
The reduction StrictRingOrder.propextFromLT yields propext. -/

/- Lean.Grind.CommRing.lt_norm_expr_nc
The reduction StrictRingOrder.propextFromLTNC yields propext. -/

/- Open constructor proposition equalities at their pinned types.
Lean.Grind.CommRing.Expr.add.injEq, Lean.Grind.CommRing.Expr.intCast.injEq,
Lean.Grind.CommRing.Expr.mul.injEq, Lean.Grind.CommRing.Expr.natCast.injEq,
Lean.Grind.CommRing.Expr.neg.injEq, Lean.Grind.CommRing.Expr.num.injEq,
Lean.Grind.CommRing.Expr.pow.injEq, Lean.Grind.CommRing.Expr.sub.injEq,
Lean.Grind.CommRing.Expr.var.injEq, Lean.Grind.CommRing.Mon.mult.injEq,
Lean.Grind.CommRing.Poly.add.injEq, Lean.Grind.CommRing.Poly.num.injEq,
Lean.Grind.CommRing.Power.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
