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
import all OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.Data.RArray
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.GrindInstances.Ring.Int
import all OmegaInit.Data.Int.DivMod.Bootstrap
import all OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.Int.DivMod.Lemmas
import all OmegaInit.Data.Order.Lemmas
import all OmegaInit.Data.Int.Lemmas
import all OmegaInit.Data.Int.Pow
import all OmegaInit.Data.Int.Package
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
port_definition Lean.Grind.CommRing.Power.denote.match_1 with_pinned_visibility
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
attribute [local instance] Power._sizeOf_inst instBEqPower instReflBEqPower instLawfulBEqPower
attribute [local instance] Mon._sizeOf_inst instBEqMon instReflBEqMon instLawfulBEqMon
attribute [local instance] instBEqPoly instReflBEqPoly instLawfulBEqPoly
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

port_definition Lean.Grind.CommRing.Expr.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.add.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.pow.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.natCast.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.sub.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.neg.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.intCast.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.mul.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.num.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.var.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.add.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.add.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.add.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.denoteInt keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.denote keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.denote.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denote._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denote keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.denote on_arg 4 keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denote.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_ofMon by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_ofVar by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_addConst by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_combine by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulConst by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulMon by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mul_go by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_pow by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly._sparseCasesOn_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly.match_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly.match_4 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.toPoly on_arg 1 keeping_private_names
port_alternative_proof Lean.Grind.CommRing.denoteInt_eq from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Expr.denote_toPoly from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Poly._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly._sizeOf_inst keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Poly.combineC._unary._proof_2 from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Poly.addConstC._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.addConstC keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.addConstC on_arg 1 keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Poly.combineC._unary._proof_3 from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Poly.combineC._unary._proof_1 from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Poly.combineC._unary keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.combineC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combineC._unary.eq_def by_pointwise_recursion with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combineC.eq_def by_pointwise_recursion with_pinned_visibility
port_pointwise_code Lean.Grind.CommRing.Poly.combineC using Omega.Lean.Grind.CommRing.Poly.combineC.eq_def
port_definition Lean.Grind.CommRing.Poly.mulConstC.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulConstC.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulConstC.go on_arg 3 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.mulConstC with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMonC.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMonC.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulMonC.go on_arg 4 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.mulMonC with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulC.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulC.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulC.go on_arg 3 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.mulC with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.powC._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.powC keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.powC on_arg 2 keeping_private_names
port_proof Lean.Grind.CommRing.Poly.mulConstC.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulConstC.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulConstC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Poly.denote_mulConstC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Expr.toPolyC.go.match_4 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyC.go._sparseCasesOn_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyC.go.match_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyC.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyC.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.toPolyC.go on_arg 2 keeping_private_names
port_private_declaration Lean.Grind.CommRing.Poly.pow.match_1.eq_2 by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.Poly.pow.match_1.eq_3 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.powC.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.powC.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulC.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulC.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMonC.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMonC.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulMonC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combineC._unary.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combineC.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Poly.denote_addConstC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Poly.denote_combineC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denote_mulC_go by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_powC by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyC with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Expr.denote_toPolyC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Poly.mulMonC_nc.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMonC_nc.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulMonC_nc.go on_arg 4 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.mulMonC_nc with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulC_nc.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulC_nc.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.mulC_nc.go on_arg 3 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.mulC_nc with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.powC_nc._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.powC_nc keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.powC_nc on_arg 2 keeping_private_names
port_definition Lean.Grind.CommRing.Expr.toPolyC_nc.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyC_nc.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.toPolyC_nc.go on_arg 2 keeping_private_names
port_definition Lean.Grind.CommRing.Expr.toPolyC_nc with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulC_nc.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulC_nc.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMonC_nc.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMonC_nc.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Poly.denote_mulMonC_nc_go._simp_1_5 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denote_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulMonC_nc_go by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulMonC_nc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulC_nc_go by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulC_nc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.powC_nc.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.powC_nc.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_powC_nc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Expr.denote_toPolyC_nc from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Expr.toPoly_nc._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly_nc keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.toPoly_nc on_arg 1 keeping_private_names
port_private_declaration Lean.Grind.CommRing.Poly.denote_mulMon_nc_go._simp_1_5 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denote_mulMon_nc_go by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mulMon_nc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mul_nc_go by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_mul_nc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_pow_nc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Expr.denote_toPoly_nc from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.eq_of_toPolyC_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.eq_of_toPolyC_nc_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.eq_of_toPoly_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.eq_of_toPoly_nc_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.intCast.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.intCast.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.intCast.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.mul.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.mul.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.mul.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.natCast.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.natCast.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.natCast.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.neg.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.neg.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.neg.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.num.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.num.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.num.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.pow.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.pow.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.pow.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.sub.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.sub.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.sub.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_10 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_11 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_12 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Expr.toPoly.match_1.splitter._sparseCasesOn_5 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.toPoly._sparseCasesOn_1.else_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Expr.toPoly.match_1.eq_5 by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.Expr.toPoly.match_4.splitter by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_13 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_7 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_8 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.eq_9 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_1.congr_eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Expr.toPoly.match_1.splitter by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.toPoly.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_8 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_1.congr_eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_7 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_1.congr_eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_9 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Expr.toPolyC.go.match_4.splitter by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Expr.toPolyC.go.match_1.splitter._sparseCasesOn_3 by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.Expr.toPolyC.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.toPolyC.go._sparseCasesOn_1.else_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_1.congr_eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_8 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_7 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_9 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.match_4.congr_eq_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC_nc.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyC_nc.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.degree_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.powerRevlex_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.revlex_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.grevlex_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.addConst_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.combine_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulConst_k keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPoly_k keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly_k.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Poly.mulConst_k_eq_mulConst from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_private_declaration cond.match_1.splitter by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.powerRevlex_k_eq_powerRevlex by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Mon.revlex_k_eq_revlex from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Mon.degree.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.degree_k_eq_degree by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Mon.grevlex_k_eq_grevlex from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Poly.addConst_k_eq_addConst from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Poly.combine_k_eq_combine from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.Expr.toPoly_k_eq_toPoly from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Expr.toPoly_nc.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPoly_nc.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.var.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.var.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.var.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.beq' keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.beq' keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.beq'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.cancelVar._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.cancelVar keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.cancelVar on_arg 1 keeping_private_names
port_proof Lean.Grind.CommRing.Mon.cancelVar.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.cancelVar.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.concat.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.concat.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.concat.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.degreeOf._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.degreeOf keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.degreeOf on_arg 1 keeping_private_names
port_proof Lean.Grind.CommRing.Mon.degreeOf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.degreeOf.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.degreeOf.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denote'.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denote'.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.denote'.go on_arg 4 keeping_private_names
port_definition Lean.Grind.CommRing.Mon.denote' with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote'.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote'.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote'.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote'_eq_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denoteAsIntModule.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.denoteAsIntModule.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.denoteAsIntModule.go on_arg 4 keeping_private_names
port_definition Lean.Grind.CommRing.Mon.denoteAsIntModule with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule_go_eq_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denoteAsIntModule_eq_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote_cancelVar by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mulPow._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mulPow keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.mulPow on_arg 2 keeping_private_names
port_private_declaration Lean.Grind.CommRing.le_of_blt_false by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.eq_of_blt_false by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Mon.mulPow.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.mulPow.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.denote_mulPow by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.grevlex.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.length._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.length keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Mon.length on_arg 1 keeping_private_names
port_definition Lean.Grind.CommRing.Mon.mul_k keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.mul_k_eq_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.mult.elim with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.mult.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.mult.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.ofVar.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.revlexFuel.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.revlexFuel.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.revlexFuel.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.revlexFuel.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.revlexFuel.eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Mon.unit.elim with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Mon.unit.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.add.elim with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.add.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.add.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.addConst.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.addConst.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.addConst.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.addConstC.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.addConstC.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.beq' keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.beq'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.cancelVar'._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.cancelVar' keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.cancelVar' on_arg 3 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.cancelVar with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.cancelVar'.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.cancelVar'.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.cancelVar.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combine.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combine.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combine.go.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combine.go.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.combine.go.eq_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.denoteTerm with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denote'.go.match_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denote'.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denote'.go keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_pointwise_code Lean.Grind.CommRing.Poly.denote'.go using Omega.Lean.Grind.CommRing.Poly.denote'.go.eq_def
port_definition Lean.Grind.CommRing.Poly.denote' with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Poly.denote'.go.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.Poly.denote'.go.match_1.eq_1 by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.Poly.denote'.go.match_1.eq_2 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denote'.go.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'.go.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'.go.match_1.congr_eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denoteTerm_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote'_eq_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denoteAsIntModule._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denoteAsIntModule keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.denoteAsIntModule on_arg 4 keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denoteAsIntModule.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denoteAsIntModule.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denoteAsIntModule.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denoteAsIntModule_eq_denote by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Poly.denote_cancelVar'.match_1_6 by_constructive_rules keeping_private_names
port_private_declaration Lean.Grind.CommRing.Poly.denote_cancelVar'._simp_1_5 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.denote_cancelVar' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.denote_cancelVar by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.insertC.go._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.insertC.go keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.insertC.go on_arg 4 keeping_private_names
port_definition Lean.Grind.CommRing.Poly.insertC with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.insertC.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.insertC.go.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.insertC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Poly.denote_insertC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.insert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.isSorted.match_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.isSorted._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.isSorted keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.isSorted on_arg 1 keeping_private_names
port_proof Lean.Grind.CommRing.Poly.mul.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulC_nc.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulConst.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulConst.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulConst.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulConst_k.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMon.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMon.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMon.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMonC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMonC_nc.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.mulMon_k keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mulMon_k.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Poly.mulMon_k_eq_mulMon from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.mulMon_nc.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.mul_nc.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.normEq0._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.normEq0 keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.normEq0 on_arg 1 keeping_private_names
port_proof Lean.Grind.CommRing.Poly.normEq0.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.normEq0.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.normEq0.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.of_mod_eq_0 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Poly.normEq0_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.num.elim with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.num.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.num.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.ofMon.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Poly.ofVar.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Power.beq'.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.ctorIdx keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Power.denote.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Power.denote.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Power.denote.match_1.eq_3 by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Power.denote.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Var.revlex with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.revlex with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Var.eq_of_revlex by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Power.eq_of_revlex from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Power.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Power.mk.noConfusion keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Power.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Power.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Power.revlex.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.core_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.core from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.core_certC keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.coreC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Stepwise.core_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.core_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_init by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.d_step1_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.d_step1 from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.d_step1_certC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_step1C by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_step1_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_step1_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.d_stepk_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.d_stepk from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.d_stepk_certC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_stepkC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_stepk_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.d_stepk_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.mul_ne_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.diseq_mul from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.div_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.div from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.div_certC keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.divC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Stepwise.div_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.div_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.mul_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.mul from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Stepwise.eq_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.imp_1eq_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.imp_1eq from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.imp_1eq_certC keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.imp_1eqC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Stepwise.imp_1eq_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.imp_1eq_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.imp_keq_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.imp_keq from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.imp_keq_certC keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.imp_keqC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.Stepwise.imp_keq_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.imp_keq_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.inv by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.mul_certC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.mulC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.mul_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.mul_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.mul_ne_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.simp_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.simp from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.simp_certC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.simpC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.simp_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.simp_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.superpose_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.Stepwise.superpose from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.Stepwise.superpose_certC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.superposeC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.superpose_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.superpose_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.unsat_eq_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.unsat_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.Stepwise.unsat_eq_certC keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.unsat_eqC by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.unsat_eq_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Stepwise.unsat_eq_certC.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.Var.revlex.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.cancel_var_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.cancel_var_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.d_normEq0_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.d_normEq0 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.d_normEq0_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.denoteInt.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.denoteTerm.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.diseq0_to_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.diseq_cancel_var by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.diseq_int_module by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.diseq_norm from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.diseq_to_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_cancel_var by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.eq_gcd_cert.match_1 keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.gcd_eq_0 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.eq_gcd_cert with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_gcd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_gcd_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_gcd_cert.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_gcd_cert.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_gcd_cert.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_int_module by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_norm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_norm0 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.eq_normEq0_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_normEq0 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.eq_normEq0_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_5 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_7 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_8 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_9 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_6 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_3 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_2 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._sparseCasesOn_4 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq.match_1 keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instBEqExpr.beq keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.instBEqExpr.beq on_arg 1 keeping_private_names
port_definition Lean.Grind.CommRing.instBEqExpr with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.instBEqMon.beq_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.instBEqPoly.beq_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.instBEqPower.beq.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.instBEqPower.beq.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.instBEqPower.beq_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.instBEqPower.beq_spec_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedExpr.default with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedExpr with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedMon.default with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedMon with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedPoly.default with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedPoly with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedPower.default with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instInhabitedPower with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.instReprMon.repr.match_1 by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.instReprPower.repr with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instReprPower with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instReprMon.repr._f keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.instReprMon.repr keeping_private_names with_pinned_visibility
port_structural_code Lean.Grind.CommRing.instReprMon.repr on_arg 1 keeping_private_names
port_definition Lean.Grind.CommRing.instReprMon with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.intCast_eq_denoteInt from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.inv_int_eqC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.inv_int_eq from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.inv_int_eq' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.inv_zero_eqC from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.le_cancel_var by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.le_int_module by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.mul_ineq_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.le_mul from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.le_norm from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.le_norm0 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.lt_cancel_var by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.lt_int_module by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.lt_mul from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_alternative_proof Lean.Grind.CommRing.lt_norm from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.lt_norm0 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.mul_ineq_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.norm_cnstr_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.norm_cnstr_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.norm_cnstr_nc_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.norm_cnstr_nc_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.norm_eq_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.norm_eq_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.norm_eq_nc_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.norm_eq_nc_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.norm_int_cert keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.norm_int_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.norm_int by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.not_le_norm from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_definition Lean.Grind.CommRing.one_eq_zero_unsat_cert keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.one_eq_zero_unsat from OmegaChecks.InitPort.Alternatives.GrindRing by_constructive_rules keeping_private_names
port_proof Lean.Grind.CommRing.one_eq_zero_unsat_cert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.powerRevlex.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.powerRevlex_k.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility


attribute [instance] Omega.Lean.Grind.CommRing.Expr._sizeOf_inst
attribute [instance] Omega.Lean.Grind.CommRing.instInhabitedExpr
attribute [instance] Omega.Lean.Grind.CommRing.instBEqExpr
attribute [instance] Omega.Lean.Grind.CommRing.Power._sizeOf_inst
attribute [instance] Omega.Lean.Grind.CommRing.instBEqPower
attribute [instance] Omega.Lean.Grind.CommRing.instReflBEqPower
attribute [instance] Omega.Lean.Grind.CommRing.instLawfulBEqPower
attribute [instance] Omega.Lean.Grind.CommRing.instReprPower
attribute [instance] Omega.Lean.Grind.CommRing.instInhabitedPower
attribute [instance] Omega.Lean.Grind.CommRing.Mon._sizeOf_inst
attribute [instance] Omega.Lean.Grind.CommRing.instBEqMon
attribute [instance] Omega.Lean.Grind.CommRing.instReflBEqMon
attribute [instance] Omega.Lean.Grind.CommRing.instLawfulBEqMon
attribute [instance] Omega.Lean.Grind.CommRing.instReprMon
attribute [instance] Omega.Lean.Grind.CommRing.instInhabitedMon
attribute [instance] Omega.Lean.Grind.CommRing.Poly._sizeOf_inst
attribute [instance] Omega.Lean.Grind.CommRing.instBEqPoly
attribute [instance] Omega.Lean.Grind.CommRing.instReflBEqPoly
attribute [instance] Omega.Lean.Grind.CommRing.instLawfulBEqPoly
attribute [instance] Omega.Lean.Grind.CommRing.instInhabitedPoly

port_direct_simp_rules
port_defeq_tags

port_grind_pattern Lean.Grind.CommRing.Expr.num.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.natCast.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.intCast.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.var.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.neg.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.add.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.sub.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.mul.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Expr.pow.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Power.mk.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Mon.unit.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Mon.mult.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Poly.num.sizeOf_spec
port_grind_pattern Lean.Grind.CommRing.Poly.add.sizeOf_spec
