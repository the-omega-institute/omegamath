/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.RArray
import OmegaInit.Data.Int.LemmasAux

port_definition Int.Internal.Linear.Var
port_definition Int.Internal.Linear.Context
port_definition Int.Internal.Linear.Var.denote with_native_code
port_inductive Int.Internal.Linear.Expr
port_inductive Int.Internal.Linear.Poly
port_constructor_eliminators Int.Internal.Linear.Expr, Int.Internal.Linear.Poly

port_definition Int.Internal.Linear.hugeFuel with_native_code
port_definition Int.Internal.Linear.Poly.beq'
port_definition Int.Internal.Linear.Poly.denote'.go
port_definition Int.Internal.Linear.Poly.denote'
port_definition Int.Internal.Linear.Poly.addConst_k
port_proof Int.Internal.Linear.sub_fold by_reflexivity
port_proof Int.Internal.Linear.neg_fold by_reflexivity

port_definition Int.Internal.Linear.Expr.below
port_definition Int.Internal.Linear.Expr.brecOn.go
port_definition Int.Internal.Linear.Expr.brecOn
port_definition Int.Internal.Linear.Expr.denote.match_1
port_definition Int.Internal.Linear.Expr.denote._f
port_definition Int.Internal.Linear.Expr.denote
port_structural_code Int.Internal.Linear.Expr.denote on_arg 2
port_definition Int.Internal.Linear.Poly.below
port_definition Int.Internal.Linear.Poly.brecOn.go
port_definition Int.Internal.Linear.Poly.brecOn
port_definition Int.Internal.Linear.Poly.denote.match_1
port_definition Int.Internal.Linear.Poly.denote._f
port_definition Int.Internal.Linear.Poly.denote
port_structural_code Int.Internal.Linear.Poly.denote on_arg 2
port_definition Int.Internal.Linear.Poly.addConst._f
port_definition Int.Internal.Linear.Poly.addConst
port_structural_code Int.Internal.Linear.Poly.addConst on_arg 1
port_definition Int.Internal.Linear.Poly.getConst._f
port_definition Int.Internal.Linear.Poly.getConst
port_structural_code Int.Internal.Linear.Poly.getConst on_arg 1
port_definition Int.Internal.Linear.Poly.coeff.match_1
port_definition Int.Internal.Linear.Poly.coeff._f
port_definition Int.Internal.Linear.Poly.coeff
port_structural_code Int.Internal.Linear.Poly.coeff on_arg 1
port_definition Int.Internal.Linear.Poly.coeff_k
port_definition Int.Internal.Linear.Poly.mul_k
port_definition Int.Internal.Linear.Poly.isUnsatEq_k
port_definition Int.Internal.Linear.Poly.isUnsatDiseq_k
port_definition Int.Internal.Linear.Poly.append._f
port_definition Int.Internal.Linear.Poly.append
port_structural_code Int.Internal.Linear.Poly.append on_arg 1
port_definition Int.Internal.Linear.Poly.mul'._f
port_definition Int.Internal.Linear.Poly.mul'
port_structural_code Int.Internal.Linear.Poly.mul' on_arg 1
port_definition Int.Internal.Linear.Poly.mul with_native_code
port_definition Int.Internal.Linear.Expr.toPoly'.go.match_1
port_definition Int.Internal.Linear.Expr.toPoly'.go._f
port_definition Int.Internal.Linear.Expr.toPoly'.go
port_structural_code Int.Internal.Linear.Expr.toPoly'.go on_arg 1
port_definition Int.Internal.Linear.Expr.toPoly' with_native_code
port_definition Int.Internal.Linear.Expr.noConfusionType
port_definition Int.Internal.Linear.Expr.noConfusion
port_definition Int.Internal.Linear.Expr.add.noConfusion
port_proof Int.Internal.Linear.Expr.add.inj
port_definition Int.Internal.Linear.Expr.sub.noConfusion
port_proof Int.Internal.Linear.Expr.sub.inj
port_definition Int.Internal.Linear.Expr.num.noConfusion
port_proof Int.Internal.Linear.Expr.num.inj
port_definition Int.Internal.Linear.Expr.var.noConfusion
port_proof Int.Internal.Linear.Expr.var.inj
port_definition Int.Internal.Linear.Expr.neg.noConfusion
port_proof Int.Internal.Linear.Expr.neg.inj
port_definition Int.Internal.Linear.Expr.mulL.noConfusion
port_proof Int.Internal.Linear.Expr.mulL.inj
port_definition Int.Internal.Linear.Expr.mulR.noConfusion
port_proof Int.Internal.Linear.Expr.mulR.inj
port_definition Int.Internal.Linear.Poly.noConfusionType
port_definition Int.Internal.Linear.Poly.noConfusion
port_definition Int.Internal.Linear.Poly.num.noConfusion
port_proof Int.Internal.Linear.Poly.num.inj
port_definition Int.Internal.Linear.Poly.add.noConfusion
port_proof Int.Internal.Linear.Poly.add.inj

/- Open original types in the pinned module.

Int.not_le_eq, Int.not_ge_eq, Int.not_lt_eq, Int.not_gt_eq identify negated
integer comparisons with the opposite strict or nonstrict comparison.
IntegerCancellation in OmegaChecks.InitInventory.OrderedAlgebra specializes
these laws to the two signs of Int.NonNeg.

The following constructor laws identify two proposition types. Their implication
forms (inj) above have constructive proofs. The pinned injEq proofs use propext.
Int.Internal.Linear.Expr.num.injEq Int.Internal.Linear.Expr.var.injEq
Int.Internal.Linear.Expr.add.injEq Int.Internal.Linear.Expr.sub.injEq
Int.Internal.Linear.Expr.neg.injEq Int.Internal.Linear.Expr.mulL.injEq
Int.Internal.Linear.Expr.mulR.injEq Int.Internal.Linear.Poly.num.injEq
Int.Internal.Linear.Poly.add.injEq

The pinned reflection rules below use propext. IntegerCancellation records
necessary identities between propositions for each original type.
Int.Internal.Linear.Poly.beq'_eq Int.Internal.Linear.norm_eq
Int.Internal.Linear.norm_eq_var Int.Internal.Linear.norm_eq_var_const
Int.Internal.Linear.norm_eq_coeff Int.Internal.Linear.norm_le_coeff
Int.Internal.Linear.norm_le_coeff_tight Int.Internal.Linear.norm_dvd_gcd
Int.Internal.Linear.dvd_eq_false Int.Internal.Linear.eq_eq_false
Int.Internal.Linear.eq_eq_false_of_divCoeff Int.Internal.Linear.eq_eq_true
Int.Internal.Linear.le_eq_false Int.Internal.Linear.le_eq_true
-/
