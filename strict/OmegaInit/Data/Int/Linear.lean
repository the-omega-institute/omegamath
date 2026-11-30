/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.RArray
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Gcd
import OmegaInit.Data.Bool
import OmegaInit.Data.Int.LemmasAux
import all OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.Data.Int.DivMod.Basic

port_definition Int.Internal.Linear.Var
port_definition Int.Internal.Linear.Context
port_definition Int.Internal.Linear.Var.denote with_native_code
port_inductive Int.Internal.Linear.Expr
port_inductive Int.Internal.Linear.Poly
port_constructor_eliminators Int.Internal.Linear.Expr, Int.Internal.Linear.Poly

port_definition Int.Internal.Linear.hugeFuel with_native_code
port_definition Int.Internal.Linear.Poly.beq'
open Omega.Int.Internal.Linear in
port_structural_code Int.Internal.Linear.Poly.beq' on_arg 1 using
  fun p q => Poly.casesOn (motive := fun _ => Bool) p
    (fun k => Poly.casesOn (motive := fun _ => Bool) q (fun j => Omega.Int.beq' k j) (fun _ _ _ => Bool.false))
    (fun k x tail => Poly.casesOn (motive := fun _ => Bool) q (fun _ => Bool.false)
      (fun j y rest => Bool.and (Omega.Int.beq' k j) (Bool.and (Nat.beq x y) (Poly.beq' tail rest))))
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

port_definition Int.Internal.Linear.Poly.insert._f
port_definition Int.Internal.Linear.Poly.insert
port_structural_code Int.Internal.Linear.Poly.insert on_arg 3
port_definition Int.Internal.Linear.Poly.norm._f
port_definition Int.Internal.Linear.Poly.norm
port_structural_code Int.Internal.Linear.Poly.norm on_arg 1
port_definition Int.Internal.Linear.Poly.combine'.match_1
port_definition Int.Internal.Linear.Poly.combine'.match_3
port_definition Int.Internal.Linear.Poly.combine'._f
port_definition Int.Internal.Linear.Poly.combine'
port_structural_code Int.Internal.Linear.Poly.combine' on_arg 1
port_definition Int.Internal.Linear.Poly.combine with_native_code
port_definition Int.Internal.Linear.Expr.norm with_native_code
port_definition Int.Internal.Linear.norm_eq_cert with_native_code
port_definition Int.Internal.Linear.norm_eq_var_cert with_native_code
port_definition Int.Internal.Linear.norm_eq_var_const_cert with_native_code
port_definition Int.Internal.Linear.instBEqPoly.beq._sparseCasesOn_1
port_definition Int.Internal.Linear.Poly.isUnsatEq.match_1 with_native_code
port_definition Int.Internal.Linear.Poly.isUnsatEq with_native_code
port_definition Int.Internal.Linear.Poly.isValidEq with_native_code
port_definition Int.Internal.Linear.Poly.isUnsatLe with_native_code
port_definition Int.Internal.Linear.Poly.isValidLe with_native_code

port_definition Int.Internal.Linear.cdiv with_native_code
port_definition Int.Internal.Linear.cmod with_native_code
port_definition Int.Internal.Linear.Poly.div._f
port_definition Int.Internal.Linear.Poly.div
port_structural_code Int.Internal.Linear.Poly.div on_arg 2
port_definition Int.Internal.Linear.Poly.divCoeffs._f
port_definition Int.Internal.Linear.Poly.divCoeffs
port_structural_code Int.Internal.Linear.Poly.divCoeffs on_arg 2
port_definition Int.Internal.Linear.Poly.divAll._f
port_definition Int.Internal.Linear.Poly.divAll
port_structural_code Int.Internal.Linear.Poly.divAll on_arg 2
port_definition Int.Internal.Linear.norm_le_coeff_tight_cert with_native_code
port_definition Int.Internal.Linear.unsatEqDivCoeffCert with_native_code

port_alternative_proof Int.Internal.Linear.Poly.denote'_go_eq_denote from OmegaChecks.InitPort.Alternatives.Integer
port_alternative_proof Int.Internal.Linear.Poly.denote'_eq_denote from OmegaChecks.InitPort.Alternatives.Integer
port_alternative_proof Int.Internal.Linear.Poly.mul_k_eq_mul from OmegaChecks.InitPort.Alternatives.Integer
port_proof Int.Internal.Linear.Poly.denote_addConst by_constructive_casts
port_proof Int.Internal.Linear.Poly.brecOn.eq by_constructive_casts
port_proof Int.Internal.Linear.Poly.denote.match_1.congr_eq_1 by_constructive_casts
port_proof Int.Internal.Linear.Poly.denote.match_1.congr_eq_2 by_constructive_casts
port_proof Int.Internal.Linear.Poly.insert.eq_def by_constructive_casts
port_proof Int.Internal.Linear.Poly.insert.induct_unfolding by_constructive_casts
port_proof Int.Internal.Linear.Poly.denote_insert by_constructive_casts
port_proof Int.Internal.Linear.Poly.denote_norm by_constructive_casts
port_proof Int.Internal.Linear.Poly.denote_append by_constructive_casts
port_proof Int.Internal.Linear.Expr.toPoly'.go.induct by_constructive_casts
port_proof Int.Internal.Linear.Expr.denote_toPoly'_go by_constructive_casts
port_proof Int.Internal.Linear.Expr.denote_norm by_constructive_casts

/- Open original types in the pinned module.

Int.not_le_eq, Int.not_ge_eq, Int.not_lt_eq, Int.not_gt_eq identify negated
integer comparisons with the opposite strict or nonstrict comparison.
IntegerCancellation in OmegaChecks.InitInventory.OrderedAlgebra proves that
each law is equivalent to the same pair of identities for Int.NonNeg at
ofNat n and negSucc n. The proof uses the integer sign of the difference,
and shifts by one to interconvert the weak and strict comparisons.

The following constructor laws identify two proposition types. Their implication
forms (inj) above have constructive proofs. The pinned injEq proofs use propext.
Int.Internal.Linear.Expr.num.injEq Int.Internal.Linear.Expr.var.injEq
Int.Internal.Linear.Expr.add.injEq Int.Internal.Linear.Expr.sub.injEq
Int.Internal.Linear.Expr.neg.injEq Int.Internal.Linear.Expr.mulL.injEq
Int.Internal.Linear.Expr.mulR.injEq Int.Internal.Linear.Poly.num.injEq
Int.Internal.Linear.Poly.add.injEq

The pinned reflection rules below use propext. IntegerCancellation records
necessary identities between propositions for each original type. Its eqNormIff
and eqVarIff prove that norm_eq and norm_eq_var are each equivalent to the single
law (a = b) = (a - b = 0) for all integers. Its leNormIff gives the corresponding
law (a ≤ b) = (a - b ≤ 0) for norm_le. The four true/false certificates
eq_eq_true, eq_eq_false, le_eq_true and le_eq_false are each equivalent to
identifying all true, respectively false, integer comparisons of their own
kind with True or False. The reverse implications use certificate soundness
on arbitrary expressions, and literal comparisons give the forward implications.
Int.Internal.Linear.norm_eq_var_const also has the full equality-difference
condition for arbitrary integer literals, proved by IntegerCancellation.eqVarConstIff.
Int.Internal.Linear.Poly.beq'_eq is equivalent to the two equality types
for identical and distinct polynomials given by IntegerCancellation.PolynomialEqualityForms.
IntegerCancellation.polynomialEqualityIff proves both directions.
Int.Internal.Linear.norm_eq_coeff and Int.Internal.Linear.norm_le_coeff each
reduce in both directions to the integer comparison with zero after dividing
the difference of the inputs by an arbitrary exact positive factor.
IntegerCancellation.scaledEqualityIff and scaledOrderIff prove the equivalences.

Int.Internal.Linear.norm_dvd_gcd is equivalent to the proposition identity
(g * a ∣ g * b) = (a ∣ b) for every nonzero integer g. For
Int.Internal.Linear.dvd_eq_false the equivalent condition is
(a ∣ b) = False whenever a does not divide b. IntegerCancellation.dvdGcdIff
and noDvdIff give both directions.

Int.Internal.Linear.norm_le_coeff_tight is equivalent to
(a ≤ b) = (cdiv (a - b) k ≤ 0) for every positive integer k, including
non-exact quotients. IntegerCancellation.tightOrderIff proves both directions.

The same NegativeEquality condition is necessary and sufficient for
Int.Internal.Linear.eq_eq_false_of_divCoeff. IntegerCancellation.divCoeffFalseIff
chooses a divisor strictly greater than the absolute difference of the literals.
Int.Internal.Linear.eq_eq_false Int.Internal.Linear.eq_eq_true
Int.Internal.Linear.le_eq_false Int.Internal.Linear.le_eq_true
-/

port_proof Int.gcd.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
