/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.RArray
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Prelude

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
