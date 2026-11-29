/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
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
