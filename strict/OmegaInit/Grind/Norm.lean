/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.Int.Linear
public import OmegaInit.Data.Rat.Lemmas
public import OmegaInit.Grind.Ring.OfScientific
public import OmegaInit.Data.Int.Pow
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.BitVec.Bootstrap
public import OmegaInit.Omega
import OmegaInit.ByCases

port_proof Lean.Grind.imp_false_eq by_reflexivity
port_proof Nat.lt.eq_1

/- Lean.Grind.iff_eq converts an equivalence P ↔ Q to P = Q, as checked in
InitBoundaries.propextFromGrindIffEq. Specializing Lean.Grind.not_eq_prop at P and ¬P
gives double-negation elimination. Applying it to equality of equivalent propositions
recovers propext, as checked in InitBoundaries.propextFromNotEqProp. -/

/- Open proposition equalities from Init.Grind.Norm. The following original
signatures have proofs from propositional extensionality alone.

Lean.Grind.bool_eq_to_prop, Lean.Grind.eq_false_eq, Lean.Grind.eq_true_eq,
Lean.Grind.exists_and_left, Lean.Grind.exists_and_right, Lean.Grind.exists_const,
Lean.Grind.exists_or, Lean.Grind.exists_prop, Lean.Grind.false_imp_eq,
Lean.Grind.flip_bool_eq, Lean.Grind.forall_and, Lean.Grind.forall_true,
Lean.Grind.imp_self_eq, Lean.Grind.imp_true_eq, Lean.Grind.ite_false_true,
Lean.Grind.ite_true_false, Lean.Grind.not_exists, Lean.Grind.not_false,
Lean.Grind.not_or, Lean.Grind.not_true, Lean.Grind.or_assoc, Lean.Grind.or_swap12,
Lean.Grind.or_swap13 and Lean.Grind.true_imp_eq.

The proofs of the following open signatures also use excluded middle to choose
a disjunct, eliminate double negation or obtain a counterexample to a universal.

Lean.Grind.forall_forall_or, Lean.Grind.forall_imp_eq_or, Lean.Grind.forall_or_forall,
Lean.Grind.imp_eq, Lean.Grind.not_and, Lean.Grind.not_forall, Lean.Grind.not_implies
and Lean.Grind.not_not.

Together these 32 signatures are equivalent to propositional extensionality and
excluded middle. The two signatures ite_true_false and not_not already imply
both principles. The joint equivalence and each field's construction are in
OmegaChecks.InitBoundaries.GrindNormalization.normRulesIff. -/

port_proof Int.lt.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Int.lt_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Int.pow_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Grind.Int.sign_eq._proof_1_1 by_constructive_rules keeping_private_names
port_proof Lean.Grind.Int.sign_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Int.subNatNat_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Nat.lt_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Nat.pow_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.beq_eq_decide_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.bne_eq_decide_not_eq from OmegaChecks.InitPort.Alternatives.GrindOrder by_constructive_rules keeping_private_names
port_proof Lean.Grind.cond_eq_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.natCast_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.natCast_div by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.natCast_id by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.natCast_mod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.natCast_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.natCast_pow by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.not_ite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.smul_int_eq_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.smul_nat_eq_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.zero_sub by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Lean.Grind.forall_or_forall.match_1_1 keeping_private_names
port_private_declaration Lean.Grind.forall_forall_or.match_1_1 keeping_private_names

port_defeq_tags
