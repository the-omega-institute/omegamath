/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
public import OmegaInit.Core

port_proof Classical.exists_true_of_nonempty
port_definition Classical.indefiniteDescription.match_1
port_definition Classical.propDecidable.match_1
port_definition Classical.typeDecidable.match_1

/- An implementation of any of Classical.choose, Exists.choose, Classical.epsilon,
Classical.indefiniteDescription, Classical.strongIndefiniteDescription,
Classical.inhabited_of_nonempty or Classical.inhabited_of_exists would select a
value of an arbitrary nonempty type. In the predicate-based interfaces, take the
predicate to be constantly true. For Classical.typeDecidable, its positive
branch supplies the value and its negative branch contradicts nonemptiness.
The type reductions are checked in OmegaChecks.InitBoundaries.reductions.

Classical.choose_spec, Exists.choose_spec, Classical.epsilon_spec,
Classical.epsilon_spec_aux and Classical.choose.congr_simp refer to those
selectors in their statements. ChoiceOperands.certifyEndpoints checks their
specialized occurrences against the pinned statements.

Classical.propComplete identifies each proposition with True or False.
Applying this classification to two equivalent propositions yields propext,
as proved by OmegaChecks.InitBoundaries.propextFromPropComplete. -/

/- Classical.epsilon_singleton selects from the predicate y = x. Its strict specialization
returns x. The pinned type refers directly to Classical.epsilon, whose full type gives
Classical.choice by applying it to the constantly true predicate. -/

/- The following original types imply excluded middle for an arbitrary proposition.
OmegaChecks.InitBoundaries.ClassicalConsequences.witnesses pairs each name with
its checked reduction.

Classical.and_or_imp
Classical.byCases
Classical.byContradiction
Classical.decidableInhabited
Classical.decidable_of_decidable_not
Classical.em
Classical.exists_or_forall_not
Classical.forall_or_exists_not
Classical.imp_and_neg_imp_iff
Classical.imp_iff_left_iff
Classical.imp_iff_right_iff
Classical.instNonemptyDecidable
Classical.not_exists_not
Classical.not_forall
Classical.not_forall_not
Classical.not_iff
Classical.not_imp
Classical.not_imp_iff_and_not
Classical.not_not
Classical.or_iff_not_imp_left
Classical.or_iff_not_imp_right

Classical.not_and_iff_not_or_not is equivalent to weak excluded middle.
ClassicalConsequences.weakMiddleOfDeMorgan and deMorganOfWeakMiddle verify
the two implications. -/

/- Classical.axiomOfChoice and Classical.skolem are equivalent at identical universe
parameters. For Type-valued fibers they are also equivalent to Pi.instNonempty.
Their conclusions place the selected function inside Exists or Nonempty. In the
specialization to Prop-valued fibers all three have zero-axiom terms, checked in
OmegaChecks.InitBoundaries.PropositionalChoice. Choice for arbitrary fibers is open. -/

/- Classical.propDecidable at True and at False must return opposite tags, as
proved by ClassicalConsequences.oppositeDecisionTags. The pinned compiler
erases both arguments to the same value when a client calls the selector.
This rules out a uniform pure executable selector with this calling convention.
The official declaration is noncomputable. Its logical type remains open. -/

/- Classical.typeDecidableEq must return different Boolean tags for True = True
and True = False. ClassicalConsequences.oppositeEqualityTags proves this from the
original type. The compiled equality client passes the same erased operands in
both cases, ruling out a pure executable implementation. On Boolean streams,
comparison with zero also decides halting on each fixed input. Both implications
are proved by Collector.differentFromZeroStream_iff and the computability
boundary by Collector.not_computable_stream_equality in InitInventory.CollectorHalting.
The logical type remains open. -/

/- Open: the right sides of Classical.ite_not and Classical.dite_not both use
Bool.rec with motive (fun b => b.Reflects p → α) and a final argument of type
(!decide (¬p)).Reflects p. Supplying that reflection for every p and every
decision of its negation is equivalent to double-negation elimination
(ClassicalDecisionEquations.reflectionIffDoubleNegation). -/

namespace Omega.Classical

/-- The transferred decision computes the opposite Boolean tag. The official low-priority
`simp` rule rewrites `decide (¬p)` to `!decide p` using a classical decision for `p`.
That decision is unavailable here. Registering the projected right side as a rewrite
would reintroduce the left side inside its double negation. The strict rule is open. -/
public protected theorem decide_not (p : Prop) [Decidable (Not p)] :
    Eq (Decidable.decide (p := Not p)) (Bool.not (Bool.not (Decidable.decide (p := Not p)))) :=
  Bool.casesOn (motive := fun b => Eq b (Bool.not (Bool.not b)))
    (Decidable.decide (p := Not p)) Omega.rfl Omega.rfl

end Omega.Classical
