/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Basic

port_native_records Std.Iterators.Types.Take
attribute [unbox] Omega.Std.Iterators.Types.Take

port_definition Std.Iterators.Types.Take.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Take.noConfusionType with_pinned_visibility
port_definition Std.Iterators.Types.Take.noConfusion with_pinned_visibility
port_definition Std.Iterators.Types.Take.mk.noConfusion with_pinned_visibility
port_proof Std.Iterators.Types.Take.mk.inj
port_definition Std.Iterators.Types.Take._sizeOf_1 with_pinned_visibility
port_structural_code Std.Iterators.Types.Take._sizeOf_1 on_arg 8 using
  fun {_ _ _ _} [_] [_] [_] x =>
    Omega.Nat.add (Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) x.countdown) (Omega.Std.IterM._sizeOf_1 x.inner)
port_definition Std.Iterators.Types.Take._sizeOf_inst with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.Take.mk.sizeOf_spec

port_proof Std.IterM.take._proof_1
port_definition Std.IterM.take with_native_code with_pinned_visibility
port_proof Std.IterM.take.eq_1
port_proof Std.IterM.toTake._proof_1
port_definition Std.IterM.toTake with_native_code with_pinned_visibility
port_alternative_proof Std.IterM.take.surjective_of_zero_lt from OmegaChecks.InitPort.Alternatives.IteratorTake

port_alternative_proof Std.Iterators.Types.Take.PlausibleStep._proof_2 from OmegaChecks.InitPort.Alternatives.IteratorTake
port_inductive Std.Iterators.Types.Take.PlausibleStep
port_alternative_proof Std.Iterators.Types.Take.instIterator._proof_4 from OmegaChecks.InitPort.Alternatives.IteratorTake
port_proof Std.Iterators.Types.Take.instIterator._proof_1
port_proof Std.Iterators.Types.Take.instIterator._proof_2
port_definition Std.Iterators.Types.Take.instIterator.match_1 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Take.instIterator with_native_code with_pinned_visibility
attribute [instance] Omega.Std.Iterators.Types.Take.instIterator

port_proof InvImage.eq_1 by_reflexivity exposing_proof
port_proof Std.IterM.finitelyManySkips.congr_simp
port_proof Std.IterM.finitelyManySteps.congr_simp
port_proof Std.Iterators.Types.Take.mk.congr_simp
port_alternative_definition Std.Iterators.Types.Take.Rel from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iterators.Types.Take.rel_of_countdown from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iterators.Types.Take.rel_of_inner from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_alternative_proof Std.Iterators.Types.Take.rel_of_zero_of_inner._proof_2 from OmegaChecks.InitPort.Alternatives.IteratorTake
port_alternative_proof Std.Iterators.Types.Take.rel_of_zero_of_inner from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_proof Std.Iterators.Types.Take.Rel.congr_simp
port_alternative_proof Std.Iterators.Types.Take.instFinite from OmegaChecks.InitPort.Alternatives.IteratorTake
attribute [instance] Omega.Std.Iterators.Types.Take.instFinite
attribute [always_inline, inline] Omega.Std.IterM.take Omega.Std.IterM.toTake Omega.Std.Iterators.Types.Take.instIterator
attribute [simp] Omega.Std.Iterators.Types.Take.mk.sizeOf_spec

/- Take.mk.injEq asks for equality of propositions. Take.mk.inj supplies its forward implication.
Take.Rel.eq_1 selects a branch by deciding finiteness of the inner iterator. The required
decision yields a decision for well-foundedness by OmegaChecks.InitBoundaries.TakeFiniteness.decideRelation.
The no-edge and self-loop cases require opposite answers to the same erased native call
(OmegaChecks.InitBoundaries.TakeFiniteness.oppositeFiniteTags). Even at equal countdowns,
a yield with no possible skip distinguishes the propositions in the two branches
(OmegaChecks.InitBoundaries.TakeFiniteness.distinctBranches). The original theorem remains open.
A total Take.instIteratorLoop agreeing on finite identity-monad inputs implies LPO
by OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromTakeLoop. -/

/- Open constructor proposition equalities at their pinned types.
Std.Iterators.Types.Take.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
