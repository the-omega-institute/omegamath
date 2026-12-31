/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Data.Nat.Bitwise.Lemmas
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Total
public import OmegaInit.Data.Iterators.Internal.LawfulMonadLiftFunction
public import OmegaInit.WFExtrinsicFix

port_definition Std.IteratorLoop.rel
port_definition Std.IteratorLoop.WellFounded
port_proof Std.IteratorLoop.WellFounded.eq_1 by_reflexivity exposing_proof with_pinned_visibility
attribute [backward_defeq] Omega.Std.IteratorLoop.WellFounded.eq_1
port_native_records Std.IteratorLoop, Std.IteratorLoop.WithWF
port_definition Std.IteratorLoop.WithWF.noConfusionType with_pinned_visibility
port_definition Std.IteratorLoop.WithWF.noConfusion with_pinned_visibility
port_definition Std.IteratorLoop.WithWF.mk.noConfusion with_pinned_visibility
port_proof Std.IteratorLoop.WithWF.mk.inj
port_proof Std.IteratorLoop.WithWF.instWellFoundedRelation._proof_1
port_definition Std.IteratorLoop.WithWF.instWellFoundedRelation with_native_code
attribute [instance] Omega.Std.IteratorLoop.WithWF.instWellFoundedRelation
port_definition Std.IteratorLoop.wellFounded_of_productive._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Std.IteratorLoop.wellFounded_of_productive.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Std.IteratorLoop.wellFounded_of_productive from OmegaChecks.InitPort.Alternatives.Collect.Steps by_constructive_rules keeping_private_names
port_proof Std.IteratorLoop.wellFounded_of_finite
port_definition Std.IteratorLoop.finiteForIn' with_native_code

port_definition Std.IterM.instForIn' with_native_code
port_definition Std.IterM.instForInOfIteratorLoop with_native_code
attribute [instance] Omega.Std.IterM.instForInOfIteratorLoop
port_definition Std.IterM.Total.instForIn' with_native_code with_pinned_visibility
port_definition Std.instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite with_native_code with_pinned_visibility
attribute [instance] Omega.Std.instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite
port_definition Std.IterM.fold with_native_code
port_definition Std.IterM.length with_native_code
port_private_declaration Std.IterM.isEmpty._proof_1
port_definition Std.IterM.isEmpty with_native_code
port_private_declaration Std.IterM.first?._proof_1
port_definition Std.IterM.first? with_native_code

port_definition Std.IterM.DefaultConsumers.forIn'.match_1 with_native_code
port_definition Std.IterM.DefaultConsumers.forIn'.match_3 with_native_code

port_alternative_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_1 from OmegaChecks.InitPort.Alternatives.Collect.Steps
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_2
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_3
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_4
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_5
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_6
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_7
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_8
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary._proof_9
port_definition Std.IterM.DefaultConsumers.forIn'.wf._unary with_native_code
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary.eq_def by_pointwise_recursion with_pinned_visibility
port_definition Std.IterM.DefaultConsumers.forIn'.wf with_native_code
port_proof Std.IterM.DefaultConsumers.forIn'.wf._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf.eq_def by_constructive_rules keeping_private_names with_pinned_visibility

/- Std.IterM.DefaultConsumers.forIn' uses WellFounded.extrinsicFix₃ on the loop
relation. Std.IteratorLoop.defaultImplementation uses that operation for every
iterator, without a termination witness. A total implementation agreeing with
the pinned operations on finite identity-monad iterators decides whether an
arbitrary Boolean stream ever returns true. The reductions are
limitedOmniscienceFromDefaultForIn and limitedOmniscienceFromDefaultLoop in
OmegaChecks.InitBoundaries.Collector. The pinned .wf operation accepts an
explicit well-foundedness proof. -/

/- The callback in Std.LawfulIteratorLoop.lawful carries a proof of well-foundedness.
The strict constructor, projection and recursors evaluate that occurrence of the default loop
using Std.IterM.DefaultConsumers.forIn'.wf. The unrestricted default instance remains open. -/

/- Std.IteratorLoop.WithWF.mk.injEq equates propositions through Eq.propIntro.
The private helper below uses eq_false. The public theorem uses a direct
subrelation of productive skip steps.

_private.Init.Data.Iterators.Consumers.Monadic.Loop.0.Std.IteratorLoop.wellFounded_of_productive._simp_1_2

Std.IterM.DefaultConsumers.forIn'.wf._unsafe_rec is Lean's partial compiler
worker. The strict .wf code executes the checked WellFounded.fix unfolding. -/

port_definition Std.IterM.foldM with_native_code with_pinned_visibility
port_definition Std.IterM.drain with_native_code with_pinned_visibility
port_definition Std.IterM.anyM with_native_code with_pinned_visibility
port_definition Std.IterM.any with_native_code with_pinned_visibility
port_definition Std.IterM.allM with_native_code with_pinned_visibility
port_definition Std.IterM.all with_native_code with_pinned_visibility
port_definition Std.IterM.findSomeM? with_native_code with_pinned_visibility
port_definition Std.IterM.findSome? with_native_code with_pinned_visibility
port_definition Std.IterM.findM? with_native_code with_pinned_visibility
port_definition Std.IterM.find? with_native_code with_pinned_visibility

namespace Omega.Std.IterM.DefaultConsumers
private def forInWithWF.{w,w',x,x'} := @forIn'.wf.{w,w',x,x'}

/-- The default loop at a call whose relation is well-founded. -/
@[expose] public def _forInWithWF.{w,w',x,x'} := @forIn'.wf.{w,w',x,x'}
end Omega.Std.IterM.DefaultConsumers

port_proof Std.IteratorLoop.defaultImplementation._proof_1 by_constructive_rules
port_prop_record Std.LawfulIteratorLoop

port_definition Std.IterM.instForMOfIteratorLoop with_native_code with_pinned_visibility
attribute [instance] Omega.Std.IterM.instForMOfIteratorLoop

namespace Omega.Std.IteratorLoop
/-- The default traversal with a termination witness for this iterator. -/
@[expose, instance_reducible] public def _finiteDefaultImplementation.{w,w',x,x'}
    {β α : Type w} {m : Type w → Type w'} {n : Type x → Type x'}
    [Monad n] [Iterator α m β] [Iterators.Finite α m] : IteratorLoop α m n where
  forIn liftStep acc p it init :=
    IterM.DefaultConsumers.forIn'.wf liftStep acc p wellFounded_of_finite it init _ (fun _ h => h)
end Omega.Std.IteratorLoop

port_finite_proof Std.instLawfulIteratorLoopDefaultImplementation from OmegaChecks.InitPort.Alternatives.FiniteLoop
