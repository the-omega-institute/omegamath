/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Basic
public import OmegaInit.WFExtrinsicFix

port_definition Std.IteratorLoop.rel
port_definition Std.IteratorLoop.WellFounded
port_native_records Std.IteratorLoop, Std.IteratorLoop.WithWF
port_proof Std.IteratorLoop.WithWF.instWellFoundedRelation._proof_1
port_definition Std.IteratorLoop.WithWF.instWellFoundedRelation with_native_code
attribute [instance] Omega.Std.IteratorLoop.WithWF.instWellFoundedRelation
port_proof Std.IteratorLoop.wellFounded_of_finite
port_definition Std.IteratorLoop.finiteForIn' with_native_code

port_definition Std.IterM.instForIn' with_native_code
port_definition Std.IterM.instForInOfIteratorLoop with_native_code
attribute [instance] Omega.Std.IterM.instForInOfIteratorLoop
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

/- Std.IterM.DefaultConsumers.forIn' uses WellFounded.extrinsicFix₃ on the loop
relation. Std.IteratorLoop.defaultImplementation uses that operation for every
iterator, without a termination witness. A total implementation agreeing with
the pinned operations on finite identity-monad iterators decides whether an
arbitrary Boolean stream ever returns true. The reductions are
limitedOmniscienceFromDefaultForIn and limitedOmniscienceFromDefaultLoop in
OmegaChecks.InitBoundaries.Collector. The pinned .wf operation accepts an
explicit well-foundedness proof. -/

/- Std.LawfulIteratorLoop.mk, .lawful, .rec, .recOn and .casesOn refer to
Std.IteratorLoop.defaultImplementation in their pinned types. The same operand
is the loop instance in Std.instLawfulIteratorLoopDefaultImplementation.
An unrestricted replacement satisfying the pinned law on finite identity-monad
iterators would decide whether an arbitrary Boolean stream ever returns true
(OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromLawfulLoop). -/

/- Std.IteratorLoop.WithWF.mk.injEq equates propositions through Eq.propIntro.
The private helper below uses eq_false. Its public wellFounded_of_productive
theorem has a constructive proof in OmegaChecks.InitPort.Alternatives.Collect.Steps.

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
