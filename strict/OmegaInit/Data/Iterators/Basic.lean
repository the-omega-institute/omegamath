/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Id
public import OmegaInit.Data.Option.Basic

port_native_records Std.IterM, Std.Iter
port_inductive Std.IterStep
port_definition Std.Iter.toIterM with_native_code
port_definition Std.IterM.toIter with_native_code
port_proof Std.Iter.toIter_toIterM
port_proof Std.Iter.toIter_comp_toIterM
port_proof Std.Iter.toIterM_toIter
port_proof Std.Iter.toIterM_comp_toIter

port_definition Std.IterStep.successor.match_1 with_native_code
port_definition Std.IterStep.successor with_native_code
port_proof Std.IterStep.successor_yield
port_proof Std.IterStep.successor_skip
port_proof Std.IterStep.successor_done
port_definition Std.IterStep.mapIterator with_native_code
port_proof Std.IterStep.mapIterator_yield
port_proof Std.IterStep.mapIterator_skip
port_proof Std.IterStep.mapIterator_done
port_proof Std.IterStep.mapIterator_mapIterator
port_proof Std.IterStep.mapIterator_id
port_proof Std.IterStep.mapIterator_id'

port_definition Std.PlausibleIterStep
port_definition Std.PlausibleIterStep.yield with_native_code
port_definition Std.PlausibleIterStep.skip with_native_code
port_definition Std.PlausibleIterStep.done with_native_code
port_definition Std.PlausibleIterStep.casesOn.match_1 with_native_code
port_definition Std.PlausibleIterStep.casesOn
port_definition Std.IterM.mk' with_native_code
port_proof Std.IterM.mk_internalState by_reflexivity
port_proof Std.IterM.internalState_mk
port_proof Std.Iter.internalState_toIterM
port_proof Std.Iter.toIterM_mk
port_proof Std.IterM.toIter_mk

/- The composition theorem below equates functions on iterator steps. Its pinned
proof applies function extensionality. The pointwise composition theorem above
is available for every step.

Std.IterStep.mapIterator_comp

The eight constructor injection equations equate propositions. Their pinned
proofs use propositional extensionality. Their original types remain open.

Std.Iter.mk.injEq
Std.IterM.mk.injEq
Std.IterStep.skip.injEq
Std.IterStep.yield.injEq
Std.Iterators.FinitenessRelation.mk.injEq
Std.Iterators.ProductivenessRelation.mk.injEq
Std.IterM.TerminationMeasures.Finite.mk.injEq
Std.IterM.TerminationMeasures.Productive.mk.injEq
-/
