/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
import all OmegaInit.Data.Iterators.Combinators.Monadic.FlatMap
import OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap

port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerDone_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerDone_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerSkip_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerSkip_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerYield_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.innerYield_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerDone_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerDone_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerSkip_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerSkip_flatMapM
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMap
port_proof Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM
port_proof Std.IterM.flatMap.eq_1 by_reflexivity
port_proof Std.IterM.flatMapM.eq_1 by_reflexivity
port_definition Std.IterM.step_flatMapAfterM.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.step_flatMapAfterM.match_3 with_native_code with_pinned_visibility

/- The effectful step equations need proofs that translate the laws for arbitrary
monads and attachments into the strict kernel.
Std.IterM.step_flatMapAfterM
Std.IterM.step_flatMapM
Std.IterM.step_flatMapAfter
Std.IterM.step_flatMap
-/

/- The finite collection identities refer to the unrestricted collector at the
public type. The following equations remain open at that type.
Std.IterM.toList_flatMapAfterM
Std.IterM.toList_flatMapM
Std.IterM.toList_flatMapAfter
Std.IterM.toList_flatMap
Std.IterM.toArray_flatMapAfterM
Std.IterM.toArray_flatMapM
Std.IterM.toArray_flatMapAfter
Std.IterM.toArray_flatMap
-/
