/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.PostconditionMonad
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.PropLemmas

/- Open loop instances with the pinned finite-iterator behavior.
`Std.Iterators.Types.Map.instIteratorLoop` must agree with the identity-monad loop
for mapping the identity. `Std.Iterators.Types.FilterMap.instIteratorLoop` must
agree with the loop for filtering with `some`. In each case, a total implementation
with that agreement on every finite iterator decides whether any term of an
arbitrary Boolean sequence is true. The reductions are `limitedOmniscienceFromMapLoop`
and `limitedOmniscienceFromFilterMapLoop` in `OmegaChecks.InitBoundaries.Collector`. -/

port_native_records Std.Iterators.Types.FilterMap
port_definition Std.Iterators.Types.FilterMap.noConfusionType with_pinned_visibility
port_definition Std.Iterators.Types.FilterMap.noConfusion with_pinned_visibility
port_definition Std.Iterators.Types.FilterMap.mk.noConfusion with_pinned_visibility
port_proof Std.Iterators.Types.FilterMap.mk.inj
port_definition Std.Iterators.Types.Map with_native_code with_pinned_visibility
port_definition Std.IterM.InternalCombinators.filterMap with_native_code with_pinned_visibility
port_definition Std.IterM.InternalCombinators.map with_native_code with_pinned_visibility
port_definition Std.IterM.filterMapWithPostcondition with_native_code with_pinned_visibility
port_definition Std.IterM.mapWithPostcondition with_native_code with_pinned_visibility
port_definition Std.IterM.filterWithPostcondition with_native_code with_pinned_visibility
port_definition Std.IterM.filterMapM with_native_code with_pinned_visibility
port_definition Std.IterM.mapM with_native_code with_pinned_visibility
port_definition Std.IterM.filterM with_native_code with_pinned_visibility
port_definition Std.IterM.filterMap with_native_code with_pinned_visibility
port_definition Std.IterM.map with_native_code with_pinned_visibility
port_definition Std.IterM.filter with_native_code with_pinned_visibility

port_inductive Std.Iterators.Types.FilterMap.PlausibleStep
port_definition Std.Iterators.Types.FilterMap.instIterator.match_3 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.FilterMap.instIterator.match_1 with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.FilterMap.instIterator._proof_5
port_proof Std.Iterators.Types.FilterMap.instIterator._proof_6
port_proof Std.Iterators.Types.FilterMap.instIterator._proof_7
port_definition Std.Iterators.Types.FilterMap.instIterator with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Map.instIterator._aux_1 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Map.instIterator._aux_3 with_native_code with_pinned_visibility
port_definition Std.Iterators.Types.Map.instIterator with_native_code with_pinned_visibility
port_proof Std.Iterators.Types.Map.instIterator_eq_filterMapInstIterator by_reflexivity with_pinned_visibility

port_private_declaration Std.Iterators.Types.FilterMap.instFinitenessRelation._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Std.Iterators.Types.FilterMap.instFinitenessRelation._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Std.Iterators.Types.FilterMap.instFinitenessRelation keeping_private_names
port_proof Std.Iterators.Types.FilterMap.instFinite by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.Iterators.Types.Map.instFinite by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Std.Iterators.Types.Map.instProductivenessRelation._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Std.Iterators.Types.Map.instProductivenessRelation._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Std.Iterators.Types.Map.instProductivenessRelation keeping_private_names
port_proof Std.Iterators.Types.Map.instProductive by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.Std.Iterators.Types.FilterMap.instIterator Omega.Std.Iterators.Types.Map.instIterator
attribute [instance] Omega.Std.Iterators.Types.FilterMap.instFinite Omega.Std.Iterators.Types.Map.instFinite
attribute [instance] Omega.Std.Iterators.Types.Map.instProductive

namespace Omega.Std.Iterators.Types
/-- Traverse a mapped finite iterator using its termination witness. -/
public instance (priority := 100) Map._finiteIteratorLoop
    {α β γ : Type w} {m : Type w → Type w'} {n : Type w → Type w''}
    {o : Type x → Type x'} [Monad n] [Monad o] [Iterator α m β]
    {lift : ⦃δ : Type w⦄ → m δ → n δ} {f : β → PostconditionT n γ}
    [Finite (Map α m n lift f) n] : IteratorLoop (Map α m n lift f) n o :=
  let loop {σ δ : Type w} [Iterator σ n δ] [Finite σ n] : IteratorLoop σ n o := {
    forIn := fun liftStep acc p it init =>
      IterM.DefaultConsumers.forIn'.wf liftStep acc p IteratorLoop.wellFounded_of_finite
        it init _ (fun _ h => h) }
  loop
end Omega.Std.Iterators.Types

namespace Omega.Std.Iterators.Types
/-- Traverse a finite FilterMap iterator with its termination witness. -/
public instance (priority := 100) FilterMap._finiteIteratorLoop.{w,w',w'',x,x'}
    {α β γ : Type w} {m : Type w → Type w'} {n : Type w → Type w''}
    {o : Type x → Type x'} [Monad n] [Monad o] [Iterator α m β]
    {lift : ⦃δ : Type w⦄ → m δ → n δ} {f : β → PostconditionT n (Option γ)}
    [Finite (FilterMap α m n lift f) n] : IteratorLoop (FilterMap α m n lift f) n o :=
  let loop {σ δ : Type _} {m : Type _ → Type _} {n : Type _ → Type _}
      [Iterator σ m δ] [Finite σ m] [Monad n] : IteratorLoop σ m n := {
    forIn := fun liftStep acc p it init =>
      IterM.DefaultConsumers.forIn'.wf liftStep acc p IteratorLoop.wellFounded_of_finite
        it init _ (fun _ h => h) }
  loop
end Omega.Std.Iterators.Types

/- Open constructor proposition equalities at their pinned types.
Std.Iterators.Types.FilterMap.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
