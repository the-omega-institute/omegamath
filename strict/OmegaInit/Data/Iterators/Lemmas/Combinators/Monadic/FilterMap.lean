/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.List.Control
import all OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
import all OmegaInit.Data.Iterators.Basic
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import OmegaInit.Data.Array.Monadic
import OmegaInit.Data.Bool
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Loop
import all OmegaInit.Data.Iterators.Lemmas.Monadic.Basic
public import OmegaInit.Control.MonadAttach
public import OmegaInit.Data.Option.Basic

port_definition Std.IterM.step_filterMap.match_1 with_native_code
port_definition Std.IterM.step_filterMapM.match_1 with_native_code
port_definition Std.IterM.step_filterM.match_1 with_native_code
port_definition Std.IterM.forIn_filterMapWithPostcondition.match_1 with_native_code
port_definition Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition.match_1 with_native_code

port_definition Std.IterM.step_filterMapWithPostcondition.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.step_filterMapWithPostcondition.match_3 with_native_code with_pinned_visibility
port_proof Std.IterM.step_filterMapWithPostcondition._proof_5 by_constructive_rules with_pinned_visibility
port_proof Std.IterM.step_filterMapWithPostcondition by_reflexivity
port_proof Std.IterM.step_filterMapM by_reflexivity

namespace Omega
open _root_.Omega.Std _root_.Omega.Std.Iterators
universe u v w

public theorem Std.IterM.toList_mapWithPostcondition_eq_toList_filterMapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → PostconditionT n γ} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toList (IterM.Total.mk (it.mapWithPostcondition f)))
      (IterM.Total.toList (IterM.Total.mk (it.filterMapWithPostcondition (fun b => PostconditionT.map Option.some (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toList_filterMapM_eq_toList_filterMapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [MonadAttach n] [LawfulMonad n] [WeaklyLawfulMonadAttach n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → n (Option γ)} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toList (IterM.Total.mk (it.filterMapM f)))
      (IterM.Total.toList (IterM.Total.mk (it.filterMapWithPostcondition (fun b => PostconditionT.attachLift (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toList_mapM_eq_toList_mapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [MonadAttach n] [LawfulMonad n] [WeaklyLawfulMonadAttach n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → n γ} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toList (IterM.Total.mk (it.mapM f)))
      (IterM.Total.toList (IterM.Total.mk (it.mapWithPostcondition (fun b => PostconditionT.attachLift (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toListRev_mapWithPostcondition_eq_toListRev_filterMapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → PostconditionT n γ} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toListRev (IterM.Total.mk (it.mapWithPostcondition f)))
      (IterM.Total.toListRev (IterM.Total.mk (it.filterMapWithPostcondition (fun b => PostconditionT.map Option.some (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toListRev_filterMapM_eq_toListRev_filterMapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [MonadAttach n] [LawfulMonad n] [WeaklyLawfulMonadAttach n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → n (Option γ)} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toListRev (IterM.Total.mk (it.filterMapM f)))
      (IterM.Total.toListRev (IterM.Total.mk (it.filterMapWithPostcondition (fun b => PostconditionT.attachLift (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toListRev_mapM_eq_toListRev_mapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [MonadAttach n] [LawfulMonad n] [WeaklyLawfulMonadAttach n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → n γ} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toListRev (IterM.Total.mk (it.mapM f)))
      (IterM.Total.toListRev (IterM.Total.mk (it.mapWithPostcondition (fun b => PostconditionT.attachLift (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toArray_mapWithPostcondition_eq_toArray_filterMapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → PostconditionT n γ} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toArray (IterM.Total.mk (it.mapWithPostcondition f)))
      (IterM.Total.toArray (IterM.Total.mk (it.filterMapWithPostcondition (fun b => PostconditionT.map Option.some (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toArray_filterMapM_eq_toArray_filterMapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [MonadAttach n] [LawfulMonad n] [WeaklyLawfulMonadAttach n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → n (Option γ)} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toArray (IterM.Total.mk (it.filterMapM f)))
      (IterM.Total.toArray (IterM.Total.mk (it.filterMapWithPostcondition (fun b => PostconditionT.attachLift (f b))))) :=
  Eq.refl _

public theorem Std.IterM.toArray_mapM_eq_toArray_mapWithPostcondition
    {α β γ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Monad m] [LawfulMonad m] [Monad n] [MonadAttach n] [LawfulMonad n] [WeaklyLawfulMonadAttach n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] [Iterator α m β] [Finite α m]
    {f : β → n γ} {it : IterM (α := α) m β} :
    Eq (IterM.Total.toArray (IterM.Total.mk (it.mapM f)))
      (IterM.Total.toArray (IterM.Total.mk (it.mapWithPostcondition (fun b => PostconditionT.attachLift (f b))))) :=
  Eq.refl _

end Omega

/- Every list, reverse-list and array collector equation in this module admits the
same empty-result model. FilterMapEquations checks their complete statements and
each model's disagreement with the official result on a singleton. The 61 open
collector equations below still require faithful behavior on finite iterators. -/

/- The official public types refer to the unrestricted Std.IterM.toArray.
The premise supplies a finite iterator. The stated interaction with the
combinator still needs a proof at a type accepted by both public kernels.
Std.IterM.toArray_filter
Std.IterM.toArray_filterMap
Std.IterM.toArray_filterMapM
Std.IterM.toArray_filterMapM_filterMapM
Std.IterM.toArray_filterMapM_filterMapWithPostcondition
Std.IterM.toArray_filterMapM_map
Std.IterM.toArray_filterMapM_mapM
Std.IterM.toArray_filterMapWithPostcondition
Std.IterM.toArray_filterMapWithPostcondition_filterMapWithPostcondition
Std.IterM.toArray_map
Std.IterM.toArray_mapM
Std.IterM.toArray_mapM_eq_toArray_filterMapM
Std.IterM.toArray_mapM_filterMapM
Std.IterM.toArray_mapM_map
Std.IterM.toArray_mapM_mapM
Std.IterM.toArray_mapWithPostcondition
Std.IterM.toArray_mapWithPostcondition_mapWithPostcondition
Std.IterM.toArray_map_eq_toArray_filterMapM
Std.IterM.toArray_map_eq_toArray_mapM
Std.IterM.toArray_map_mapM
-/

/- The official public types refer to the unrestricted Std.IterM.toList.
The premise supplies a finite iterator. The stated interaction with the
combinator still needs a proof at a type accepted by both public kernels.
Std.IterM.toList_filter
Std.IterM.toList_filterMap
Std.IterM.toList_filterMapM
Std.IterM.toList_filterMapM_filterMapM
Std.IterM.toList_filterMapM_filterMapWithPostcondition
Std.IterM.toList_filterMapM_map
Std.IterM.toList_filterMapM_mapM
Std.IterM.toList_filterMapWithPostcondition
Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition
Std.IterM.toList_map
Std.IterM.toList_mapM
Std.IterM.toList_mapM_eq_toList_filterMapM
Std.IterM.toList_mapM_filterMapM
Std.IterM.toList_mapM_map
Std.IterM.toList_mapM_mapM
Std.IterM.toList_mapWithPostcondition
Std.IterM.toList_mapWithPostcondition_mapWithPostcondition
Std.IterM.toList_map_eq_toList_filterMapM
Std.IterM.toList_map_eq_toList_mapM
Std.IterM.toList_map_mapM
Std.IterM.InternalConsumers.toList_filterMap
-/

/- The official public types refer to the unrestricted Std.IterM.toList and
Std.IterM.toListRev.
The premise supplies a finite iterator. The stated interaction with the
combinator still needs a proof at a type accepted by both public kernels.
Std.IterM.toListRev_filterMapM
Std.IterM.toListRev_filterMapWithPostcondition
Std.IterM.toListRev_mapM
Std.IterM.toListRev_mapWithPostcondition
-/

/- The official public types refer to the unrestricted Std.IterM.toListRev.
The premise supplies a finite iterator. The stated interaction with the
combinator still needs a proof at a type accepted by both public kernels.
Std.IterM.toListRev_filter
Std.IterM.toListRev_filterMap
Std.IterM.toListRev_filterMapM_filterMapM
Std.IterM.toListRev_filterMapM_filterMapWithPostcondition
Std.IterM.toListRev_filterMapM_map
Std.IterM.toListRev_filterMapM_mapM
Std.IterM.toListRev_filterMapWithPostcondition_filterMapWithPostcondition
Std.IterM.toListRev_map
Std.IterM.toListRev_mapM_eq_toListRev_filterMapM
Std.IterM.toListRev_mapM_filterMapM
Std.IterM.toListRev_mapM_map
Std.IterM.toListRev_mapM_mapM
Std.IterM.toListRev_mapWithPostcondition_mapWithPostcondition
Std.IterM.toListRev_map_eq_toListRev_filterMapM
Std.IterM.toListRev_map_eq_toListRev_mapM
Std.IterM.toListRev_map_mapM
-/

/- On the identity monad, each fold, foldM and forIn equation below gives a
count of the input by keeping every output and incrementing an accumulator.
The same run works for each map equation and the length/count aliases.
OmegaChecks.InitBoundaries.Collector.FilterMapEquations checks these runs
against each official equation with the specified unrestricted loop replaced.
not_computable_filter_map_count proves the resulting number is not a total
computable observation of bounded evaluations at any fixed program input.
For any/all and anyM/allM with pure mapping or filtering, the iterator that
emits the first successful bounded-simulation index supplies a Boolean
observation instead. not_computable_filter_map_bit excludes a total
computable observer distinguishing programs returning zero from those
returning one, even at a fixed input.
For mapM, filterM and filterMapM combined with any, anyM, all or allM, both
sides instead invoke a replacement loop. FilterMapEquations verifies all
twelve equations for the loop returning the initial accumulator, alongside
its disagreement with the official any test on a singleton. These equations
alone allow this behavior. The official loop still requires finite agreement. -/

/- The official public types refer to Std.Iterators.Types.FilterMap.instIteratorLoop.
The default loop used here must also run on potentially infinite iterators.
Collector.limitedOmniscienceFromFilterMapLoop gives limited omniscience from its specified
finite-input behavior. A public original-type reformulation for these finite
consumers remains open.
Std.IterM.allM_filter
Std.IterM.allM_filterMap
Std.IterM.all_filterMap
Std.IterM.anyM_filter
Std.IterM.anyM_filterMap
Std.IterM.any_filterMap
Std.IterM.foldM_filter
Std.IterM.foldM_filterM
Std.IterM.foldM_filterMap
Std.IterM.foldM_filterMapM
Std.IterM.foldM_filterMapWithPostcondition
Std.IterM.foldM_filterWithPostcondition
Std.IterM.fold_filter
Std.IterM.fold_filterM
Std.IterM.fold_filterMap
Std.IterM.fold_filterMapM
Std.IterM.fold_filterMapWithPostcondition
Std.IterM.fold_filterWithPostcondition
Std.IterM.forIn_filter
Std.IterM.forIn_filterM
Std.IterM.forIn_filterMap
Std.IterM.forIn_filterMapM
Std.IterM.forIn_filterMapWithPostcondition
Std.IterM.forIn_filterWithPostcondition
-/

/- The official public types refer to Std.Iterators.Types.FilterMap.instIteratorLoop and
Std.Iterators.Types.Map.instIteratorLoop.
The default loop used here must also run on potentially infinite iterators.
Collector.limitedOmniscienceFromFilterMapLoop and
Collector.limitedOmniscienceFromMapLoop give limited omniscience from its specified
finite-input behavior. A public original-type reformulation for these finite
consumers remains open.
Std.IterM.allM_filterM
Std.IterM.allM_filterMapM
Std.IterM.all_filterM
Std.IterM.all_filterMapM
Std.IterM.anyM_filterM
Std.IterM.anyM_filterMapM
Std.IterM.any_filterM
Std.IterM.any_filterMapM
-/

/- The official public types refer to Std.Iterators.Types.Map.instIteratorLoop.
The default loop used here must also run on potentially infinite iterators.
Collector.limitedOmniscienceFromMapLoop gives limited omniscience from its specified
finite-input behavior. A public original-type reformulation for these finite
consumers remains open.
Std.IterM.allM_map
Std.IterM.allM_mapM
Std.IterM.all_map
Std.IterM.all_mapM
Std.IterM.anyM_map
Std.IterM.anyM_mapM
Std.IterM.any_map
Std.IterM.any_mapM
Std.IterM.count_map
Std.IterM.foldM_map
Std.IterM.foldM_mapM
Std.IterM.foldM_mapWithPostcondition
Std.IterM.fold_map
Std.IterM.fold_mapM
Std.IterM.fold_mapWithPostcondition
Std.IterM.forIn_map
Std.IterM.forIn_mapM
Std.IterM.forIn_mapWithPostcondition
Std.IterM.length_map
-/

/- The original statement implies function extensionality at the universes of the
specialization in OmegaChecks.InitBoundaries.IteratorStepLift.funextOfFilter.
Std.IterM.step_filterWithPostcondition
-/

/- The original statement implies function extensionality at the universes of the
specialization in OmegaChecks.InitBoundaries.IteratorStepLift.funextOfFilterM.
Std.IterM.step_filterM
-/

/- The original statement implies function extensionality at the universes of the
specialization in OmegaChecks.InitBoundaries.IteratorStepLift.funextOfMap.
Std.IterM.step_mapWithPostcondition
-/

/- The original statement implies function extensionality at the universes of the
specialization in OmegaChecks.InitBoundaries.IteratorStepLift.funextOfMapM.
Std.IterM.step_mapM
-/

/- Each equation has a zero-axiom proof when binding the actual source step
preserves pointwise equality of continuations. IteratorStepLift proves this
condition for every pure action of a lawful monad, every Option and Except action,
and compositions built from such actions by bind, OptionT or ExceptT. The witnesses in OmegaChecks.InitBoundaries.IteratorStepLift are
stepFilterOfBindCongruentAt, stepFilterMapOfBindCongruentAt and
stepMapOfBindCongruentAt. The unrestricted statements remain open.
Std.IterM.step_filter
Std.IterM.step_filterMap
Std.IterM.step_map
-/


port_definition Std.IterM.foldM_filterMapWithPostcondition._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Std.IterM.foldM_filterMapWithPostcondition.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.step_filterWithPostcondition.match_1 with_native_code with_pinned_visibility
port_private_declaration List.filterMap.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration List.filterMap.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration List.filterMap.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration List.filterMapM_cons.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration List.filterMapM_cons.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration List.filterMapM_cons.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.Internal.optionPelim'._proof_1
port_private_finite_proof Std.Internal.optionPelim'._proof_2
port_private_declaration Std.Internal.optionPelim'.match_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.Internal.optionPelim'.match_1.eq_1 by_reflexivity
port_private_declaration Std.Internal.optionPelim'.match_1.eq_2 by_reflexivity
port_private_declaration Std.Internal.optionPelim'.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.foldM_filterMapWithPostcondition.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.forIn'_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.forIn'_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.forIn'_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.forIn_filterMapWithPostcondition.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.forIn_filterMapWithPostcondition.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.forIn_filterMapWithPostcondition.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.forIn_filterMapWithPostcondition.match_1_7 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.length_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.length_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.length_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.length_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterM.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterM.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterM.match_1_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_filterMap.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMap.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMap.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterMapM.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapM.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterMapM.match_1_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_1_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterMapWithPostcondition.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterWithPostcondition.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterWithPostcondition.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.step_filterWithPostcondition.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_declaration Std.IterM.step_filterWithPostcondition.match_1_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_mapM.match_1_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.step_mapWithPostcondition.match_1_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.eq_3 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.toArray_filter._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMap._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapM_filterMapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapM_filterMapWithPostcondition._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapM_map._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapM_mapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapWithPostcondition._simp_1_1
port_private_finite_proof Std.IterM.toArray_filterMapWithPostcondition_filterMapWithPostcondition._simp_1_1
port_private_finite_proof Std.IterM.toArray_map._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapM_eq_toArray_filterMapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapM_filterMapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapM_map._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapM_mapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapWithPostcondition._simp_1_1
port_private_finite_proof Std.IterM.toArray_mapWithPostcondition_mapWithPostcondition._simp_1_1
port_private_finite_proof Std.IterM.toArray_map_eq_toArray_filterMapM._simp_1_1
port_private_finite_proof Std.IterM.toArray_map_eq_toArray_mapM._simp_1_1
port_private_finite_proof Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'._simp_1_5
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'.match_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'.match_1.eq_1 by_reflexivity
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'.match_1.eq_2 by_reflexivity
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.toList_map_eq_toList_mapM._simp_1_3
port_private_declaration Std.Iterators.Types.FilterMap.instIterator.match_1.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.FilterMap.instIterator.match_1.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Iterators.Types.FilterMap.instIterator.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_proof Std.IterM.InternalCombinators.filterMap.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.InternalCombinators.map.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.filter.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.filterM.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.filterMap.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.filterMapM.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.filterMapWithPostcondition.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.filterWithPostcondition.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.map.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.mapM.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.mapWithPostcondition.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.step.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_proof Std.IterM.step_filter._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.step_filter._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.step_filterWithPostcondition._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.step_filterWithPostcondition._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.IterM.step_filterWithPostcondition._proof_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.PlausibleIterStep.yield.congr_simp by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility

port_private_declaration Std.Internal.optionPelim' by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.Internal.subtypeCasesOn' by_constructive_rules keeping_private_names with_native_code
port_private_declaration Std.Internal.optionPelim'.eq_1 by_reflexivity exposing_proof
port_private_declaration Std.Internal.optionPelim'.eq_2 by_reflexivity exposing_proof
port_private_declaration Std.Internal.subtypeCasesOn'.eq_1 by_reflexivity exposing_proof

port_private_declaration Std.IterM.foldM_filterMapWithPostcondition.match_1.splitter._sparseCasesOn_2 by_sparse_cases keeping_private_names with_native_code
port_private_declaration Std.IterM.foldM_filterMapWithPostcondition.match_1.splitter by_sparse_cases keeping_private_names exposing_definition
port_proof Std.IterM.foldM_filterMapWithPostcondition._sparseCasesOn_1.else_eq by_sparse_cases with_pinned_visibility
port_private_declaration Std.IterM.foldM_filterMapWithPostcondition.match_1.eq_2 by_sparse_cases keeping_private_names exposing_proof

/- The private monad proofs use bind_congr, bind_map_left and funext respectively.
Std.Internal.bind_eq_bind_subtypeCasesOn'_optionPelim'
Std.Internal.bind_subtypeCasesOn'_eq_map_bind
Std.Internal.pbind_eq_pbind_if_isSome
-/

/- The first private list lemma uses List.filterMap_eq_filter. The composition
proof uses Std.IterM.toList_eq_match_step for an arbitrary lawful monad.
Std.IterM.toList_filter._simp_1_2
Std.IterM.toList_filterMapWithPostcondition_filterMapWithPostcondition'
-/

port_defeq_tags
