/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import all OmegaInit.Data.Iterators.Consumers.Loop
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Loop
import all OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.List.Lemmas
import all OmegaInit.Data.Iterators.Consumers.Monadic.Collect
import OmegaInit.Data.Array.Monadic
import OmegaInit.Data.List.Find
import OmegaInit.Data.Option.Lemmas
public import OmegaInit.Data.Iterators.Consumers.Collect
public import OmegaInit.Data.Iterators.Consumers.Loop
public import OmegaInit.Data.List.Monadic
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.Data.Iterators.Lemmas.Basic

namespace Omega.Std
open Iterators

public theorem Iter.forIn'_eq {α β : Type w} [Iterator α Id β] [Finite α Id]
    {m : Type x → Type x'} [Monad m] [LawfulMonad m] [IteratorLoop α Id m]
    [hl : LawfulIteratorLoop α Id m]
    {γ : Type x} {it : Iter (α := α) β} {init : γ}
    {f : (b : β) → it.IsPlausibleIndirectOutput b → γ → m (ForInStep γ)} :
    letI : ForIn' m (Iter (α := α) β) β _ := Iter.instForIn'
    Eq (ForIn'.forIn' it init f)
      (IterM.DefaultConsumers._forInWithWF (m := Id) (n := m)
        (fun _ _ f x => f (Id.run x)) γ (fun _ _ _ => True)
        IteratorLoop.wellFounded_of_finite it.toIterM init _ (fun _ => id)
        (fun out h acc => Bind.bind
          (f out (Iter.isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM.mpr h) acc)
          (fun step => Pure.pure ⟨step, True.intro⟩))) :=
  hl.lawful (fun _ _ g x => g (Id.run x)) γ it.toIterM init (fun _ _ _ => True)
    IteratorLoop.wellFounded_of_finite
      (fun b p c => Bind.bind
        (f b (Iter.isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM.mpr p) c)
          (fun step => Pure.pure ⟨step, True.intro⟩))

public theorem Iter.forIn_eq {α β : Type w} [Iterator α Id β] [Finite α Id]
    {m : Type x → Type x'} [Monad m] [LawfulMonad m] [IteratorLoop α Id m]
    [hl : LawfulIteratorLoop α Id m] {γ : Type x} {it : Iter (α := α) β} {init : γ}
    {f : (b : β) → γ → m (ForInStep γ)} :
    Eq (ForIn.forIn it init f)
      (IterM.DefaultConsumers._forInWithWF (m := Id) (n := m)
        (fun _ _ f c => f (Id.run c)) γ (fun _ _ _ => True)
        IteratorLoop.wellFounded_of_finite it.toIterM init _ (fun _ => id)
        (fun out _ acc => Bind.bind (f out acc)
          (fun step => Pure.pure ⟨step, True.intro⟩))) :=
  hl.lawful (fun _ _ g x => g (Id.run x)) γ it.toIterM init (fun _ _ _ => True)
    IteratorLoop.wellFounded_of_finite
      (fun b _ c => Bind.bind (f b c)
          (fun step => Pure.pure ⟨step, True.intro⟩))

end Omega.Std

port_proof Std.Iter.fold_eq_forIn by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.Iter.forIn'_eq_match_step.match_3 with_native_code keeping_private_names with_pinned_visibility
port_finite_proof Std.Iter.fold_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.foldl_toList from OmegaChecks.InitPort.Alternatives.FiniteLoop

port_proof Std.Iter.any_eq_forIn by_reflexivity with_pinned_visibility
port_definition Std.Iter.length_eq_match_step.match_1 with_native_code keeping_private_names with_pinned_visibility
port_finite_proof Std.Iter.any_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.any_toList
port_definition Std.Iter.findSomeM?_eq_match_step.match_1 with_native_code keeping_private_names with_pinned_visibility
port_finite_proof Std.Iter.findSome?_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.findSome?_toList from OmegaChecks.InitPort.Alternatives.FiniteLoop

port_alternative_proof Std.Iter.isPlausibleStep_iff_step_eq from OmegaChecks.InitPort.Alternatives.Collect.Steps by_constructive_rules keeping_private_names
port_finite_proof Std.Iter.mem_toList_iff_isPlausibleIndirectOutput from OmegaChecks.InitPort.Alternatives.Collect
port_finite_proof Std.Iter.mem_toArray_iff_isPlausibleIndirectOutput

port_finite_proof Std.Iter.length_eq_length_toIterM
port_definition Std.Iter.forIn'_eq_match_step.match_1 with_native_code keeping_private_names with_pinned_visibility
port_finite_proof Std.Iter.all_eq_allM
port_finite_proof Std.Iter.foldM_eq_forIn
port_private_finite_proof Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.eq_3
port_private_finite_proof List.findSomeM?_cons.match_1.eq_1
port_private_finite_proof Std.Iter.toArray_eq_fold._simp_1_1
port_private_finite_proof Std.Iter.toArray_eq_match_step.match_1.eq_1
port_private_finite_proof Std.Iter.forIn'_toList.aux
port_private_declaration Std.IterM.length_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.length_eq_match_step.match_1.eq_2
port_finite_proof Std.Iter.isEmpty_eq_isEmpty_toIterM
port_finite_proof Std.Iter.findSome?_eq_findSomeM?
port_finite_proof Std.Iter.anyM_eq_forIn
port_private_finite_proof Std.Iter.any_toArray._simp_1_1
port_private_finite_proof Std.IterM.length_eq_match_step.match_1.eq_3
port_finite_proof Std.Iter.first?_eq_first?_toIterM
port_proof Std.IterM.Step.toPure.eq_1 by_constructive_rules exposing_proof keeping_private_names with_pinned_visibility
port_finite_proof Std.Iter.findSome?_eq_findSome?_toIterM
port_private_finite_proof List.forIn'_eq_foldlM.match_1.eq_2
port_private_declaration List.forIn'_eq_foldlM.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_finite_proof Std.Iter.any_eq_anyM
port_private_finite_proof List.forIn'_eq_foldlM.match_1.eq_1
port_private_finite_proof Std.Iter.forIn_toArray._simp_1_1
port_finite_proof Std.Iter.forIn'_congr._proof_1
port_finite_proof Std.Iter.allM_eq_forIn
port_finite_proof Std.Iter.find?_eq_findM?
port_finite_proof Std.Iter.findM?_eq_findSomeM?
port_private_finite_proof List.findSomeM?_cons.match_1.eq_2
port_private_declaration List.findSomeM?_cons.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.Iter.toArray_eq_match_step.match_1.eq_3
port_private_finite_proof Std.Iter.anyM_toArray._simp_1_1
port_private_finite_proof Std.Iter.all_toArray._simp_1_1
port_private_finite_proof Std.Iter.toArray_eq_match_step.match_1.eq_2
port_finite_proof Std.Iter.find?_eq_find?_toIterM
port_private_declaration Std.Iter.toArray_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.length_eq_match_step.match_1.eq_1
port_private_finite_proof Std.Iter.findSomeM?.eq_1
port_private_finite_proof Std.Iter.findSomeM?.match_1.eq_2
port_private_finite_proof Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_1.eq_1
port_private_finite_proof Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.eq_1
port_private_declaration Std.Iter.findSomeM?.match_1.splitter by_constructive_rules keeping_private_names
port_private_finite_proof Std.Iter.findSomeM?.match_1.eq_1
port_private_declaration Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_1.eq_2
port_private_finite_proof Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3.eq_2
port_private_declaration Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_definition Std.Iter.count_eq_count_toIterM with_native_code keeping_private_names with_pinned_visibility
port_private_finite_proof Std.Iter.length_eq_match_step.match_1.eq_3
port_private_declaration Std.Iter.length_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.Iter.length_eq_match_step.match_1.eq_2
port_private_finite_proof Std.Iter.length_eq_match_step.match_1.eq_1
port_private_finite_proof Std.Iter.forIn'_eq_match_step.match_3.eq_3
port_private_declaration Std.Iter.forIn'_eq_match_step.match_3.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.Iter.forIn'_eq_match_step.match_3.eq_2
port_private_finite_proof Std.Iter.forIn'_eq_match_step.match_3.eq_1
port_private_finite_proof Std.Iter.forIn'_eq_match_step.match_1.eq_2
port_private_declaration Std.Iter.forIn'_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_private_finite_proof Std.Iter.forIn'_eq_match_step.match_1.eq_1
port_finite_proof Std.Iter.allM_pure
port_finite_proof Std.Iter.forIn_pure_yield_eq_fold
port_private_finite_proof Std.Iter.findSomeM?_eq_match_step.match_1.eq_2
port_private_finite_proof Std.Iter.findSomeM?_eq_match_step.match_1.eq_1
port_private_declaration Std.Iter.findSomeM?_eq_match_step.match_1.splitter by_constructive_rules keeping_private_names exposing_definition
port_finite_proof Std.Iter.anyM_pure
port_finite_proof Std.Iter.toList_eq_fold from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.fold_hom
port_finite_proof Std.Iter.toArray_eq_fold
port_finite_proof Std.Iter.any_toArray
port_finite_proof Std.Iter.foldl_toArray from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_private_finite_proof Std.Iter.findSomeM?_pure._simp_1_2
port_finite_proof Std.Iter.findM?_pure from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.findSomeM?_pure from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_proof Std.Iter.fold_eq_foldM by_reflexivity with_pinned_visibility
port_proof Std.Iter.all_eq_forIn by_reflexivity with_pinned_visibility
port_proof Std.Iter.find?_eq_findSome? by_reflexivity with_pinned_visibility
port_proof Std.Iter.fold_eq_fold_toIterM by_reflexivity with_pinned_visibility
port_finite_proof Std.Iter.all_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.find?_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.length_eq_fold from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.length_toList_eq_length from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.all_toList
port_finite_proof Std.Iter.all_eq_not_any_not
port_finite_proof Std.Iter.all_toArray
port_finite_proof Std.Iter.find?_toList
port_finite_proof Std.Iter.length_eq_forIn
port_finite_proof Std.Iter.length_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_finite_proof Std.Iter.size_toArray_eq_length from OmegaChecks.InitPort.Alternatives.FiniteLoop
port_definition Std.Iter.count_eq_match_step with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Iter.count_eq_fold with_native_code keeping_private_names with_pinned_visibility
port_definition Std.Iter.count_eq_forIn with_native_code keeping_private_names with_pinned_visibility
port_cbv_eval_reverse Omega.Std.Iter.foldl_toList
port_cbv_eval_reverse Omega.Std.Iter.any_toList
port_cbv_eval_reverse Omega.Std.Iter.all_toList

port_finite_proof Std.Iter.first?_eq_match_step from OmegaChecks.InitPort.Alternatives.Collect.ShortCircuit
port_finite_proof Std.Iter.isEmpty_eq_match_step from OmegaChecks.InitPort.Alternatives.Collect.ShortCircuit
port_finite_proof Std.Iter.head?_toList
port_finite_proof Std.Iter.isEmpty_toList
port_cbv_eval_reverse Omega.Std.Iter.head?_toList
port_grind_pattern Std.Iter.head?_toList at_finite_calls
port_grind_pattern Std.Iter.isEmpty_toList at_finite_calls
port_finite_proof Std.Iter.length_toListRev_eq_length
port_finite_definition Std.Iter.length_toListRev_eq_count
port_deprecation Std.Iter.length_toListRev_eq_count
port_direct_simp_rules

port_finite_definition Std.Iter.size_toArray_eq_count
port_finite_definition Std.Iter.length_toList_eq_count

port_deprecation Std.Iter.count_eq_count_toIterM
port_deprecation Std.Iter.count_eq_fold
port_deprecation Std.Iter.count_eq_forIn
port_deprecation Std.Iter.count_eq_match_step
port_deprecation Std.Iter.size_toArray_eq_count
port_deprecation Std.Iter.length_toList_eq_count


port_defeq_tags

/-
Remaining declarations in this module, grouped by the first unresolved dependency.
The pinned proofs using funext or propext still require a constructive replacement.

Array.forIn'_congr._proof_1
  Std.Iter.forIn'_toArray
List.findM?_eq_findSomeM?
  Std.Iter.findM?_toList
List.forIn_eq_foldlM
  Std.Iter.forIn_toList
Std.Iter.allM_eq_match_step
  Std.Iter.allM_eq_not_anyM_not
Std.Iter.anyM_eq_match_step
  Std.Iter.anyM_toList
Std.Iter.anyM_toList
  Std.Iter.anyM_toArray
Std.Iter.findM?_toList
  Std.Iter.findM?_eq_findM?_toList
Std.Iter.findSomeM?_eq_match_step
  Std.Iter.findM?_eq_match_step
  Std.Iter.findSomeM?_toList
Std.Iter.findSomeM?_toList
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.findSomeM?_pure._simp_1_1
Std.Iter.foldlM_toList
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.IterM.forIn_eq_foldM._simp_1_2
Std.Iter.forIn'_eq_forIn'_toIterM
  Std.Iter.forIn_eq_forIn_toIterM
Std.Iter.forIn'_eq_match_step
  Std.Iter.forIn'_toList
Std.Iter.forIn'_toArray
  Std.Iter.forIn'_eq_forIn'_toArray
Std.Iter.forIn'_toList
  Std.Iter.forIn'_eq_forIn'_toList
Std.Iter.forIn_eq_forIn_toIterM
  Std.Iter.foldM_eq_foldM_toIterM
Std.Iter.forIn_eq_match_step
  Std.Iter.allM_eq_match_step
  Std.Iter.anyM_eq_match_step
  Std.Iter.findSomeM?_eq_match_step
  Std.Iter.foldM_eq_match_step
Std.Iter.forIn_toArray
  Std.Iter.foldlM_toArray
Std.Iter.forIn_toList
  Std.Iter.foldlM_toList
  Std.Iter.forIn_toArray
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.IterM.forIn_eq_foldM._simp_1_1
Std.IterM.up_size_toArray_eq_length
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.size_toArray_eq_length._simp_1_1
_private.OmegaInit.Data.Iterators.Lemmas.Consumers.Loop.0.Std.IterM.forIn_eq_foldM._simp_1_1
  Std.IterM.forIn_eq_foldM
forall_congr
  Std.Iter.forIn'_congr
  Std.Iter.forIn_congr
funext
  Std.Iter.forIn'_eq_forIn'_toIterM
  Std.Iter.forIn'_eq_match_step
  Std.Iter.forIn_eq_match_step
  Std.Iter.forIn_yield_eq_foldM
propext
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.forIn'_congr._simp_1_1
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.forIn_congr._simp_1_1
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.mem_toList_iff_isPlausibleIndirectOutput._simp_1_1
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.mem_toList_iff_isPlausibleIndirectOutput._simp_1_2
  _private.Init.Data.Iterators.Lemmas.Consumers.Loop.0.Std.Iter.mem_toList_iff_isPlausibleIndirectOutput._simp_1_4
-/
