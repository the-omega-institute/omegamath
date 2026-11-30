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


port_defeq_tags
