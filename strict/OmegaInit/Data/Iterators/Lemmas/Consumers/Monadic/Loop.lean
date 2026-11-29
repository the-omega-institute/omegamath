/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Iterators.Consumers.Monadic.Collect
public import OmegaInit.Data.List.Control
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect
import OmegaInit.Data.Iterators.Lemmas.Monadic.Basic
import OmegaInit.Omega
import OmegaInit.Control.Lawful.Basic

port_definition Std.IterM.findSomeM?_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.forIn'_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.length_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_1 with_native_code with_pinned_visibility
port_definition Std.IterM.DefaultConsumers.forIn'_eq_match_step.match_3 with_native_code with_pinned_visibility
port_alternative_proof Std.IterM.DefaultConsumers.forIn'_eq_match_step from OmegaChecks.InitPort.Alternatives.FiniteLoop at_well_founded_calls
port_proof Std.IterM.DefaultConsumers.forIn'.wf.congr_simp by_constructive_rules
port_proof Std.IterM.DefaultConsumers.forIn'.wf._unary.induct_unfolding by_constructive_rules with_pinned_visibility
port_proof Std.IterM.DefaultConsumers.forIn'.wf.induct_unfolding by_constructive_rules with_pinned_visibility
port_proof Std.IterM.foldM_eq_forIn by_constructive_rules
port_proof Std.IterM.fold_eq_forIn by_constructive_rules
port_proof Std.IterM.drain_eq_fold by_constructive_rules
port_alternative_proof Std.IterM.drain_eq_foldM from OmegaChecks.InitPort.Alternatives.IteratorFilter by_constructive_rules
port_proof Std.IterM.drain_eq_forIn by_constructive_rules
port_proof Std.IterM.length_eq_fold by_constructive_rules
port_definition Std.IterM.count_eq_fold with_native_code with_pinned_visibility
port_proof Std.IterM.length_eq_forIn by_constructive_rules
port_definition Std.IterM.count_eq_forIn with_native_code with_pinned_visibility
port_proof Std.IterM.findSome?_eq_findSomeM? by_constructive_rules
port_proof Std.IterM.findM?_eq_findSomeM? by_constructive_rules
port_proof Std.IterM.find?_eq_findM? by_constructive_rules

/- Std.IterM.DefaultConsumers.forIn'.congr_simp and Std.IterM.DefaultConsumers.forIn_eq
Both pinned types contain an unrestricted default loop. Neither supplies a termination witness.
For any supplied loop of its pinned type, `IteratorLoopLift.UnrestrictedLoop.congruence` proves
argument congruence and `.instanceEquation` proves the default instance projection. -/

/- Std.IterM.DefaultConsumers.forIn'_eq_forIn'
A reader iterator emits its input once. Two pointwise equal callbacks can stop immediately with
`f t` and `g t`, so congruence of the well-founded result entails dependent function extensionality.
`IteratorLoopLift.DefaultCongruence.fromWellFounded` proves this implication in the strict kernel.
The pinned law supplies termination at both calls, as checked by `DefaultCongruence.fromPinned`. -/

/- WellFounded.extrinsicFix₃.congr_simp
The original endpoints use WellFounded.extrinsicFix₃. Its type yields Classical.choice by
choiceFromFix₃. -/

/- Std.IterM.DefaultConsumers.forIn'.eq_1
The equation contains the unrestricted WellFounded.extrinsicFix₃ before applying any termination
premise. The operator supplies Classical.choice. -/

port_proof Std.IterM.forM_eq_forIn by_constructive_rules
port_proof Std.IterM.forIn_pure_yield_eq_fold by_constructive_rules
port_proof Std.IterM.anyM_eq_forIn by_constructive_rules
port_proof Std.IterM.any_eq_anyM by_constructive_rules
port_proof Std.IterM.anyM_pure by_constructive_rules
port_proof Std.IterM.allM_eq_forIn by_constructive_rules
port_proof Std.IterM.all_eq_allM by_constructive_rules
port_proof Std.IterM.allM_pure by_constructive_rules
port_proof Std.IterM.findSomeM?_pure by_reflexivity
port_proof Std.IterM.findM?_pure by_reflexivity

namespace Omega.Std.IterM.DefaultConsumers
open Iterators

public theorem forIn'_eq_wf {m : Type w → Type w'} {α β : Type w} [Iterator α m β]
    {n : Type x → Type x'} [Monad n] [LawfulMonad n]
    {lift : ∀ γ δ, (γ → n δ) → m γ → n δ} {γ : Type x}
    (Pl : β → γ → ForInStep γ → Prop) (wf : IteratorLoop.WellFounded α m Pl)
    {it : IterM (α := α) m β} {init : γ}
    {P : β → Prop} {hP : ∀ b, it.IsPlausibleIndirectOutput b → P b}
    (f : (b : β) → P b → (c : γ) → n (Subtype (Pl b c))) :
    Eq (_forInWithWF lift γ Pl wf it init P hP f) (forIn'.wf lift γ Pl wf it init P hP f) :=
  Eq.refl _

public theorem forIn'_eq_wf_of_finite {m : Type w → Type w'} {α β : Type w}
    [Iterator α m β] [Finite α m] {n : Type x → Type x'} [Monad n] [LawfulMonad n]
    {lift : ∀ γ δ, (γ → n δ) → m γ → n δ} {γ : Type x}
    {it : IterM (α := α) m β} {init : γ}
    {P : β → Prop} {hP : ∀ b, it.IsPlausibleIndirectOutput b → P b}
    (f : (b : β) → P b → (c : γ) → n (Subtype (fun _ => True))) :
    Eq (_forInWithWF lift γ (fun _ _ _ => True)
        IteratorLoop.wellFounded_of_finite it init P hP f)
      (forIn'.wf lift γ (fun _ _ _ => True)
        IteratorLoop.wellFounded_of_finite it init P hP f) :=
  Eq.refl _

end Omega.Std.IterM.DefaultConsumers

namespace Omega.Std
open Iterators

public theorem IterM.forIn'_eq {α β : Type w} {m : Type w → Type w'} [Iterator α m β] [Finite α m]
    {n : Type w → Type w''} [Monad m] [Monad n] [LawfulMonad n] [IteratorLoop α m n]
    [hl : LawfulIteratorLoop α m n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] {γ : Type w} {it : IterM (α := α) m β} {init : γ}
    {f : (b : β) → it.IsPlausibleIndirectOutput b → γ → n (ForInStep γ)} :
    letI : ForIn' n (IterM (α := α) m β) β _ := IterM.instForIn'
    Eq (ForIn'.forIn' (α := β) (m := n) it init f)
      (IterM.DefaultConsumers._forInWithWF (n := n)
        (fun _ _ f x => Bind.bind (MonadLiftT.monadLift x) f) γ (fun _ _ _ => True)
        IteratorLoop.wellFounded_of_finite it init _ (fun _ => id)
        (fun b h c => Bind.bind (f b h c)
          (fun step => Pure.pure ⟨step, True.intro⟩))) :=
  hl.lawful (fun _ _ g x => Bind.bind (MonadLiftT.monadLift x) g) γ it init (fun _ _ _ => True)
    IteratorLoop.wellFounded_of_finite
      (fun b p c => Bind.bind (f b p c)
          (fun step => Pure.pure ⟨step, True.intro⟩))

public theorem IterM.forIn_eq {α β : Type w} {m : Type w → Type w'} [Iterator α m β] [Finite α m]
    {n : Type w → Type w''} [Monad m] [Monad n] [LawfulMonad n] [IteratorLoop α m n]
    [hl : LawfulIteratorLoop α m n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] {γ : Type w} {it : IterM (α := α) m β} {init : γ}
    {f : β → γ → n (ForInStep γ)} :
    Eq (ForIn.forIn it init f)
      (IterM.DefaultConsumers._forInWithWF (n := n)
        (fun _ _ f x => Bind.bind (MonadLiftT.monadLift x) f) γ (fun _ _ _ => True)
        IteratorLoop.wellFounded_of_finite it init _ (fun _ => id)
        (fun out _ acc => Bind.bind (f out acc)
          (fun step => Pure.pure ⟨step, True.intro⟩))) :=
  hl.lawful (fun _ _ g x => Bind.bind (MonadLiftT.monadLift x) g) γ it init (fun _ _ _ => True)
    IteratorLoop.wellFounded_of_finite
      (fun b _ c => Bind.bind (f b c)
          (fun step => Pure.pure ⟨step, True.intro⟩))

end Omega.Std
