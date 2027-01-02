/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.NotationExtra
public import OmegaMath.Computability.ReversibleRouting

noncomputable section

@[expose] public section

set_option warningAsError true

-- Constructor proposition equalities would introduce propositional extensionality.
set_option genInjectivity false

/-!
Finite twin-history separation with a reversible one-query observer.
All comparisons of functions are pointwise; no extensionality axiom is used.
The cold sink is an explicit reversible register together with a one-bit write event.
-/

namespace Omega.ActiveProbing

open Computability.ReversibleRouting (controlledNot)

/-- The observations available from a passive history of keys. -/
noncomputable def transcript {Key : Type} (law : Key → Bool) (history : List Key) : List Bool :=
  history.map law

/-- A deterministic learner may retain any output and write any finite sink transcript. -/
structure PassiveLearner (Output : Type) where
  run : List Bool → Output
  predict : Output → Bool
  coldSink : Output → List Bool

/-- Agreement at every observed key gives identical complete passive transcripts. -/
theorem transcript_eq_of_agree {Key : Type} (first second : Key → Bool)
    (history : List Key) (agree : ∀ k, (Omega.Membership.mem (history) (k)) → (Omega.Eq (first k)
        (second k))) :
    (Omega.Eq (transcript first history) (transcript second history)) := by
  induction history with
  | nil => rfl
  | cons k rest ih =>
    have hk : (Omega.Eq (first k) (second k)) := agree k (.head rest)
    have hr : (Omega.Eq (transcript first rest) (transcript second rest)) :=
      ih (fun j hj => agree j (.tail k hj))
    change (Omega.Eq ((Omega.List.cons (first k) (transcript first rest))) ((Omega.List.cons
        (second k) (transcript second rest))))
    rw [hk, hr]

/-- Every transcript-only learner fails on at least one of two disagreeing twins.
The learner's output type and its cold-sink transcript have no size restriction. -/
theorem passive_twin_prefix_impossibility {Key Output : Type}
    (first second : Key → Bool) (history : List Key) (unseen : Key)
    (agree : ∀ k, (Omega.Membership.mem (history) (k)) → (Omega.Eq (first k) (second k)))
    (disagree : (Omega.Ne (first unseen) (second unseen))) (learner : PassiveLearner Output) :
    (Omega.Or ((Omega.Ne (learner.predict (learner.run (transcript first history))) (first unseen)
        )) ((Omega.Ne (learner.predict (learner.run (transcript second history))) (second unseen))
        )) := by
  have ht := transcript_eq_of_agree first second history agree
  refine dite (Omega.Eq (learner.predict (learner.run (transcript first history))) (first unseen))
    (fun h => ?_) (fun h => ?_)
  next =>
    refine Or.inr ?_
    intro hsecond
    rw [← ht] at hsecond
    exact disagree (h.symm.trans hsecond)
  next =>
    exact Or.inl h

/-- Equal transcripts also force exactly equal sink writes, however many there are. -/
theorem passive_twin_sink_eq {Key Output : Type}
    (first second : Key → Bool) (history : List Key)
    (agree : ∀ k, (Omega.Membership.mem (history) (k)) → (Omega.Eq (first k) (second k)))
    (learner : PassiveLearner Output) :
    (Omega.Eq (learner.coldSink (learner.run (transcript first history))) (learner.coldSink
        (learner.run (transcript second history)))) := by
  rw [transcript_eq_of_agree first second history agree]

/-- Zero-one prediction loss. -/
noncomputable def errorBit (prediction truth : Bool) : Nat := ite (Eq prediction truth) 0 1

/-- One or more errors in the worst case, with no probabilistic assumptions. -/
theorem passive_minimax_error {Key Output : Type}
    (first second : Key → Bool) (history : List Key) (unseen : Key)
    (agree : ∀ k, (Omega.Membership.mem (history) (k)) → (Omega.Eq (first k) (second k)))
    (disagree : (Omega.Ne (first unseen) (second unseen))) (learner : PassiveLearner Output) :
    (Omega.Or ((Omega.Nat.le (1) (errorBit (learner.predict (learner.run (transcript first
        history))) (first unseen)))) ((Omega.Nat.le (1) (errorBit (learner.predict (learner.run
        (transcript second history)))
        (second unseen))))) := by
  cases passive_twin_prefix_impossibility first second history unseen agree disagree learner with
  | inl h => exact Or.inl (by unfold errorBit; rw [ite_eq_right h]; exact Nat.le_refl 1)
  | inr h => exact Or.inr (by unfold errorBit; rw [ite_eq_right h]; exact Nat.le_refl 1)

/-- The passive key reveals no law bit; one additional key discriminates the laws. -/
inductive Key where
  | passive
  | probe
  | test

/-- Exactly two finite rival worlds. -/
noncomputable def law (world : Bool) : Key → Bool
  | .passive => Omega.Bool.false
  | .probe => world
  | .test => world

/-- Arbitrarily long identical passive histories. -/
noncomputable def passivePrefix (length : Nat) : List Key := List.replicate length .passive

private theorem prefix_key_eq (length : Nat) (k : Key)
    (hk : List.Mem k (passivePrefix length)) : Eq k Key.passive :=
  Nat.rec
    (motive := fun length => ∀ k, List.Mem k (passivePrefix length) → Eq k Key.passive)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun n ih k h =>
      List.Mem.casesOn
        (motive := fun xs _ => Eq xs (List.cons Key.passive (passivePrefix n)) →
          Eq k Key.passive) h
        (fun _ equality => congrArg (fun xs => List.headD xs Key.passive) equality)
        (fun _ {_} membership equality => ih k
          (Eq.subst (motive := fun xs => List.Mem k xs)
            (congrArg List.tail equality) membership)) rfl) length k hk

theorem twins_agree_on_prefix (length : Nat) (k : Key) (hk : (Omega.Membership.mem (passivePrefix
    length) (k))) :
    (Omega.Eq (law Omega.Bool.false k) (law Omega.Bool.true k)) :=
  Eq.subst (motive := fun j => Eq (law Bool.false j) (law Bool.true j))
    (prefix_key_eq length k hk).symm rfl

theorem twin_transcript_eq (length : Nat) :
    (Omega.Eq (transcript (law Omega.Bool.false) (passivePrefix length)) (transcript (law
        Omega.Bool.true) (passivePrefix length))) :=
  transcript_eq_of_agree _ _ _ (twins_agree_on_prefix length)

theorem twins_disagree_on_probe : (Omega.Ne (law Omega.Bool.false .probe) (law Omega.Bool.true
    .probe)) := by
  exact Omega.of_decide_eq_true rfl

/-- One memory bit and one cold-sink bit; the law bit belongs to the world. -/
structure Microstate where
  world : Bool
  memory : Bool
  cold : Bool

/-- A query is copied by XOR into memory, then memory is copied into the sink.
This permutation is defined on all eight microstates, including nonblank registers. -/
noncomputable def step (key : Key) (s : Microstate) : Microstate :=
  let memory := controlledNot (law s.world key) s.memory
  ⟨s.world, memory, controlledNot memory s.cold⟩

/-- The two reversible copy operations are undone in reverse order. -/
noncomputable def unstep (key : Key) (s : Microstate) : Microstate :=
  ⟨s.world, controlledNot (law s.world key) s.memory, controlledNot s.memory s.cold⟩

theorem unstep_step (key : Key) (s : Microstate) : (Omega.Eq (unstep key (step key s)) (s)) := by
  cases s with
  | mk w m c => cases key <;> cases w <;> cases m <;> cases c <;> rfl

theorem step_unstep (key : Key) (s : Microstate) : (Omega.Eq (step key (unstep key s)) (s)) := by
  cases s with
  | mk w m c => cases key <;> cases w <;> cases m <;> cases c <;> rfl

/-- Injectivity follows constructively from the explicit inverse. -/
theorem step_injective (key : Key) (s t : Microstate) (h : (Omega.Eq (step key s) (step key t))) :
    (Omega.Eq (s) (t)) :=
  (unstep_step key s).symm.trans
    ((congrArg (unstep key) h).trans (unstep_step key t))

/-- Surjectivity comes with an explicit preimage for every target microstate. -/
theorem step_surjective (key : Key) (s : Microstate) : (Omega.Exists (fun t => (Omega.Eq (step key
    t) (s)))) :=
  ⟨unstep key s, step_unstep key s⟩

/-- The sink write event emits exactly one bit, including when that bit is false. -/
noncomputable def coldWrites (key : Key) (s : Microstate) : List Bool := (Omega.List.cons ((step
    key s).cold) (Omega.List.nil))

noncomputable def coldWriteCount (key : Key) (s : Microstate) : Nat := (coldWrites key s).length

theorem coldWriteCount_eq_one (key : Key) (s : Microstate) : (Omega.Eq (coldWriteCount key s) (1))
    :=
  rfl

/-- Exact equal dissipation in the stipulated write-bit budget on every trajectory. -/
theorem equal_dissipation_every_trajectory (passiveState activeState : Microstate) :
    (Omega.Eq (coldWriteCount .passive passiveState) (coldWriteCount .probe activeState)) := rfl

/-- Both observer modes use the same one-bit memory register. -/
noncomputable def observerMemoryBits (_key : Key) : Nat := 1

theorem equal_observer_memory : (Omega.Eq (observerMemoryBits .passive) (observerMemoryBits
    .probe)) :=
  rfl

noncomputable def initial (world : Bool) : Microstate := ⟨world, Omega.Bool.false, Omega.Bool.false⟩

noncomputable def passivePrediction (world : Bool) : Bool := (step .passive (initial world)).memory

noncomputable def activePrediction (world : Bool) : Bool := (step .probe (initial world)).memory

noncomputable def correctBit (prediction truth : Bool) : Nat := ite (Eq prediction truth) 1 0

/-- The passive control always predicts false. -/
theorem passivePrediction_eq_false (world : Bool) : (Omega.Eq (passivePrediction world)
    (Omega.Bool.false)) := by
  cases world <;> rfl

/-- One discriminating probe is enough for exact unseen prediction in both worlds. -/
theorem activePrediction_correct (world : Bool) : (Omega.Eq (activePrediction world) (law world
    .probe)) :=
  by cases world <;> rfl

/-- The target key is distinct from the discriminating probe. -/
theorem probe_ne_test : (Omega.Ne (Key.probe) (Key.test)) := fun h => Key.noConfusion h

/-- No passive history contains the unseen prediction target. -/
theorem test_not_in_passivePrefix (length : Nat) : (Omega.Not (Omega.Membership.mem (passivePrefix
    length) (Key.test))) :=
  fun h => Key.noConfusion (prefix_key_eq length Key.test h)

/-- The single query is precisely the probe, never the held-out target. -/
noncomputable def queriedKey (_world : Bool) : Key := .probe

theorem active_does_not_query_test (world : Bool) : (Omega.Ne (queriedKey world) (Key.test)) :=
  probe_ne_test

/-- The one-probe prediction succeeds at the distinct, unqueried target key. -/
theorem active_unseen_target_correct (world : Bool) :
    (Omega.Eq (activePrediction world) (law world .test)) := by
  cases world <;> rfl

/-- Both twins disagree on the held-out target, while agreeing on their histories. -/
theorem twins_disagree_on_test : (Omega.Ne (law Omega.Bool.false .test) (law Omega.Bool.true
    .test)) := by
  exact Omega.of_decide_eq_true rfl

/-- Counting correct predictions over the two rival worlds: exactly one out of two. -/
theorem passive_control_accuracy_one_of_two :
    (Omega.Eq ((Omega.Nat.add (correctBit (passivePrediction Omega.Bool.false) (law
        Omega.Bool.false .test)) (correctBit (passivePrediction Omega.Bool.true) (law
        Omega.Bool.true .test)))) (1)) := by
      exact Omega.of_decide_eq_true rfl

/-- Every deterministic prediction on the shared history has at most 50% twin accuracy.
The integer statement avoids introducing division, measure, or real-number axioms. -/
theorem every_passive_accuracy_one_of_two {Output : Type}
    (learner : PassiveLearner Output) (length : Nat) :
    (Omega.Eq ((Omega.Nat.add (correctBit (learner.predict (learner.run (transcript (law
        Omega.Bool.false) (passivePrefix length))))
        (law Omega.Bool.false .test)) (correctBit (learner.predict (learner.run (transcript (law
            Omega.Bool.true) (passivePrefix length))))
        (law Omega.Bool.true .test)))) (1)) := by
  rw [← twin_transcript_eq length]
  cases learner.predict (learner.run (transcript (law Omega.Bool.false) (passivePrefix length)))
      <;> rfl

/-- The active policy is correct on both worlds: exactly 100% twin accuracy. -/
theorem active_accuracy_two_of_two :
    (Omega.Eq ((Omega.Nat.add (correctBit (activePrediction Omega.Bool.false) (law
        Omega.Bool.false .test)) (correctBit (activePrediction Omega.Bool.true) (law
        Omega.Bool.true .test)))) (2)) := by
      exact Omega.of_decide_eq_true rfl

/-- The active and passive observer both perform exactly one query per step. -/
noncomputable def queryCount (_key : Key) (_s : Microstate) : Nat := 1

theorem active_uses_one_probe (world : Bool) : (Omega.Eq (queryCount .probe (initial world)) (1))
    := rfl

/-- The passive control fails in the true-law twin. -/
theorem passive_control_fails_on_twin : (Omega.Ne (passivePrediction Omega.Bool.true) (law
    Omega.Bool.true .test)) := by
  exact Omega.of_decide_eq_true rfl

/-- Fully bundled finite separation: reversible steps, equal writes, and strict accuracy gain. -/
theorem reversible_equal_dissipation_separation :
    (Omega.And ((∀ key s, (Omega.Eq (unstep key (step key s)) (s)))) ((Omega.And ((∀ key s,
        (Omega.Eq (step key (unstep key s)) (s)))) ((Omega.And ((∀ s t, (Omega.Eq (coldWriteCount
        .passive s) (coldWriteCount .probe t)))) ((Omega.And ((∀ world, (Omega.Eq
        (activePrediction world) (law world .test)))) ((Omega.Ne (passivePrediction
        Omega.Bool.true) (law Omega.Bool.true .test)))))))))) :=
  ⟨unstep_step, step_unstep, equal_dissipation_every_trajectory,
    active_unseen_target_correct, passive_control_fails_on_twin⟩

end Omega.ActiveProbing
