/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockAmbiguity
public import OmegaMath.Computability.ArchiveClockListing
public import OmegaMath.Computability.ArchivePeriod.OneAction
public import OmegaMath.Data.FirstDifference
import all OmegaMath.Computability.ArchiveClockWitness

/-! Omega original.

With a single action, possibly illegal in some states, two states of a system with `n` listed
states that replay some record with different costs already do so for a record of length at most
`n - 1`. The comparison of readings is arbitrary.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
open Omega.FiniteOrbit (orbit)
universe u v w

/-! ### Pairs that split after some steps -/

section Splits
variable {S : Type u} {V : Type v} (next : S → S) (same differ : S → S → Prop)

/-- The pair is related by `same` at the first `m` steps and by `differ` after them. -/
private def splitsAfter (m : Nat) : S → S → Prop :=
  Nat.rec (motive := fun _ => S → S → Prop) differ
    (fun _ later x y => And (same x y) (later (next x) (next y))) m

private theorem splitsAfter_all (m : Nat) : ∀ x y, splitsAfter next same differ m x y →
    ∀ d, Nat.le d m → Exists (fun x' => Exists (fun y' => splitsAfter next same differ d x' y')) :=
  Nat.rec (motive := fun m => ∀ x y, splitsAfter next same differ m x y → ∀ d, Nat.le d m →
      Exists (fun x' => Exists (fun y' => splitsAfter next same differ d x' y')))
    (fun x y h _ hd => Exists.intro x (Exists.intro y (Eq.subst (motive := fun d =>
      splitsAfter next same differ d x y) (Nat.eq_zero_of_le_zero hd).symm h)))
    (fun _ ih x y h d hd => (Nat.eq_or_lt_of_le hd).elim
      (fun full => Exists.intro x (Exists.intro y (Eq.subst (motive := fun d =>
        splitsAfter next same differ d x y) full.symm h)))
      (fun less => ih _ _ h.right d (Nat.le_of_succ_le_succ less))) m

/-- Read along the orbits, a label that `same` preserves and `differ` changes first differs after
    `m` steps. -/
private theorem splitsAfter_first {label : S → V} (kept : ∀ x y, same x y → Eq (label x) (label y))
    (changed : ∀ x y, differ x y → Not (Eq (label x) (label y))) (m : Nat) :
    ∀ x y, splitsAfter next same differ m x y →
      FirstDifferenceAt (fun z i => label (orbit next z i)) m x y :=
  Nat.rec (motive := fun m => ∀ x y, splitsAfter next same differ m x y →
      FirstDifferenceAt (fun z i => label (orbit next z i)) m x y)
    (fun x y h => And.intro (fun _ no => False.elim (Nat.not_succ_le_zero _ no)) (changed x y h))
    (fun m ih x y h =>
      let later := ih _ _ h.right
      have shift (z : S) (i : Nat) := congrArg label ((ArchivePeriod.orbit_shift next z i).symm)
      And.intro
        (fun i => Nat.casesOn (motive := fun i => Nat.lt i m.succ →
            Eq (label (orbit next x i)) (label (orbit next y i))) i
          (fun _ => kept x y h.left)
          (fun i hi => (shift x i).trans ((later.left i (Nat.le_of_succ_le_succ hi)).trans
            (shift y i).symm)))
        (fun equal => later.right ((shift x m).symm.trans (equal.trans (shift y m))))) m

end Splits

/-! ### The bound for two given states -/

section Bound
variable {S : Type u} {A : Type v} {B : Type w}
variable (step : S → A → Option (PProd S B)) (cost : S → A → Int) (eqB : B → B → Bool)

/-- The next state under an action, or the same state if the action is illegal. -/
private def follow (action : A) (x : S) : S :=
  Option.casesOn (motive := fun _ => S) (step x action) x (fun next => next.fst)

private theorem follow_entry {action : A} {x : S} {entry : PProd A B} {next : PProd S B}
    (only : Eq entry.fst action) (h : archiveEntryLeads step eqB x entry next) :
    Eq (follow step action x) next.fst :=
  congrArg (fun o : Option (PProd S B) => Option.casesOn (motive := fun _ => S) o x
    (fun next => next.fst)) (Eq.subst (motive := fun a => Eq (step x a) (Option.some next)) only
      h.left)

/-- Cut an ambiguity after the first step with different costs. The states passed until then are
    related by `same`, and the last ones by `differ`. -/
private theorem ambiguity_splits {same differ : S → S → Prop} (action : A)
    (only : ∀ a, Eq a action)
    (keeps : ∀ x y entry l r, archiveEntryLeads step eqB x entry l →
      archiveEntryLeads step eqB y entry r → Eq (cost x action) (cost y action) → same x y)
    (changes : ∀ x y entry l r, archiveEntryLeads step eqB x entry l →
      archiveEntryLeads step eqB y entry r → Not (Eq (cost x action) (cost y action)) →
      differ x y) (h : Nat) :
    ∀ x y, replayAmbiguityWithin step cost eqB x y h →
      Exists (fun m => And (replayAmbiguityWithin step cost eqB x y m.succ)
        (splitsAfter (follow step action) same differ m x y)) :=
  Nat.rec (motive := fun h => ∀ x y, replayAmbiguityWithin step cost eqB x y h →
      Exists (fun m => And (replayAmbiguityWithin step cost eqB x y m.succ)
        (splitsAfter (follow step action) same differ m x y)))
    (fun x y none => False.elim (zero_budget_no_ambiguity step cost eqB x y none))
    (fun _ ih x y found => (replayAmbiguityWithin_succ_cases step cost eqB found).elim
      fun entry he => he.elim fun l hl => hl.elim fun r h =>
      let at' := fun a => Eq (cost x a) (cost y a)
      have here : Eq entry.fst action := only entry.fst
      h.right.right.elim
        (fun different => Exists.intro Nat.zero (And.intro
          (replayAmbiguityWithin_single step cost eqB h.left h.right.left different)
          (changes x y entry l r h.left h.right.left
            (Eq.subst (motive := fun a => Not (at' a)) here different))))
        (fun equal => (ih l.fst r.fst equal.right).elim fun m hm => Exists.intro m.succ (And.intro
          (replayAmbiguityWithin_cons step cost eqB h.left h.right.left equal.left hm.left)
          (And.intro (keeps x y entry l r h.left h.right.left
              (Eq.subst (motive := at') here equal.left))
            (Eq.subst (motive := fun z => splitsAfter (follow step action) same differ m z
                (follow step action y)) (follow_entry step eqB here h.left).symm
              (Eq.subst (motive := splitsAfter (follow step action) same differ m l.fst)
                (follow_entry step eqB here h.right.left).symm hm.right)))))) h

/-- With at most one action, possibly illegal in some states, and `n` listed states, two states
    that replay some record with different costs already do so for a record of length at most
    `n - 1`. The two states are kept. Readings and their comparison are arbitrary. For `n = 1` no
    record is ambiguous. -/
theorem one_action_ambiguity_within (single : ∀ a b : A, Eq a b) (states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    {x y : S} {h : Nat} (found : replayAmbiguityWithin step cost eqB x y h) :
    replayAmbiguityWithin step cost eqB x y states.length.pred :=
  have run (action : A) : replayAmbiguityWithin step cost eqB x y states.length.pred :=
    let code := fun z i => cost (orbit (follow step action) z i) action
    have listed (z : S) : List.Mem z states := (archiveStartAt_mem_iff z states).mpr (allStates z)
    have isX {z : S} (hz : List.Mem z (List.cons x List.nil)) : Eq z x :=
      (List.mem_cons.mp hz).elim (fun same => same) (fun no => False.elim (List.not_mem_nil no))
    (ambiguity_splits step cost eqB (same := fun x y => Eq (cost x action) (cost y action))
      (differ := fun x y => Not (Eq (cost x action) (cost y action))) action
      (fun a => single a action) (fun _ _ _ _ _ _ _ same => same)
      (fun _ _ _ _ _ _ _ different => different) h x y found).elim fun m hm =>
    replayAmbiguityWithin_mono step cost eqB (Nat.pred_le_pred
      (length_of_first_differences code (kept := List.cons x List.nil)
        (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)) m.succ states
        (fun z _ => listed z) (fun d hd => (splitsAfter_all _ _ _ m x y hm.right d
          (Nat.le_of_succ_le_succ hd)).elim fun a ha => ha.elim fun b hab =>
          have first : FirstDifferenceAt code d a b := splitsAfter_first (follow step action)
            _ _ (label := fun z => cost z action) (fun _ _ same => same)
            (fun _ _ different => different) d a b hab
          Exists.intro a (Exists.intro b (And.intro (listed a) (And.intro (listed b)
            (And.intro first (fun _ _ hz hw toLeft toRight => first.right
              ((toLeft d (Nat.le_refl d)).symm.trans ((congrArg (fun z => code z d)
                ((isX hz).trans (isX hw).symm)).trans (toRight d (Nat.le_refl d))))))))))))
      hm.left
  Nat.casesOn (motive := fun h => replayAmbiguityWithin step cost eqB x y h →
      replayAmbiguityWithin step cost eqB x y states.length.pred) h
    (fun none => False.elim (zero_budget_no_ambiguity step cost eqB x y none))
    (fun _ found => (replayAmbiguityWithin_succ_cases step cost eqB found).elim
      fun entry _ => run entry.fst) found

/-- With at most one action and `n` listed states, if some record is ambiguous for the allowed
    starts, one of length at most `n - 1` is, for the same two starts. -/
theorem one_action_allowed_ambiguity_within (single : ∀ a b : A, Eq a b) (states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    {allowed : S → Prop} {h : Nat}
    (found : allowedReplayAmbiguityWithin step cost eqB allowed h) :
    allowedReplayAmbiguityWithin step cost eqB allowed states.length.pred :=
  found.elim fun x hx => hx.elim fun y hy => Exists.intro x (Exists.intro y
    (And.intro hy.left (And.intro hy.right.left
      (one_action_ambiguity_within step cost eqB single states allStates hy.right.right))))

/-- With at most one action and `n` listed states, an exact decoder exists if and only if one is
    correct on all records of length at most `n - 1`. No test for equality of states or readings is
    needed. -/
theorem one_action_exact_decoder_iff_through (single : ∀ a b : A, Eq a b) (starts states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x))) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (HasArchiveDecoderThrough step cost eqB starts states.length.pred Nat.zero) :=
  exact_archive_decoder_iff_through step cost eqB starts (fun none _ found =>
    none (one_action_allowed_ambiguity_within step cost eqB single states allStates found))

/-- For a system with one action and `n` listed states, either an exact decoder exists, or two
    runs from allowed starts have the same record and different costs. In the second case the
    record can be taken shortest, and its length `L` satisfies `1 ≤ L ≤ n - 1`. -/
theorem one_action_decoder_or_short_ambiguity (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y))
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (action : A) (only : ∀ a, Eq a action) (starts states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x))) :
    Or (HasExactArchiveDecoder step cost eqB starts)
      (Exists (fun hit : ArchiveMismatch A B =>
        And (archiveMismatchReplays step cost eqB starts hit)
          (And (Nat.le Nat.one hit.archive.length)
            (And (Nat.le hit.archive.length states.length.pred)
              (Not (allowedReplayAmbiguityWithin step cost eqB
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                hit.archive.length.pred)))))) :=
  exact_archive_decoder_or_ambiguity_through step cost eqB eqS stateSound readingSound
    (List.cons action List.nil) starts states
    (fun a => Exists.intro Nat.zero (congrArg Option.some (only a).symm)) allStates
    (fun _ found => one_action_allowed_ambiguity_within step cost eqB
      (fun a b => (only a).trans (only b).symm) states allStates found)

end Bound

end Omega.Computability
