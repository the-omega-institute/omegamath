/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockListing
public import OmegaMath.Computability.ArchiveClockRecovery
import all OmegaMath.Computability.ArchiveClock
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch

/-! Omega original.

Two replays of one record with different costs, taken apart and put together one action at a time.
The comparison of readings is arbitrary throughout.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
universe u v w
variable {S : Type u} {A : Type v} {B : Type w}
variable (step : S → A → Option (PProd S B)) (cost : S → A → Int) (eqB : B → B → Bool)

/-- The record replays from both states and the two costs differ. -/
def archiveReplaysDiffer (record : List (PProd A B)) (x y : S) : Prop :=
  Exists (fun a : Int => Exists (fun b : Int =>
    And (Eq (replayArchiveClock step cost eqB record x) (Option.some a))
      (And (Eq (replayArchiveClock step cost eqB record y) (Option.some b)) (Not (Eq a b)))))

/-- The entry is legal in state `x`, leads to `next` and shows the recorded reading. -/
def archiveEntryLeads (x : S) (entry : PProd A B) (next : PProd S B) : Prop :=
  And (Eq (step x entry.fst) (Option.some next)) (Eq (eqB next.snd entry.snd) Bool.true)

private theorem acceptedReading {test : Bool} {rest : Option Int} {total : Int}
    (h : Eq (Bool.rec (motive := fun _ => Option Int) Option.none rest test) (Option.some total)) :
    And (Eq test Bool.true) (Eq rest (Option.some total)) :=
  Bool.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => Option Int) Option.none rest t)
      (Option.some total) → And (Eq t Bool.true) (Eq rest (Option.some total)))
    (fun h => False.elim (noReplayAtMissingStart total h)) (fun h => And.intro rfl h) test h

/-- A replay of a nonempty record is a legal first step with the recorded reading, followed by a
    replay of the rest. -/
theorem replayArchiveClock_cons_iff (entry : PProd A B) (rest : List (PProd A B)) (x : S)
    (total : Int) :
    Iff (Eq (replayArchiveClock step cost eqB (List.cons entry rest) x) (Option.some total))
      (Exists (fun next : PProd S B => And (archiveEntryLeads step eqB x entry next)
        (Exists (fun tail : Int =>
          And (Eq (replayArchiveClock step cost eqB rest next.fst) (Option.some tail))
            (Eq total ((cost x entry.fst).add tail)))))) :=
  let after := fun (next : PProd S B) =>
    Option.map (cost x entry.fst).add (replayArchiveClock step cost eqB rest next.fst)
  let onward := fun (next : PProd S B) =>
    Bool.rec (motive := fun _ => Option Int) Option.none (after next) (eqB next.snd entry.snd)
  let run := fun (found : Option (PProd S B)) =>
    Option.casesOn (motive := fun _ => Option Int) found Option.none onward
  Iff.intro
    (fun h => (Option.casesOn (motive := fun found => Eq (step x entry.fst) found →
        Eq (run found) (Option.some total) →
        Exists (fun next : PProd S B => And (archiveEntryLeads step eqB x entry next)
          (Exists (fun tail : Int =>
            And (Eq (replayArchiveClock step cost eqB rest next.fst) (Option.some tail))
              (Eq total ((cost x entry.fst).add tail)))))) (step x entry.fst)
      (fun _ no => False.elim (noReplayAtMissingStart total no))
      (fun next legal go =>
        let parts := acceptedReading go
        Exists.intro next (And.intro (And.intro legal parts.left)
          ((mapped_cost_iff _ total _).mp parts.right)))) rfl h)
    (fun h => h.elim fun next found =>
      have go : Eq (onward next) (after next) := congrArg
        (Bool.rec (motive := fun _ => Option Int) Option.none (after next)) found.left.right
      (congrArg run found.left.left).trans
        (go.trans ((mapped_cost_iff _ total _).mpr found.right)))

/-- The empty record has equal costs. -/
theorem archiveReplaysDiffer_nil {x y : S}
    (h : archiveReplaysDiffer step cost eqB List.nil x y) : False :=
  h.elim fun _ ha => ha.elim fun _ h => h.right.right
    (congrArg (fun o : Option Int => o.getD Int.zero) (h.left.symm.trans h.right.left))

/-- The two replays can be exchanged. -/
theorem archiveReplaysDiffer_symm {record : List (PProd A B)} {x y : S}
    (h : archiveReplaysDiffer step cost eqB record x y) :
    archiveReplaysDiffer step cost eqB record y x :=
  h.elim fun a ha => ha.elim fun b h => Exists.intro b (Exists.intro a
    (And.intro h.right.left (And.intro h.left (fun same => h.right.right same.symm))))

/-- A record replays with different costs only from different states. -/
theorem archiveReplaysDiffer_ne {record : List (PProd A B)} {x y : S}
    (h : archiveReplaysDiffer step cost eqB record x y) : Not (Eq x y) :=
  fun same => h.elim fun a ha => ha.elim fun _ h => h.right.right
    (congrArg (fun o : Option Int => o.getD a) (h.left.symm.trans
      ((congrArg (replayArchiveClock step cost eqB record) same).trans h.right.left)))

/-- One entry with different costs already distinguishes two states. -/
theorem archiveReplaysDiffer_single {x y : S} {entry : PProd A B} {l r : PProd S B}
    (hl : archiveEntryLeads step eqB x entry l) (hr : archiveEntryLeads step eqB y entry r)
    (different : Not (Eq (cost x entry.fst) (cost y entry.fst))) :
    archiveReplaysDiffer step cost eqB (List.cons entry List.nil) x y :=
  let replays := fun (z : S) (next : PProd S B) (h : archiveEntryLeads step eqB z entry next) =>
    (replayArchiveClock_cons_iff step cost eqB entry List.nil z _).mpr
      (Exists.intro next (And.intro h (Exists.intro Int.zero (And.intro rfl rfl))))
  Exists.intro _ (Exists.intro _ (And.intro (replays x l hl) (And.intro (replays y r hr)
    (fun same => different ((Int.add_zero _).symm.trans (same.trans (Int.add_zero _)))))))

private theorem equalCosts_or_not (a b : Int) : Or (Eq a b) (Not (Eq a b)) :=
  (Bool.rec (motive := fun t => Eq (sameArchiveCost a b) t → Or (Eq a b) (Not (Eq a b)))
    (fun no => Or.inr (fun same => falseDoesNotEqualTrue
      (no.symm.trans ((sameArchiveCost_iff a b).mpr same))))
    (fun yes => Or.inl ((sameArchiveCost_iff a b).mp yes)) (sameArchiveCost a b)) rfl

/-- A synchronous step of equal cost can be put in front of two replays with different costs. -/
theorem archiveReplaysDiffer_cons {x y : S} {entry : PProd A B} {l r : PProd S B}
    {rest : List (PProd A B)} (hl : archiveEntryLeads step eqB x entry l)
    (hr : archiveEntryLeads step eqB y entry r) (same : Eq (cost x entry.fst) (cost y entry.fst))
    (h : archiveReplaysDiffer step cost eqB rest l.fst r.fst) :
    archiveReplaysDiffer step cost eqB (List.cons entry rest) x y :=
  h.elim fun a ha => ha.elim fun b h =>
    Exists.intro ((cost x entry.fst).add a) (Exists.intro ((cost y entry.fst).add b) (And.intro
      ((replayArchiveClock_cons_iff step cost eqB entry rest x _).mpr
        (Exists.intro l (And.intro hl (Exists.intro a (And.intro h.left rfl)))))
      (And.intro ((replayArchiveClock_cons_iff step cost eqB entry rest y _).mpr
        (Exists.intro r (And.intro hr (Exists.intro b (And.intro h.right.left rfl)))))
        (fun total => h.right.right (Int.add_left_cancel
          (Eq.subst (motive := fun c : Int => Eq (c.add a) ((cost y entry.fst).add b)) same
            total))))))

/-- If a nonempty record replays from two states with different costs, its first entry is legal
    in both, and either it has different costs there, or equal costs and the rest of the record
    replays from the two next states with different costs. -/
theorem archiveReplaysDiffer_cases {x y : S} {entry : PProd A B} {rest : List (PProd A B)}
    (h : archiveReplaysDiffer step cost eqB (List.cons entry rest) x y) :
    Exists (fun l : PProd S B => Exists (fun r : PProd S B =>
      And (archiveEntryLeads step eqB x entry l) (And (archiveEntryLeads step eqB y entry r)
        (Or (Not (Eq (cost x entry.fst) (cost y entry.fst)))
          (And (Eq (cost x entry.fst) (cost y entry.fst))
            (archiveReplaysDiffer step cost eqB rest l.fst r.fst)))))) :=
  h.elim fun a ha => ha.elim fun b h =>
  ((replayArchiveClock_cons_iff step cost eqB entry rest x a).mp h.left).elim fun l hl =>
  ((replayArchiveClock_cons_iff step cost eqB entry rest y b).mp h.right.left).elim fun r hr =>
  hl.right.elim fun p hp => hr.right.elim fun q hq =>
  Exists.intro l (Exists.intro r (And.intro hl.left (And.intro hr.left
    ((equalCosts_or_not (cost x entry.fst) (cost y entry.fst)).elim
      (fun same => Or.inr (And.intro same (Exists.intro p (Exists.intro q (And.intro hp.left
        (And.intro hq.left (fun tails => h.right.right (hp.right.trans
          ((congrArg (cost x entry.fst).add tails).trans ((congrArg (fun c : Int => c.add q)
            same).trans hq.right.symm))))))))))
      Or.inl))))

/-- An ambiguity within a bound is a record of at most that length that replays with different
    costs. -/
theorem replayAmbiguityWithin_iff (x y : S) (h : Nat) :
    Iff (replayAmbiguityWithin step cost eqB x y h)
      (Exists (fun record : List (PProd A B) =>
        And (Nat.le record.length h) (archiveReplaysDiffer step cost eqB record x y))) :=
  Iff.intro
    (fun found => found.elim fun record hr => hr.elim fun a ha => ha.elim fun b h =>
      Exists.intro record (And.intro h.left (Exists.intro a (Exists.intro b h.right))))
    (fun found => found.elim fun record hr => hr.right.elim fun a ha => ha.elim fun b h =>
      Exists.intro record (Exists.intro a (Exists.intro b (And.intro hr.left h))))

/-- A larger bound admits every ambiguity of a smaller one. -/
theorem replayAmbiguityWithin_mono {x y : S} {h k : Nat} (le : Nat.le h k)
    (found : replayAmbiguityWithin step cost eqB x y h) :
    replayAmbiguityWithin step cost eqB x y k :=
  found.elim fun record hr => hr.elim fun a ha => ha.elim fun b h =>
    Exists.intro record (Exists.intro a (Exists.intro b
      (And.intro (Nat.le_trans h.left le) h.right)))

/-- The two states of an ambiguity can be exchanged. -/
theorem replayAmbiguityWithin_symm {x y : S} {h : Nat}
    (found : replayAmbiguityWithin step cost eqB x y h) :
    replayAmbiguityWithin step cost eqB y x h :=
  ((replayAmbiguityWithin_iff step cost eqB x y h).mp found).elim fun record hr =>
    (replayAmbiguityWithin_iff step cost eqB y x h).mpr (Exists.intro record
      (And.intro hr.left (archiveReplaysDiffer_symm step cost eqB hr.right)))

/-- One entry with different costs is an ambiguity of length one. -/
theorem replayAmbiguityWithin_single {x y : S} {entry : PProd A B} {l r : PProd S B}
    (hl : archiveEntryLeads step eqB x entry l) (hr : archiveEntryLeads step eqB y entry r)
    (different : Not (Eq (cost x entry.fst) (cost y entry.fst))) :
    replayAmbiguityWithin step cost eqB x y Nat.zero.succ :=
  (replayAmbiguityWithin_iff step cost eqB x y _).mpr (Exists.intro (List.cons entry List.nil)
    (And.intro (Nat.le_refl _) (archiveReplaysDiffer_single step cost eqB hl hr different)))

/-- A synchronous step of equal cost in front of an ambiguity costs one more action. -/
theorem replayAmbiguityWithin_cons {x y : S} {entry : PProd A B} {l r : PProd S B} {h : Nat}
    (hl : archiveEntryLeads step eqB x entry l) (hr : archiveEntryLeads step eqB y entry r)
    (same : Eq (cost x entry.fst) (cost y entry.fst))
    (found : replayAmbiguityWithin step cost eqB l.fst r.fst h) :
    replayAmbiguityWithin step cost eqB x y h.succ :=
  ((replayAmbiguityWithin_iff step cost eqB l.fst r.fst h).mp found).elim fun record hw =>
    (replayAmbiguityWithin_iff step cost eqB x y _).mpr (Exists.intro (List.cons entry record)
      (And.intro (Nat.succ_le_succ hw.left)
        (archiveReplaysDiffer_cons step cost eqB hl hr same hw.right)))

/-- The first step of an ambiguity already has different costs, or the rest of the record is an
    ambiguity of the two next states that is one action shorter. -/
theorem replayAmbiguityWithin_succ_cases {x y : S} {h : Nat}
    (found : replayAmbiguityWithin step cost eqB x y h.succ) :
    Exists (fun entry : PProd A B => Exists (fun l : PProd S B => Exists (fun r : PProd S B =>
      And (archiveEntryLeads step eqB x entry l) (And (archiveEntryLeads step eqB y entry r)
        (Or (Not (Eq (cost x entry.fst) (cost y entry.fst)))
          (And (Eq (cost x entry.fst) (cost y entry.fst))
            (replayAmbiguityWithin step cost eqB l.fst r.fst h))))))) :=
  ((replayAmbiguityWithin_iff step cost eqB x y _).mp found).elim fun record hr =>
  (List.casesOn (motive := fun record => Nat.le record.length h.succ →
      archiveReplaysDiffer step cost eqB record x y → Exists (fun entry : PProd A B =>
      Exists (fun l : PProd S B => Exists (fun r : PProd S B =>
        And (archiveEntryLeads step eqB x entry l) (And (archiveEntryLeads step eqB y entry r)
          (Or (Not (Eq (cost x entry.fst) (cost y entry.fst)))
            (And (Eq (cost x entry.fst) (cost y entry.fst))
              (replayAmbiguityWithin step cost eqB l.fst r.fst h)))))))) record
    (fun _ none => False.elim (archiveReplaysDiffer_nil step cost eqB none))
    (fun entry rest short differ => (archiveReplaysDiffer_cases step cost eqB differ).elim
      fun l hl => hl.elim fun r hh => Exists.intro entry (Exists.intro l (Exists.intro r
        (And.intro hh.left (And.intro hh.right.left (hh.right.right.elim Or.inl
          (fun equal => Or.inr (And.intro equal.left
            ((replayAmbiguityWithin_iff step cost eqB l.fst r.fst h).mpr (Exists.intro rest
              (And.intro (Nat.le_of_succ_le_succ short) equal.right)))))))))))) hr.left hr.right

/-- A larger bound admits every ambiguity of a smaller one between allowed starts. -/
theorem allowedReplayAmbiguityWithin_mono {allowed : S → Prop} {h k : Nat} (le : Nat.le h k)
    (found : allowedReplayAmbiguityWithin step cost eqB allowed h) :
    allowedReplayAmbiguityWithin step cost eqB allowed k :=
  found.elim fun x hx => hx.elim fun y hy => Exists.intro x (Exists.intro y
    (And.intro hy.left (And.intro hy.right.left
      (replayAmbiguityWithin_mono step cost eqB le hy.right.right))))

/-- If no record shorter than `l` is ambiguous and some record of length at most `h` is, then `l`
    is at most `h`. -/
theorem shortest_le_of_ambiguityWithin {allowed : S → Prop} {l h : Nat}
    (shortest : Not (allowedReplayAmbiguityWithin step cost eqB allowed l.pred))
    (found : allowedReplayAmbiguityWithin step cost eqB allowed h) : Nat.le l h :=
  (Omega.Arithmetic.le_or_lt l h).elim (fun fits => fits) (fun over => False.elim (shortest
    (allowedReplayAmbiguityWithin_mono step cost eqB (Nat.pred_le_pred over) found)))

/-- A reported mismatch is an ambiguity between allowed starts of the length of its record. -/
theorem archiveMismatchReplays_ambiguity {starts : List S} {hit : ArchiveMismatch A B}
    (h : archiveMismatchReplays step cost eqB starts hit) :
    allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
      hit.archive.length :=
  h.elim fun x hx => hx.elim fun y hy => hy.elim fun a ha => ha.elim fun b runs =>
    Exists.intro x (Exists.intro y (And.intro (Exists.intro hit.leftStart runs.left)
      (And.intro (Exists.intro hit.rightStart runs.right.left)
        (Exists.intro hit.archive (Exists.intro a (Exists.intro b
          (And.intro (Nat.le_refl _) runs.right.right)))))))

/-! ### Decoders and bounds on the length of an ambiguous record -/

/-- An estimate without error on all records of length at most `h` exists if and only if no record
    of length at most `h` is ambiguous for the allowed starts. -/
theorem archive_decoder_through_zero_iff (starts : List S) (h : Nat) :
    Iff (HasArchiveDecoderThrough step cost eqB starts h Nat.zero)
      (Not (allowedReplayAmbiguityWithin step cost eqB
        (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h)) :=
  (archive_decoder_through_iff step cost eqB starts h Nat.zero).trans (Iff.intro
    (fun close found => found.elim fun x hx => hx.elim fun y hy => hy.left.elim fun i hi =>
      hy.right.left.elim fun j hj => hy.right.right.elim fun record hr => hr.elim fun a ha =>
      ha.elim fun b hb => hb.right.right.right (Int.le_antisymm
        (Int.le_of_sub_nonpos (close i j x y hi hj record hb.left a b hb.right.left
          hb.right.right.left))
        (Int.le_of_sub_nonpos (close j i y x hj hi record hb.left b a hb.right.right.left
          hb.right.left))))
    (fun none i j x y hi hj record short a b ha hb => (equalCosts_or_not a b).elim
      (fun same => Int.sub_nonpos_of_le (Int.le_of_eq same))
      (fun differ => False.elim (none (Exists.intro x (Exists.intro y (And.intro
        (Exists.intro i hi) (And.intro (Exists.intro j hj) (Exists.intro record (Exists.intro a
          (Exists.intro b (And.intro short (And.intro ha (And.intro hb differ))))))))))))))

/-- An exact decoder exists if and only if no record is ambiguous for the allowed starts. -/
theorem exact_archive_decoder_iff_no_ambiguity (starts : List S) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (∀ h, Not (allowedReplayAmbiguityWithin step cost eqB
        (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h)) :=
  (exact_archive_decoder_iff step cost eqB starts).trans (Iff.intro
    (fun agree _ found => found.elim fun x hx => hx.elim fun y hy => hy.left.elim fun i hi =>
      hy.right.left.elim fun j hj => hy.right.right.elim fun record hr => hr.elim fun a ha =>
      ha.elim fun b hb => hb.right.right.right
        (agree i j x y hi hj record a b hb.right.left hb.right.right.left))
    (fun none i j x y hi hj record a b ha hb => (equalCosts_or_not a b).elim (fun same => same)
      (fun differ => False.elim (none record.length (Exists.intro x (Exists.intro y (And.intro
        (Exists.intro i hi) (And.intro (Exists.intro j hj) (Exists.intro record (Exists.intro a
          (Exists.intro b (And.intro (Nat.le_refl _) (And.intro ha
            (And.intro hb differ))))))))))))))

/-- The run from the listed start at a position, on a given record: its cost, or nothing if there is
    no such start or the record does not fit. -/
def archiveStartReplay (starts : List S) (record : List (PProd A B)) (i : Nat) : Option Int :=
  Option.bind (archiveStartAt starts i) (replayArchiveClock step cost eqB record)

private theorem archiveStartReplay_run {starts : List S} {record : List (PProd A B)} {i : Nat}
    {total : Int} (h : Eq (archiveStartReplay step cost eqB starts record i) (Option.some total)) :
    Exists (fun x => And (Eq (archiveStartAt starts i) (Option.some x))
      (Eq (replayArchiveClock step cost eqB record x) (Option.some total))) :=
  (Option.casesOn (motive := fun o => Eq (archiveStartAt starts i) o →
      Eq (Option.bind o (replayArchiveClock step cost eqB record)) (Option.some total) →
      Exists (fun x => And (Eq (archiveStartAt starts i) (Option.some x))
        (Eq (replayArchiveClock step cost eqB record x) (Option.some total))))
    (archiveStartAt starts i) (fun _ no => False.elim (noReplayAtMissingStart total no))
    (fun x hx run => Exists.intro x (And.intro hx run))) rfl h

/-- It is enough to test the decoder that replays the record from every listed start and returns
    the cost of the last run that fits. Some estimate is without error on all records of length at
    most `h` if and only if this decoder returns the cost of every run with such a record. -/
theorem archive_decoder_through_zero_iff_replay (starts : List S) (h : Nat) :
    Iff (HasArchiveDecoderThrough step cost eqB starts h Nat.zero)
      (∀ record, Nat.le record.length h → ∀ total,
        archivePossibleCost step cost eqB starts record total →
          Eq (recoverFiniteArchive (archiveStartReplay step cost eqB starts) starts.length record)
            (Option.some total)) :=
  (archive_decoder_through_zero_iff step cost eqB starts h).trans (Iff.intro
    (fun none record short total possible => possible.elim fun i hi => hi.elim fun _ hx =>
      (recoverFiniteArchive_correct_iff
        (fun _ : Unit => archiveStartReplay step cost eqB starts record) starts.length).mpr
        (fun _ i j a b _ _ ha hb => (archiveStartReplay_run step cost eqB ha).elim fun x hx =>
          (archiveStartReplay_run step cost eqB hb).elim fun y hy => (equalCosts_or_not a b).elim
            (fun same => same)
            (fun differ => False.elim (none (Exists.intro x (Exists.intro y (And.intro
              (Exists.intro i hx.left) (And.intro (Exists.intro j hy.left)
                (Exists.intro record (Exists.intro a (Exists.intro b (And.intro short
                  (And.intro hx.right (And.intro hy.right differ)))))))))))))
        Unit.unit i total (archiveStartAt_lt_length starts i hx.left)
        ((congrArg (fun o : Option S => o.bind (replayArchiveClock step cost eqB record))
          hx.left).trans hx.right))
    (fun right found => found.elim fun x hx => hx.elim fun y hy => hy.left.elim fun i hi =>
      hy.right.left.elim fun j hj => hy.right.right.elim fun record hr => hr.elim fun a ha =>
      ha.elim fun b hb => hb.right.right.right (congrArg (fun o : Option Int => o.getD a)
        ((right record hb.left a (Exists.intro i (Exists.intro x
          (And.intro hi hb.right.left)))).symm.trans
          (right record hb.left b (Exists.intro j (Exists.intro y
            (And.intro hj hb.right.right.left))))))))

/-- If the records of length at most `h` can only be free of ambiguity when all records are, a
    finite test decides exact recovery: an exact decoder exists if and only if one is correct on all
    records of length at most `h`. -/
theorem exact_archive_decoder_iff_through (starts : List S) {h : Nat}
    (enough : Not (allowedReplayAmbiguityWithin step cost eqB
        (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h) →
      ∀ l, Not (allowedReplayAmbiguityWithin step cost eqB
        (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) l)) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (HasArchiveDecoderThrough step cost eqB starts h Nat.zero) :=
  Iff.intro
    (fun exact => (archive_decoder_through_zero_iff step cost eqB starts h).mpr
      ((exact_archive_decoder_iff_no_ambiguity step cost eqB starts).mp exact h))
    (fun through => (exact_archive_decoder_iff_no_ambiguity step cost eqB starts).mpr
      (enough ((archive_decoder_through_zero_iff step cost eqB starts h).mp through)))

/-- If an ambiguity, whenever there is one, already occurs within length `h`, then for finitely
    many states and actions either an exact decoder exists, or a shortest record with two different
    costs is found, and its length is between `1` and `h`. -/
theorem exact_archive_decoder_or_ambiguity_through (eqS : S → S → Bool)
    (stateSound : ∀ x y, Iff (Eq (eqS x y) Bool.true) (Eq x y))
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (actions : List A) (starts states : List S)
    (allActions : ∀ a, Exists (fun i => Eq (archiveStartAt actions i) (Option.some a)))
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x))) {h : Nat}
    (short : ∀ l, allowedReplayAmbiguityWithin step cost eqB
        (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) l →
      allowedReplayAmbiguityWithin step cost eqB
        (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h) :
    Or (HasExactArchiveDecoder step cost eqB starts)
      (Exists (fun hit : ArchiveMismatch A B =>
        And (archiveMismatchReplays step cost eqB starts hit)
          (And (Nat.le Nat.one hit.archive.length)
            (And (Nat.le hit.archive.length h)
              (Not (allowedReplayAmbiguityWithin step cost eqB
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                hit.archive.length.pred)))))) :=
  (exact_archive_decoder_or_short_ambiguity step cost eqB eqS stateSound readingSound
    actions starts states allActions allStates).elim Or.inl
    (fun found => found.elim fun hit hh => Or.inr (Exists.intro hit (And.intro hh.left (And.intro
      hh.right.left (And.intro
        (shortest_le_of_ambiguityWithin step cost eqB hh.right.right.right
          (short _ (archiveMismatchReplays_ambiguity step cost eqB hh.left)))
        hh.right.right.right)))))

end Omega.Computability
