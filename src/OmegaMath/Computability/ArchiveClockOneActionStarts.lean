/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockOneAction
public import OmegaMath.Computability.ArchiveClockLine
import all OmegaMath.Computability.ArchiveClockApproximation
import all OmegaMath.Computability.ArchiveClockSearch
import all OmegaMath.Computability.ArchiveClockWitness
import all OmegaMath.Computability.ArchiveClockAmbiguity
import all OmegaMath.Computability.ArchiveClockOneAction

/-! Omega original.

With a single action, possibly illegal in some states, and `k` allowed starts among `n` listed
states, the shortest ambiguous record has length at most `n - k + 1`, and this is attained for all
`2 ≤ k ≤ n`. Here equal readings must be the same reading.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
open Omega.FiniteOrbit (orbit)
universe u v w

section Bound
variable {S : Type u} {A : Type v} {B : Type w}
variable (step : S → A → Option (PProd S B)) (cost : S → A → Int) (eqB : B → B → Bool)

/-- What one action shows in a state: its reading and its cost, or nothing if it is illegal. -/
private def shown (action : A) (x : S) : Option (PProd B Int) :=
  Option.map (fun next => ⟨next.snd, cost x action⟩) (step x action)

private def bothShow (u v : Option (PProd B Int)) : Prop :=
  Exists (fun p => And (Eq u (Option.some p)) (Eq v (Option.some p)))

/-- The same reading with different costs. -/
private def costsDiffer (u v : Option (PProd B Int)) : Prop :=
  Exists (fun b : B => Exists (fun c : Int => Exists (fun d : Int =>
    And (Eq u (Option.some ⟨b, c⟩)) (And (Eq v (Option.some ⟨b, d⟩)) (Not (Eq c d))))))

private abbrev splits (action : A) : Nat → S → S → Prop :=
  splitsAfter (follow step action) (fun x y => bothShow (shown step cost action x)
    (shown step cost action y)) (fun x y => costsDiffer (shown step cost action x)
    (shown step cost action y))

private theorem shown_entry {action : A} {x : S} {entry : PProd A B} {next : PProd S B}
    (only : Eq entry.fst action)
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (h : archiveEntryLeads step eqB x entry next) :
    Eq (shown step cost action x) (Option.some ⟨entry.snd, cost x action⟩) :=
  (congrArg (Option.map (fun next : PProd S B => PProd.mk next.snd (cost x action)))
    (Eq.subst (motive := fun a => Eq (step x a) (Option.some next)) only h.left)).trans
    (congrArg (fun b => Option.some (PProd.mk b (cost x action)))
      ((readingSound next.snd entry.snd).mp h.right))

private theorem shown_legal {action : A} {x : S} {p : PProd B Int}
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (h : Eq (shown step cost action x) (Option.some p)) :
    Exists (fun next : PProd S B => And (archiveEntryLeads step eqB x ⟨action, p.fst⟩ next)
      (Eq (cost x action) p.snd)) :=
  (Option.casesOn (motive := fun o => Eq (step x action) o →
      Eq (Option.map (fun next : PProd S B => PProd.mk next.snd (cost x action)) o)
        (Option.some p) → Exists (fun next : PProd S B =>
          And (archiveEntryLeads step eqB x ⟨action, p.fst⟩ next) (Eq (cost x action) p.snd)))
    (step x action)
    (fun _ no => False.elim (noReplayAtMissingStart p no))
    (fun next legal h =>
      have same : Eq (PProd.mk next.snd (cost x action)) p :=
        congrArg (fun o : Option (PProd B Int) => o.getD p) h
      Exists.intro next (And.intro (And.intro legal
        ((readingSound next.snd p.fst).mpr (congrArg PProd.fst same))) (congrArg PProd.snd same))))
    rfl h

/-- Two states that split after `m` steps have an ambiguity of length `m + 1`. -/
private theorem splits_ambiguity (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (action : A) (m : Nat) : ∀ x y, splits step cost action m x y →
      replayAmbiguityWithin step cost eqB x y m.succ :=
  Nat.rec (motive := fun m => ∀ x y, splits step cost action m x y →
      replayAmbiguityWithin step cost eqB x y m.succ)
    (fun _ _ h => h.elim fun _ hb => hb.elim fun _ hc => hc.elim fun _ h =>
      (shown_legal step cost eqB readingSound h.left).elim fun _ hl =>
      (shown_legal step cost eqB readingSound h.right.left).elim fun _ hr =>
      replayAmbiguityWithin_single step cost eqB hl.left hr.left (fun same =>
        h.right.right (hl.right.symm.trans (same.trans hr.right))))
    (fun _ ih _ _ h => h.left.elim fun _ hp =>
      (shown_legal step cost eqB readingSound hp.left).elim fun _ hl =>
      (shown_legal step cost eqB readingSound hp.right).elim fun _ hr =>
      replayAmbiguityWithin_cons step cost eqB hl.left hr.left (hl.right.trans hr.right.symm)
        (Eq.subst (motive := fun z => replayAmbiguityWithin step cost eqB z _ _)
          (follow_entry step eqB rfl hl.left)
          (Eq.subst (motive := fun z => replayAmbiguityWithin step cost eqB _ z _)
            (follow_entry step eqB rfl hr.left) (ih _ _ h.right)))) m

/-- States that show the same as two others split in the same way. -/
private theorem splits_transfer (action : A) (d : Nat) : ∀ x y z w, splits step cost action d x y →
    (∀ i, Nat.le i d → Eq (shown step cost action (orbit (follow step action) z i))
      (shown step cost action (orbit (follow step action) x i))) →
    (∀ i, Nat.le i d → Eq (shown step cost action (orbit (follow step action) w i))
      (shown step cost action (orbit (follow step action) y i))) → splits step cost action d z w :=
  let F := follow step action
  let code := fun z i => shown step cost action (orbit F z i)
  have shift (z : S) (i : Nat) : Eq (code (F z) i) (code z i.succ) :=
    congrArg (shown step cost action) (ArchivePeriod.orbit_shift F z i)
  have later {z x : S} {d : Nat} (h : ∀ i, Nat.le i d.succ → Eq (code z i) (code x i)) (i : Nat)
      (hi : Nat.le i d) : Eq (code (F z) i) (code (F x) i) :=
    (shift z i).trans ((h i.succ (Nat.succ_le_succ hi)).trans (shift x i).symm)
  have first {R : Option (PProd B Int) → Option (PProd B Int) → Prop} {x y z w : S}
      (h : R (code x Nat.zero) (code y Nat.zero)) (toLeft : Eq (code z Nat.zero) (code x Nat.zero))
      (toRight : Eq (code w Nat.zero) (code y Nat.zero)) :
      R (code z Nat.zero) (code w Nat.zero) :=
    Eq.subst (motive := fun a => R a _) toLeft.symm
      (Eq.subst (motive := R _) toRight.symm h)
  Nat.rec (motive := fun d => ∀ x y z w, splits step cost action d x y →
      (∀ i, Nat.le i d → Eq (code z i) (code x i)) →
      (∀ i, Nat.le i d → Eq (code w i) (code y i)) → splits step cost action d z w)
    (fun _ _ _ _ h toLeft toRight => first (R := costsDiffer) h
      (toLeft Nat.zero (Nat.le_refl _)) (toRight Nat.zero (Nat.le_refl _)))
    (fun _ ih _ _ _ _ h toLeft toRight => And.intro
      (first (R := bothShow) h.left (toLeft Nat.zero (Nat.zero_le _))
        (toRight Nat.zero (Nat.zero_le _)))
      (ih _ _ _ _ h.right (later toLeft) (later toRight))) d

/-- For one action it is decidable whether two states have an ambiguity within a bound. -/
private theorem ambiguity_or_not (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (action : A) (only : ∀ a, Eq a action) (h : Nat) : ∀ x y,
      Or (replayAmbiguityWithin step cost eqB x y h)
        (Not (replayAmbiguityWithin step cost eqB x y h)) :=
  let Q := fun h x y => Or (replayAmbiguityWithin step cost eqB x y h)
    (Not (replayAmbiguityWithin step cost eqB x y h))
  have lands {x : S} {entry : PProd A B} {l : PProd S B} (hl : archiveEntryLeads step eqB x entry l)
      {o : Option (PProd S B)} (ho : Eq (step x action) o) : Eq o (Option.some l) :=
    ho.symm.trans (Eq.subst (motive := fun a => Eq (step x a) (Option.some l)) (only entry.fst)
      hl.left)
  have state {l l' : PProd S B} (h : Eq (Option.some l) (Option.some l')) : Eq l l' :=
    congrArg (fun o : Option (PProd S B) => o.getD l) h
  Nat.rec (motive := fun h => ∀ x y, Q h x y)
    (fun x y => Or.inr (zero_budget_no_ambiguity step cost eqB x y))
    (fun h ih x y =>
      have refuse (no : ∀ entry l r, archiveEntryLeads step eqB x entry l →
          archiveEntryLeads step eqB y entry r → Or (Not (Eq (cost x action) (cost y action)))
            (And (Eq (cost x action) (cost y action))
              (replayAmbiguityWithin step cost eqB l.fst r.fst h)) → False) : Q h.succ x y :=
        Or.inr (fun found => (replayAmbiguityWithin_succ_cases step cost eqB found).elim
          fun entry he => he.elim fun l hl => hl.elim fun r hr => no entry l r hr.left
            hr.right.left (Eq.subst (motive := fun a => Or (Not (Eq (cost x a) (cost y a)))
              (And (Eq (cost x a) (cost y a)) (replayAmbiguityWithin step cost eqB l.fst r.fst h)))
              (only entry.fst) hr.right.right))
      (Option.casesOn (motive := fun o => Eq (step x action) o → Q h.succ x y) (step x action)
        (fun ho => refuse (fun _ l _ hl _ _ => noReplayAtMissingStart l (lands hl ho)))
        (fun l hx => (Option.casesOn (motive := fun o => Eq (step y action) o → Q h.succ x y)
          (step y action)
          (fun ho => refuse (fun _ _ r _ hr _ => noReplayAtMissingStart r (lands hr ho)))
          (fun r hy =>
            (Bool.rec (motive := fun t => Eq (eqB l.snd r.snd) t → Q h.succ x y)
              (fun no => refuse (fun entry l' r' hl hr _ => falseDoesNotEqualTrue
                (no.symm.trans ((readingSound l.snd r.snd).mpr
                  ((congrArg PProd.snd (state (lands hl hx))).trans
                    (((readingSound l'.snd entry.snd).mp hl.right).trans
                      (((readingSound r'.snd entry.snd).mp hr.right).symm.trans
                        (congrArg PProd.snd (state (lands hr hy))).symm)))))))
              (fun yes =>
                have atX : archiveEntryLeads step eqB x ⟨action, r.snd⟩ l := And.intro hx yes
                have atY : archiveEntryLeads step eqB y ⟨action, r.snd⟩ r :=
                  And.intro hy ((readingSound r.snd r.snd).mpr rfl)
                (equalCosts_or_not (cost x action) (cost y action)).elim
                  (fun same => (ih l.fst r.fst).elim
                    (fun found => Or.inl (replayAmbiguityWithin_cons step cost eqB atX atY same
                      found))
                    (fun none => refuse (fun _ _ _ hl hr split => split.elim
                      (fun differ => differ same)
                      (fun found => none (Eq.subst (motive := fun z : PProd S B =>
                          replayAmbiguityWithin step cost eqB z.fst r.fst h)
                        (state (lands hl hx)).symm
                        (Eq.subst (motive := fun z : PProd S B =>
                          replayAmbiguityWithin step cost eqB _ z.fst h)
                          (state (lands hr hy)).symm found.right))))))
                  (fun differ => Or.inl (replayAmbiguityWithin_mono step cost eqB
                    (Nat.succ_le_succ (Nat.zero_le h))
                    (replayAmbiguityWithin_single step cost eqB atX atY differ))))
              (eqB l.snd r.snd)) rfl)) rfl)) rfl) h

private theorem some_or_none {X : Type u} {P : X → Prop} (test : ∀ x, Or (P x) (Not (P x)))
    (l : List X) : Or (Exists (fun x => And (List.Mem x l) (P x)))
      (∀ x, List.Mem x l → Not (P x)) :=
  List.rec (motive := fun l => Or (Exists (fun x => And (List.Mem x l) (P x)))
      (∀ x, List.Mem x l → Not (P x)))
    (Or.inr (fun _ no => False.elim (List.not_mem_nil no)))
    (fun y _ ih => (test y).elim
      (fun yes => Or.inl (Exists.intro y (And.intro (List.mem_cons.mpr (Or.inl rfl)) yes)))
      (fun no => ih.elim
        (fun found => found.elim fun x hx => Or.inl (Exists.intro x
          (And.intro (List.mem_cons.mpr (Or.inr hx.left)) hx.right)))
        (fun none => Or.inr (fun _ hx => (List.mem_cons.mp hx).elim
          (fun here yes => no (Eq.subst (motive := P) here yes)) (none _))))) l

/-- If a pair splits after at least `h` steps and no two of the chosen starts have an ambiguity
    within `h`, there are at least `h` states besides the chosen ones. -/
private theorem chosen_leave_room (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y))
    (action : A) (chosen states : List S) (all : ∀ x, List.Mem x states) (once : chosen.Nodup)
    {h m : Nat} (late : Nat.le h m) {x y : S} (split : splits step cost action m x y)
    (none : ∀ z, List.Mem z chosen → ∀ w, List.Mem w chosen →
      Not (replayAmbiguityWithin step cost eqB z w h)) :
    Nat.le (h.add chosen.length) states.length :=
  length_of_first_differences (fun z i => shown step cost action (orbit (follow step action) z i))
    once h states (fun z _ => all z) (fun d hd => (splitsAfter_all _ _ _ m x y split d
      (Nat.le_trans (Nat.le_of_lt hd) late)).elim fun a ha => ha.elim fun b hab =>
      Exists.intro a (Exists.intro b (And.intro (all a) (And.intro (all b) (And.intro
        (splitsAfter_first (follow step action) _ _ (label := shown step cost action)
          (fun _ _ same => same.elim fun _ hp => hp.left.trans hp.right.symm)
          (fun _ _ differ same => differ.elim fun b hb => hb.elim fun c hc => hc.elim fun _ h =>
            h.right.right (congrArg (fun o : Option (PProd B Int) => (o.getD ⟨b, c⟩).snd)
              (h.left.symm.trans (same.trans h.right.left)))) d a b hab)
        (fun z w hz hw toLeft toRight => none z hz w hw
          (replayAmbiguityWithin_mono step cost eqB hd (splits_ambiguity step cost eqB readingSound
            action d z w (splits_transfer step cost action d a b z w hab toLeft toRight)))))))))

/-- Let `chosen` list `k` different allowed starts of a system with `n` listed states and at most
    one action, possibly illegal in some states. If some record replays from two allowed starts
    with different costs, then some record of length at most `n - k + 1` does, possibly from two
    other allowed starts. The comparison of readings must be equality, and
    `one_action_start_cutoff_needs_equal_readings` is a counterexample for another comparison. With
    `k = 2` and only the two given starts allowed this is the bound `n - 1` for a given pair. -/
theorem one_action_allowed_ambiguity_within_start_cutoff (single : ∀ a b : A, Eq a b)
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y)) (starts chosen states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (chosenAllowed : ∀ i x, Eq (archiveStartAt chosen i) (Option.some x) →
      Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
    (chosenOnce : ∀ i j x, Eq (archiveStartAt chosen i) (Option.some x) →
      Eq (archiveStartAt chosen j) (Option.some x) → Eq i j) {h : Nat}
    (found : allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) h) :
    allowedReplayAmbiguityWithin step cost eqB
      (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
      (states.length.sub chosen.length).succ :=
  let allowed := fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))
  let Within := fun h => allowedReplayAmbiguityWithin step cost eqB allowed h
  have isAllowed {z : S} (hz : List.Mem z chosen) : allowed z :=
    ((archiveStartAt_mem_iff z chosen).mp hz).elim fun i hi => chosenAllowed i z hi
  Nat.rec (motive := fun h => Within h → Within (states.length.sub chosen.length).succ)
    (fun none => none.elim fun x hx => hx.elim fun y hy =>
      False.elim (zero_budget_no_ambiguity step cost eqB x y hy.right.right))
    (fun h ih found => found.elim fun x hx => hx.elim fun y hy =>
      (replayAmbiguityWithin_succ_cases step cost eqB hy.right.right).elim fun entry _ =>
      let action := entry.fst
      let only := fun a => single a action
      (ambiguity_splits step cost eqB (same := fun x y => bothShow (shown step cost action x)
          (shown step cost action y)) (differ := fun x y => costsDiffer
          (shown step cost action x) (shown step cost action y)) action only
        (fun _ y entry _ _ hl hr same => Exists.intro ⟨entry.snd, cost y action⟩ (And.intro
          ((shown_entry step cost eqB (only entry.fst) readingSound hl).trans
            (congrArg (fun c => Option.some (PProd.mk entry.snd c)) same))
          (shown_entry step cost eqB (only entry.fst) readingSound hr)))
        (fun _ _ entry _ _ hl hr different => Exists.intro entry.snd (Exists.intro _
          (Exists.intro _ (And.intro
            (shown_entry step cost eqB (only entry.fst) readingSound hl) (And.intro
              (shown_entry step cost eqB (only entry.fst) readingSound hr) different)))))
        h.succ x y hy.right.right).elim fun m hm =>
      (Omega.Arithmetic.le_or_lt m.succ h).elim
        (fun early => ih (Exists.intro x (Exists.intro y (And.intro hy.left (And.intro
          hy.right.left (replayAmbiguityWithin_mono step cost eqB early hm.left))))))
        (fun late =>
          let pairTest := ambiguity_or_not step cost eqB readingSound action only h
          (some_or_none (P := fun z => Exists (fun w => And (List.Mem w chosen)
              (replayAmbiguityWithin step cost eqB z w h)))
            (fun z => (some_or_none (pairTest z) chosen).elim Or.inl
              (fun none => Or.inr (fun found => found.elim fun w hw =>
                none w hw.left hw.right))) chosen).elim
            (fun found => found.elim fun z hz => hz.right.elim fun w hw =>
              ih (Exists.intro z (Exists.intro w (And.intro (isAllowed hz.left)
                (And.intro (isAllowed hw.left) hw.right)))))
            (fun none => allowedReplayAmbiguityWithin_mono step cost eqB (Nat.succ_le_succ
              (Nat.le_sub_of_add_le (chosen_leave_room step cost eqB readingSound action chosen
                states (fun z => (archiveStartAt_mem_iff z states).mpr (allStates z))
                ((archiveStartAt_nodup_iff chosen).mpr chosenOnce) (Nat.le_of_succ_le_succ late)
                hm.right (fun z hz w hw amb => none z hz (Exists.intro w
                  (And.intro hw amb)))))) found))) h found

/-- Let `chosen` list `k` different allowed starts of a system with `n` listed states and at most
    one action. An exact decoder exists if and only if one is correct on all records of length at
    most `n - k + 1`. Here too the comparison of readings must be equality. -/
theorem one_action_exact_decoder_iff_through_start_cutoff (single : ∀ a b : A, Eq a b)
    (readingSound : ∀ x y, Iff (Eq (eqB x y) Bool.true) (Eq x y)) (starts chosen states : List S)
    (allStates : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
    (chosenAllowed : ∀ i x, Eq (archiveStartAt chosen i) (Option.some x) →
      Exists (fun j => Eq (archiveStartAt starts j) (Option.some x)))
    (chosenOnce : ∀ i j x, Eq (archiveStartAt chosen i) (Option.some x) →
      Eq (archiveStartAt chosen j) (Option.some x) → Eq i j) :
    Iff (HasExactArchiveDecoder step cost eqB starts)
      (HasArchiveDecoderThrough step cost eqB starts (states.length.sub chosen.length).succ
        Nat.zero) :=
  exact_archive_decoder_iff_through step cost eqB starts (fun none _ found =>
    none (one_action_allowed_ambiguity_within_start_cutoff step cost eqB single readingSound starts
      chosen states allStates chosenAllowed chosenOnce found))

end Bound

/-! ### The bound is attained -/

section Fork
open ArchivePeriod (oneActionStep oneActionCost matchesUnit)

/-- `K + 1` resting states and a chain of `N + 1` places. A resting state stays, a place moves one
    place up, and the top place stays. -/
def archiveForkMove {K N : Nat} (s : Sum (ArchiveLine K) (ArchiveLine N)) :
    Sum (ArchiveLine K) (ArchiveLine N) :=
  Sum.casesOn (motive := fun _ => Sum (ArchiveLine K) (ArchiveLine N)) s Sum.inl
    (fun x => archiveRaise x (Sum.inr (archiveLineTop N)) Sum.inr)

/-- The action costs one at the top of the chain and nothing elsewhere. -/
def archiveForkCharge {K N : Nat} (s : Sum (ArchiveLine K) (ArchiveLine N)) : Int :=
  Sum.casesOn (motive := fun _ => Int) s (fun _ => Int.zero)
    (fun x => archiveRaise x Int.one (fun _ => Int.zero))

/-- The allowed starts are the bottom of the chain and all resting states. -/
def archiveForkStarts (K N : Nat) : List (Sum (ArchiveLine K) (ArchiveLine N)) :=
  List.cons (Sum.inr (archiveLineBottom N)) (List.map Sum.inl (archiveLinePlaces K))

/-- All states. -/
def archiveForkStates (K N : Nat) : List (Sum (ArchiveLine K) (ArchiveLine N)) :=
  (List.map Sum.inl (archiveLinePlaces K)).append (List.map Sum.inr (archiveLinePlaces N))

/-- The state has not gone above place `D` of the chain. -/
private def forkLow {K N : Nat} (D : Nat) (s : Sum (ArchiveLine K) (ArchiveLine N)) : Prop :=
  Sum.casesOn (motive := fun _ => Prop) s (fun _ => True) (fun x => Nat.le x.below D)

private theorem forkLow_step {K N D : Nat} (early : Nat.lt D N)
    (s : Sum (ArchiveLine K) (ArchiveLine N)) (low : forkLow D s) :
    And (Eq (archiveForkCharge s) Int.zero) (forkLow D.succ (archiveForkMove s)) :=
  Sum.casesOn (motive := fun s => forkLow D s →
      And (Eq (archiveForkCharge s) Int.zero) (forkLow D.succ (archiveForkMove s))) s
    (fun _ _ => And.intro rfl True.intro)
    (archiveLine_byRaise (P := fun x => Nat.le x.below D → And
        (Eq (archiveForkCharge (K := K) (Sum.inr x)) Int.zero)
        (forkLow D.succ (archiveForkMove (K := K) (Sum.inr x))))
      (fun high => False.elim (Nat.not_le_of_lt early high))
      (fun _ _ _ low => And.intro rfl (Nat.succ_le_succ low))) low

private theorem forkAmbiguity {K N : Nat} (a : ArchiveLine K) (u : Nat) :
    ∀ (b : Nat) (h : Eq (b.add u) N), replayAmbiguityWithin (oneActionStep archiveForkMove)
      (oneActionCost archiveForkCharge) matchesUnit (Sum.inr ⟨b, u, h⟩) (Sum.inl a) u.succ :=
  Nat.rec (motive := fun u => ∀ (b : Nat) (h : Eq (b.add u) N),
      replayAmbiguityWithin (oneActionStep archiveForkMove) (oneActionCost archiveForkCharge)
        matchesUnit (Sum.inr ⟨b, u, h⟩) (Sum.inl a) u.succ)
    (fun _ _ => replayAmbiguityWithin_single (entry := ⟨Unit.unit, Unit.unit⟩) _ _ _
      (And.intro rfl rfl) (And.intro rfl rfl)
      (fun same => Nat.succ_ne_zero Nat.zero (Int.ofNat_inj.mp same)))
    (fun u ih b h => replayAmbiguityWithin_cons (entry := ⟨Unit.unit, Unit.unit⟩) _ _ _
      (And.intro rfl rfl) (And.intro rfl rfl) rfl (ih b.succ ((Nat.succ_add b u).trans h))) u

private theorem rest_ne_place {K N : Nat} {a : ArchiveLine K} {x : ArchiveLine N}
    (same : Eq (Sum.inl a) (Sum.inr x)) : False :=
  Eq.subst (motive := fun s => Sum.casesOn (motive := fun _ => Prop) s (fun _ => True)
    (fun _ => False)) same True.intro

private theorem forkRests_nodup (K N : Nat) :
    (List.map (Sum.inl (β := ArchiveLine N)) (archiveLinePlaces K)).Nodup :=
  listMap_nodup (fun _ _ same => Sum.inl.inj same) (archiveLinePlaces_nodup K)

private theorem forkStates_nodup (K N : Nat) : (archiveForkStates K N).Nodup :=
  listAppend_nodup (forkRests_nodup K N)
    (listMap_nodup (fun _ _ same => Sum.inr.inj same) (archiveLinePlaces_nodup N))
    (fun _ ha _ hb same => (listMap_mem_iff.mp ha).elim fun _ hx => (listMap_mem_iff.mp hb).elim
      fun _ hy => rest_ne_place (hx.right.trans (same.trans hy.right.symm)))

private theorem forkStarts_nodup (K N : Nat) : (archiveForkStarts K N).Nodup :=
  List.nodup_cons.mpr (And.intro (fun again => (listMap_mem_iff.mp again).elim
    fun _ hx => rest_ne_place hx.right) (forkRests_nodup K N))

/-- The fork with `k = K + 2` allowed starts and `n = k + N` states has a shortest ambiguous record
    of length exactly `N + 1`. -/
theorem archive_fork_shortest (K N : Nat) :
    let Within := allowedReplayAmbiguityWithin (oneActionStep (archiveForkMove (K := K) (N := N)))
      (oneActionCost archiveForkCharge) matchesUnit (fun x => Exists (fun i =>
        Eq (archiveStartAt (archiveForkStarts K N) i) (Option.some x)))
    And (Within N.succ) (Not (Within N)) :=
  have starts (s : Sum (ArchiveLine K) (ArchiveLine N))
      (h : Exists (fun i => Eq (archiveStartAt (archiveForkStarts K N) i) (Option.some s))) :
      forkLow Nat.zero s :=
    (List.mem_cons.mp ((archiveStartAt_mem_iff s _).mpr h)).elim
      (fun here => Eq.subst (motive := forkLow Nat.zero) here.symm (Nat.le_refl Nat.zero))
      (fun later => (listMap_mem_iff.mp later).elim fun _ hx =>
        Eq.subst (motive := forkLow Nat.zero) hx.right True.intro)
  And.intro
    (Exists.intro (Sum.inr (archiveLineBottom N)) (Exists.intro (Sum.inl (archiveLineBottom K))
      (And.intro (Exists.intro Nat.zero rfl) (And.intro
        ((archiveStartAt_mem_iff _ _).mp (List.mem_cons.mpr (Or.inr
          (listMap_mem_iff.mpr (Exists.intro _ (And.intro (archiveLinePlaces_mem _) rfl))))))
        (forkAmbiguity (archiveLineBottom K) N Nat.zero (Nat.zero_add N))))))
    (noReplayAmbiguityWithin_of_depthCoverage _ _ matchesUnit archiveUnitReading_iff _ N
      (fun D x y => And (forkLow D x) (forkLow D y))
      (fun x y hx hy => And.intro (starts x hx) (starts y hy))
      (fun _ x y _ _ _ early low hl hr _ =>
        let left := forkLow_step early x low.left
        let right := forkLow_step early y low.right
        have next {z : Sum (ArchiveLine K) (ArchiveLine N)} {c : PProd _ Unit}
            (h : Eq (oneActionStep archiveForkMove z Unit.unit) (Option.some c)) :
            Eq (archiveForkMove z) c.fst :=
          congrArg (fun o : Option (PProd _ Unit) => (o.getD c).fst) h
        And.intro (left.left.trans right.left.symm) (And.intro
          (Eq.subst (motive := forkLow _) (next hl) left.right)
          (Eq.subst (motive := forkLow _) (next hr) right.right))))

/-- For all `2 ≤ k ≤ n` some system with one action that is legal everywhere and a constant reading
    has exactly `n` states and exactly `k` allowed starts, both listed without repetition, and its
    shortest ambiguous record has length exactly `n - k + 1`. -/
theorem one_action_attains_start_cutoff (n k : Nat) (two : Nat.le Nat.zero.succ.succ k)
    (fits : Nat.le k n) :
    Exists (fun State : Type => Exists (fun move : State → State =>
      Exists (fun charge : State → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
          (And (∀ i j x, Eq (archiveStartAt starts i) (Option.some x) →
              Eq (archiveStartAt starts j) (Option.some x) → Eq i j)
            (And (Eq starts.length k)
            (And (allowedReplayAmbiguityWithin (oneActionStep move) (oneActionCost charge)
                matchesUnit
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (n.sub k).succ)
              (Not (allowedReplayAmbiguityWithin (oneActionStep move) (oneActionCost charge)
                matchesUnit
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                (n.sub k))))))))))))) :=
  (Nat.le.dest two).elim fun K hk => (Nat.le.dest fits).elim fun N hn =>
    have rests : Eq (List.map (Sum.inl (β := ArchiveLine N)) (archiveLinePlaces K)).length K.succ :=
      (List.length_map _).trans (archiveLinePlaces_length K)
    have size : Eq K.succ.succ k := ((Nat.add_comm Nat.zero.succ.succ K).symm.trans hk)
    have room : Eq N (n.sub k) := (Nat.add_sub_cancel_left k N).symm.trans
      (congrArg (fun n : Nat => n.sub k) hn)
    let shortest := archive_fork_shortest K N
    let Within := allowedReplayAmbiguityWithin (oneActionStep (archiveForkMove (K := K) (N := N)))
      (oneActionCost archiveForkCharge) matchesUnit (fun x => Exists (fun i =>
        Eq (archiveStartAt (archiveForkStarts K N) i) (Option.some x)))
    Exists.intro (Sum (ArchiveLine K) (ArchiveLine N)) (Exists.intro archiveForkMove
      (Exists.intro archiveForkCharge (Exists.intro (archiveForkStarts K N)
      (Exists.intro (archiveForkStates K N) (And.intro
        (fun s => (archiveStartAt_mem_iff s _).mp (List.mem_append.mpr
          (Sum.casesOn (motive := fun s => Or
              (List.Mem s (List.map Sum.inl (archiveLinePlaces K)))
              (List.Mem s (List.map Sum.inr (archiveLinePlaces N)))) s
            (fun x => Or.inl (listMap_mem_iff.mpr
              (Exists.intro x (And.intro (archiveLinePlaces_mem x) rfl))))
            (fun x => Or.inr (listMap_mem_iff.mpr
              (Exists.intro x (And.intro (archiveLinePlaces_mem x) rfl)))))))
        (And.intro ((archiveStartAt_nodup_iff _).mp (forkStates_nodup K N)) (And.intro
          (List.length_append.trans ((Eq.map₂ Nat.add rests ((List.length_map _).trans
            (archiveLinePlaces_length N))).trans ((Nat.succ_add K.succ N).symm.trans
              ((congrArg (fun k : Nat => k.add N) size).trans hn))))
          (And.intro ((archiveStartAt_nodup_iff _).mp (forkStarts_nodup K N)) (And.intro
            ((congrArg Nat.succ rests).trans size) (And.intro
              (Eq.subst (motive := fun h : Nat => Within h.succ) room shortest.left)
              (Eq.subst (motive := fun h : Nat => Not (Within h)) room shortest.right)))))))))))

/-- The bound `n - 1` for one action and two given starts is best possible for every `n ≥ 2`: some
    system with exactly `n` states, listed without repetition, one action that is legal everywhere
    and a constant reading has a shortest ambiguous record of length exactly `n - 1`. -/
theorem one_action_attains_bound (n : Nat) (two : Nat.le Nat.zero.succ.succ n) :
    Exists (fun State : Type => Exists (fun move : State → State =>
      Exists (fun charge : State → Int =>
      Exists (fun starts : List State => Exists (fun states : List State =>
        And (∀ x, Exists (fun i => Eq (archiveStartAt states i) (Option.some x)))
          (And (∀ i j x, Eq (archiveStartAt states i) (Option.some x) →
              Eq (archiveStartAt states j) (Option.some x) → Eq i j)
            (And (Eq states.length n)
            (And (Eq starts.length Nat.zero.succ.succ)
            (And (allowedReplayAmbiguityWithin (oneActionStep move) (oneActionCost charge)
                matchesUnit
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x))) n.pred)
              (Not (allowedReplayAmbiguityWithin (oneActionStep move) (oneActionCost charge)
                matchesUnit
                (fun x => Exists (fun i => Eq (archiveStartAt starts i) (Option.some x)))
                n.pred.pred))))))))))) :=
  have rest : Eq n.pred.pred.succ n.pred := Nat.succ_pred_eq_of_pos (Nat.pred_le_pred two)
  (one_action_attains_start_cutoff n Nat.zero.succ.succ (Nat.le_refl _) two).elim fun S h =>
  h.elim fun move h => h.elim fun charge h => h.elim fun starts h => h.elim fun states h =>
    Exists.intro S (Exists.intro move (Exists.intro charge (Exists.intro starts
      (Exists.intro states (And.intro h.left (And.intro h.right.left (And.intro h.right.right.left
        (And.intro h.right.right.right.right.left
          (Eq.subst (motive := fun m : Nat => And
              (allowedReplayAmbiguityWithin (oneActionStep move) (oneActionCost charge)
                matchesUnit (fun x => Exists (fun i =>
                  Eq (archiveStartAt starts i) (Option.some x))) m)
              (Not (allowedReplayAmbiguityWithin (oneActionStep move) (oneActionCost charge)
                matchesUnit (fun x => Exists (fun i =>
                  Eq (archiveStartAt starts i) (Option.some x))) n.pred.pred))) rest
            h.right.right.right.right.right)))))))))

end Fork

end Omega.Computability
