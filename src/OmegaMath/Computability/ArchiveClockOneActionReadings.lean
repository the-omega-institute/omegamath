/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import OmegaInit.Data.Bool
public import OmegaMath.Computability.ArchiveClockAmbiguity
import all OmegaMath.Computability.ArchiveClockWitness

/-! Omega original.

One action, four states and three allowed starts, with readings of which one may be missing. If a
missing reading agrees with every recorded one, the shortest ambiguous record has length 3. So the
bound `n - k + 1` needs a comparison that only accepts equal readings.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega

/-- Four states in a row. -/
inductive ArchiveBlur where
  | first
  | second
  | third
  | last

/-- The action moves to the next state and keeps the last one. -/
def archiveBlurMove (s : ArchiveBlur) : ArchiveBlur :=
  ArchiveBlur.casesOn (motive := fun _ => ArchiveBlur) s .second .third .last .last

/-- The first two states show `false`, the third shows nothing, and the last shows `true`. -/
def archiveBlurShown (s : ArchiveBlur) : Option Bool :=
  ArchiveBlur.casesOn (motive := fun _ => Option Bool) s (Option.some Bool.false)
    (Option.some Bool.false) Option.none (Option.some Bool.true)

/-- The transition with the reading. The action is legal in every state. -/
def archiveBlurStep (s : ArchiveBlur) (_ : Unit) : Option (PProd ArchiveBlur (Option Bool)) :=
  Option.some ⟨archiveBlurMove s, archiveBlurShown s⟩

/-- The action costs one in the last state and nothing elsewhere. -/
def archiveBlurCost (s : ArchiveBlur) (_ : Unit) : Int :=
  ArchiveBlur.casesOn (motive := fun _ => Int) s Int.zero Int.zero Int.zero Int.one

/-- A missing reading agrees with every recorded one, and any other reading only with itself. -/
def archiveBlurAgrees (shown recorded : Option Bool) : Bool :=
  Option.casesOn (motive := fun _ => Bool) shown Bool.true (fun s =>
    Option.casesOn (motive := fun _ => Bool) recorded Bool.false (fun r =>
      Bool.casesOn (motive := fun _ => Bool) s (Bool.casesOn (motive := fun _ => Bool) r Bool.true
        Bool.false) r))

/-- The allowed starts are all states but the third. -/
def archiveBlurStarts : List ArchiveBlur := List.cons .first (List.cons .second
  (List.cons .last List.nil))

/-- All states. -/
def archiveBlurStates : List ArchiveBlur := List.cons .first (List.cons .second
  (List.cons .third (List.cons .last List.nil)))

private abbrev blurAmbiguity (x y : ArchiveBlur) (h : Nat) : Prop :=
  replayAmbiguityWithin archiveBlurStep archiveBlurCost archiveBlurAgrees x y h

/-- After a step of equal cost a pair is as free of ambiguity as the next pair. -/
private theorem blurLater {x y : ArchiveBlur} {h : Nat}
    (same : Eq (archiveBlurCost x Unit.unit) (archiveBlurCost y Unit.unit))
    (later : Not (blurAmbiguity (archiveBlurMove x) (archiveBlurMove y) h)) :
    Not (blurAmbiguity x y h.succ) :=
  have moved {z : ArchiveBlur} {next : PProd ArchiveBlur (Option Bool)}
      (legal : Eq (archiveBlurStep z Unit.unit) (Option.some next)) :
      Eq next.fst (archiveBlurMove z) :=
    (congrArg (fun o => (Option.getD o next).fst) legal).symm
  fun found => (replayAmbiguityWithin_succ_cases _ _ _ found).elim fun _ he => he.elim fun _ hl =>
    hl.elim fun _ hr => hr.right.right.elim (fun differ => differ same) (fun equal => later
      (Eq.subst (motive := fun z => blurAmbiguity z (archiveBlurMove y) h) (moved hr.left.left)
        (Eq.subst (motive := fun z => blurAmbiguity _ z h) (moved hr.right.left.left)
          equal.right)))

/-- A state that shows `false` shares no record with the last state. -/
private theorem blurApart {x : ArchiveBlur} {h : Nat}
    (shows : Eq (archiveBlurShown x) (Option.some Bool.false)) :
    Not (blurAmbiguity x .last h.succ) :=
  fun found => (replayAmbiguityWithin_succ_cases _ _ _ found).elim fun entry he => he.elim
    fun l hl => hl.elim fun r hr =>
    have atX : Eq (archiveBlurAgrees (Option.some Bool.false) entry.snd) Bool.true :=
      Eq.subst (motive := fun s => Eq (archiveBlurAgrees s entry.snd) Bool.true)
        ((congrArg (fun o => (Option.getD o l).snd) hr.left.left).symm.trans shows) hr.left.right
    have atLast : Eq (archiveBlurAgrees (Option.some Bool.true) entry.snd) Bool.true :=
      Eq.subst (motive := fun s => Eq (archiveBlurAgrees s entry.snd) Bool.true)
        (congrArg (fun o => (Option.getD o r).snd) hr.right.left.left).symm hr.right.left.right
    Option.casesOn (motive := fun o => Eq (archiveBlurAgrees (Option.some Bool.false) o) Bool.true →
        Eq (archiveBlurAgrees (Option.some Bool.true) o) Bool.true → False) entry.snd
      (fun no _ => Bool.false_ne_true no)
      (fun b => Bool.casesOn (motive := fun b =>
          Eq (archiveBlurAgrees (Option.some Bool.false) (Option.some b)) Bool.true →
          Eq (archiveBlurAgrees (Option.some Bool.true) (Option.some b)) Bool.true → False) b
        (fun _ no => Bool.false_ne_true no) (fun no _ => Bool.false_ne_true no)) atX atLast

/-- For a comparison of readings that is not equality the bound `n - k + 1` for one action can fail.
    Here `n = 4` states and `k = 3` allowed starts are listed without repetition, the action is
    legal everywhere, and the shortest ambiguous record has length 3. -/
theorem one_action_start_cutoff_needs_equal_readings :
    let Within := allowedReplayAmbiguityWithin archiveBlurStep archiveBlurCost archiveBlurAgrees
      (fun x => Exists (fun i => Eq (archiveStartAt archiveBlurStarts i) (Option.some x)))
    And (∀ x, Exists (fun i => Eq (archiveStartAt archiveBlurStates i) (Option.some x)))
      (And (∀ i j x, Eq (archiveStartAt archiveBlurStarts i) (Option.some x) →
          Eq (archiveStartAt archiveBlurStarts j) (Option.some x) → Eq i j)
        (And (Within Nat.zero.succ.succ.succ)
          (Not (Within (archiveBlurStates.length.sub archiveBlurStarts.length).succ)))) :=
  let allowed := fun x => Exists (fun i =>
    Eq (archiveStartAt archiveBlurStarts i) (Option.some x))
  let Quiet := fun x y => Not (blurAmbiguity x y Nat.zero.succ.succ)
  let place := fun s : ArchiveBlur => ArchiveBlur.casesOn (motive := fun _ => Nat) s Nat.zero
    Nat.zero.succ Nat.zero.succ.succ Nat.zero.succ.succ.succ
  have firstSecond : Quiet .first .second :=
    blurLater rfl (blurLater rfl (zero_budget_no_ambiguity _ _ _ _ _))
  have firstLast : Quiet .first .last := blurApart rfl
  have secondLast : Quiet .second .last := blurApart rfl
  have turned {x y : ArchiveBlur} (quiet : Quiet x y) : Quiet y x :=
    fun found => quiet (replayAmbiguityWithin_symm _ _ _ found)
  have alone (x : ArchiveBlur) : Quiet x x := fun found =>
    ((replayAmbiguityWithin_iff _ _ _ x x _).mp found).elim fun _ hr =>
      archiveReplaysDiffer_ne _ _ _ hr.right rfl
  have each {P : ArchiveBlur → Prop} (one : P .first) (two : P .second) (three : P .last)
      (x : ArchiveBlur) (hx : allowed x) : P x :=
    (List.mem_cons.mp ((archiveStartAt_mem_iff x _).mpr hx)).elim
      (fun here => Eq.subst (motive := P) here.symm one) (fun later =>
        (List.mem_cons.mp later).elim (fun here => Eq.subst (motive := P) here.symm two)
          (fun later => (List.mem_cons.mp later).elim
            (fun here => Eq.subst (motive := P) here.symm three)
            (fun no => False.elim (List.not_mem_nil no))))
  And.intro
    (fun x => ArchiveBlur.casesOn (motive := fun x => Exists (fun i =>
        Eq (archiveStartAt archiveBlurStates i) (Option.some x))) x (Exists.intro Nat.zero rfl)
      (Exists.intro Nat.zero.succ rfl) (Exists.intro Nat.zero.succ.succ rfl)
      (Exists.intro Nat.zero.succ.succ.succ rfl))
    (And.intro ((archiveStartAt_nodup_iff _).mp (List.nodup_cons.mpr (And.intro
        (fun again => (List.mem_cons.mp again).elim
          (fun same => Nat.succ_ne_zero _ (congrArg place same).symm)
          (fun again => (List.mem_cons.mp again).elim
            (fun same => Nat.succ_ne_zero _ (congrArg place same).symm) List.not_mem_nil))
        (List.nodup_cons.mpr (And.intro
          (fun again => (List.mem_cons.mp again).elim
            (fun same => Nat.succ_ne_zero _ (congrArg (fun s => (place s).pred) same).symm)
            List.not_mem_nil)
          (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)))))))
      (And.intro
        (Exists.intro .first (Exists.intro .second (And.intro (Exists.intro Nat.zero rfl)
          (And.intro (Exists.intro Nat.zero.succ rfl)
            (replayAmbiguityWithin_cons (entry := ⟨Unit.unit, Option.some Bool.false⟩) _ _ _
              (And.intro rfl rfl) (And.intro rfl rfl) rfl
              (replayAmbiguityWithin_cons (entry := ⟨Unit.unit, Option.some Bool.false⟩) _ _ _
                (And.intro rfl rfl) (And.intro rfl rfl) rfl
                (replayAmbiguityWithin_single (entry := ⟨Unit.unit, Option.some Bool.true⟩) _ _ _
                  (And.intro rfl rfl) (And.intro rfl rfl) (fun same => Nat.succ_ne_zero Nat.zero
                    (Int.ofNat_inj.mp same).symm))))))))
        (fun found => found.elim fun x hx => hx.elim fun y hy =>
          each (P := fun x => ∀ y, allowed y → Quiet x y)
            (each (alone _) firstSecond firstLast)
            (each (turned firstSecond) (alone _) secondLast)
            (each (turned firstLast) (turned secondLast) (alone _))
            x hy.left y hy.right.left hy.right.right)))

end Omega.Computability
