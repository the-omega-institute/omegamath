/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockMatchingActions
import all OmegaMath.Computability.ArchiveClockMatchingActions
import all OmegaMath.Computability.ArchiveClockPeriodicActions
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega

/-! Omega original.

An illegal action can be represented by a distinct reading that identifies
its current state. If two executions match on such a reading, they have met
and their remaining charges agree. Deleting that suffix preserves the gap.
-/

public section
namespace Omega.Computability.ArchivePartialActions

open Omega.Computability Omega.Computability.ArchiveMatchingActions
open Omega.Computability.ArchivePeriodicActions (costAlong start_in_pair)

variable {S A R : Type}

@[expose] def taggedReading (legal : S → A → Bool) (read : S → A → R) (state : S) (action : A) : Sum R S :=
  if legal state action then .inl (read state action) else .inr state

@[expose] def legalCompatible (next : S → S) (legal : S → A → Bool) (read : S → A → R) :
    List A → S → S → Prop
  | [], _, _ => True
  | action :: rest, left, right =>
    legal left action = true ∧ legal right action = true ∧ read right action = read left action ∧
      legalCompatible next legal read rest (next left) (next right)

theorem compatible_of_legal (next : S → S) (legal : S → A → Bool) (read : S → A → R)
    (word : List A) (left right : S) (allowed : legalCompatible next legal read word left right) :
    compatible next (taggedReading legal read) word left right := by
  induction word generalizing left right with
  | nil => trivial
  | cons action rest ih =>
    obtain ⟨leftLegal, rightLegal, readsAgree, tail⟩ := allowed
    exact ⟨by simp [taggedReading, leftLegal, rightLegal, readsAgree], ih (next left) (next right) tail⟩

theorem tagged_gap_has_legal_prefix (next : S → S) (legal : S → A → Bool) (read : S → A → R)
    (cost : S → A → Int) (word : List A) (left right : S)
    (matchesTagged : compatible next (taggedReading legal read) word left right) :
    ∃ front back, word = front ++ back ∧ legalCompatible next legal read front left right ∧
      wordGap next cost word left right = wordGap next cost front left right := by
  induction word generalizing left right with
  | nil => exact ⟨[], [], rfl, True.intro, rfl⟩
  | cons action rest ih =>
    obtain ⟨tagsAgree, tail⟩ := matchesTagged
    cases lhs : legal left action <;> cases rhs : legal right action
    · have equal : right = left := by simpa [taggedReading, lhs, rhs] using tagsAgree
      subst right
      exact ⟨[], action :: rest, rfl, True.intro, by simp [wordGap]⟩
    · simp [taggedReading, lhs, rhs] at tagsAgree
    · simp [taggedReading, lhs, rhs] at tagsAgree
    · have readings : read right action = read left action := by
        simpa [taggedReading, lhs, rhs] using tagsAgree
      obtain ⟨front, back, splits, good, gap⟩ := ih (next left) (next right) tail
      refine ⟨action :: front, back, congrArg (List.cons action) splits,
        ⟨lhs, rhs, readings, good⟩, ?_⟩
      simp only [wordGap, costAlong] at *
      omega

@[expose] def partialStep (next : S → S) (legal : S → A → Bool) (read : S → A → R)
    (state : S) (action : A) : Option (PProd S R) :=
  if legal state action then some ⟨next state, read state action⟩ else none

@[expose] def legalWord (next : S → S) (legal : S → A → Bool) : List A → S → Bool
  | [], _ => true
  | action :: rest, state => legal state action && legalWord next legal rest (next state)

theorem legalCompatible_iff (next : S → S) (legal : S → A → Bool) (read : S → A → R)
    (word : List A) (left right : S) :
    legalCompatible next legal read word left right ↔
    compatible next read word left right ∧ legalWord next legal word left = true ∧
      legalWord next legal word right = true := by
  induction word generalizing left right with
  | nil => simp [legalCompatible, compatible, legalWord]
  | cons action rest ih =>
    simp only [legalCompatible, compatible, legalWord, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨leftOK, rightOK, readsAgree, tail, leftTail, rightTail⟩
      exact ⟨⟨readsAgree, tail⟩, ⟨leftOK, leftTail⟩, ⟨rightOK, rightTail⟩⟩
    · rintro ⟨⟨readsAgree, tail⟩, ⟨leftOK, leftTail⟩, ⟨rightOK, rightTail⟩⟩
      exact ⟨leftOK, rightOK, readsAgree, tail, leftTail, rightTail⟩

theorem partial_replay_filter [DecidableEq R] (next : S → S) (legal : S → A → Bool)
    (read : S → A → R) (cost : S → A → Int) (archive : List (PProd A R)) (state : S) :
    replayArchiveClock (partialStep next legal read) cost equalReading archive state =
    if legalWord next legal (archive.map PProd.fst) state then
      replayArchiveClock (step next read) cost equalReading archive state else none := by
  induction archive generalizing state with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨action, observed⟩ := entry
    cases first : legal state action
    · have closed : partialStep next legal read state action = none := by simp [partialStep, first]
      change Option.casesOn (partialStep next legal read state action) none (fun pair =>
        Bool.rec none (Option.map (cost state action).add
          (replayArchiveClock (partialStep next legal read) cost equalReading rest pair.fst))
          (equalReading pair.snd observed)) =
        if legalWord next legal (action :: rest.map PProd.fst) state then _ else none
      rw [closed]
      simp [legalWord, first]
    · have opens : partialStep next legal read state action = some ⟨next state, read state action⟩ := by
        simp [partialStep, first]
      change Option.casesOn (partialStep next legal read state action) none (fun pair =>
        Bool.rec none (Option.map (cost state action).add
          (replayArchiveClock (partialStep next legal read) cost equalReading rest pair.fst))
          (equalReading pair.snd observed)) =
        if legalWord next legal (action :: rest.map PProd.fst) state then
          Bool.rec none (Option.map (cost state action).add
            (replayArchiveClock (step next read) cost equalReading rest (next state)))
            (equalReading (read state action) observed) else none
      rw [opens]
      simp only [legalWord, first, Bool.true_and]
      change Bool.rec (motive := fun _ => Option Int) none (Option.map (cost state action).add
        (replayArchiveClock (partialStep next legal read) cost equalReading rest (next state)))
        (equalReading (read state action) observed) = _
      rw [ih]
      cases tail : legalWord next legal (rest.map PProd.fst) (next state) <;>
        cases firstRead : equalReading (read state action) observed <;> rfl

private theorem partial_replay_spec [DecidableEq R] (next : S → S) (legal : S → A → Bool)
    (read : S → A → R) (cost : S → A → Int) (archive : List (PProd A R)) (state : S) (total : Int) :
    replayArchiveClock (partialStep next legal read) cost equalReading archive state = some total ↔
    legalWord next legal (archive.map PProd.fst) state = true ∧
    replayArchiveClock (step next read) cost equalReading archive state = some total := by
  rw [partial_replay_filter]
  cases access : legalWord next legal (archive.map PProd.fst) state <;> simp

theorem legal_iff_partial_archive [DecidableEq R] (next : S → S) (legal : S → A → Bool)
    (read : S → A → R) (cost : S → A → Int) (word : List A) (left right : S) :
    legalCompatible next legal read word left right ↔
    ∃ archive : List (PProd A R), archive.map PProd.fst = word ∧
      ∃ x y, replayArchiveClock (partialStep next legal read) cost equalReading archive left = some x ∧
        replayArchiveClock (partialStep next legal read) cost equalReading archive right = some y := by
  rw [legalCompatible_iff]
  constructor
  · rintro ⟨common, legalLeft, legalRight⟩
    obtain ⟨archive, projection, x, y, first, second⟩ :=
      (compatible_iff_common_archive next read cost word left right).mp common
    refine ⟨archive, projection, x, y, partial_replay_spec next legal read cost archive left x |>.mpr ?_,
      partial_replay_spec next legal read cost archive right y |>.mpr ?_⟩
    · exact ⟨projection.symm ▸ legalLeft, first⟩
    · exact ⟨projection.symm ▸ legalRight, second⟩
  · rintro ⟨archive, projection, x, y, first, second⟩
    obtain ⟨legalLeft, totalLeft⟩ := (partial_replay_spec next legal read cost archive left x).mp first
    obtain ⟨legalRight, totalRight⟩ := (partial_replay_spec next legal read cost archive right y).mp second
    exact ⟨(compatible_iff_common_archive next read cost word left right).mpr
      ⟨archive, projection, x, y, totalLeft, totalRight⟩,
      projection ▸ legalLeft, projection ▸ legalRight⟩

theorem partial_decoder_iff_word_bounds [DecidableEq R] (next : S → S) (legal : S → A → Bool)
    (read : S → A → R) (cost : S → A → Int) (left right : S) (r : Nat) :
    HasUniformArchiveDecoder (partialStep next legal read) cost equalReading [left, right] r ↔
    ∀ word, legalCompatible next legal read word left right →
      -(↑(r + r) : Int) ≤ wordGap next cost word left right ∧
      wordGap next cost word left right ≤ (↑(r + r) : Int) := by
  rw [decoder_iff_all_pair_gaps]
  constructor
  · intro fits word agreement
    obtain ⟨archive, projection, x, y, first, second⟩ :=
      (legal_iff_partial_archive next legal read cost word left right).mp agreement
    have both := fits 0 1 left right rfl rfl archive x y first second
    have firstTotal := (partial_replay_spec next legal read cost archive left x).mp first
    have secondTotal := (partial_replay_spec next legal read cost archive right y).mp second
    have xExact := (replay_witness next read cost archive left x firstTotal.2).2
    have yExact := (replay_witness next read cost archive right y secondTotal.2).2
    rw [projection] at xExact yExact
    have upper := both.1
    have lower := both.2
    change x - y ≤ (↑(r + r) : Int) at upper
    change y - x ≤ (↑(r + r) : Int) at lower
    unfold wordGap
    constructor <;> omega
  · intro fits xIndex yIndex x y hx hy archive xCost yCost replayX replayY
    have ordinaryX := (partial_replay_spec next legal read cost archive x xCost).mp replayX
    have ordinaryY := (partial_replay_spec next legal read cost archive y yCost).mp replayY
    have exactX := (replay_witness next read cost archive x xCost ordinaryX.2).2
    have exactY := (replay_witness next read cost archive y yCost ordinaryY.2).2
    change xCost - yCost ≤ (↑(r + r) : Int) ∧ yCost - xCost ≤ (↑(r + r) : Int)
    rw [← exactX, ← exactY]
    have allowedX := start_in_pair left right x xIndex hx
    have allowedY := start_in_pair left right y yIndex hy
    rcases allowedX with hxLeft | hxRight <;> rcases allowedY with hyLeft | hyRight <;> subst x <;> subst y
    · constructor <;> omega
    · have agreement := (legal_iff_partial_archive next legal read cost (archive.map PProd.fst) left right).mpr
        ⟨archive, rfl, xCost, yCost, replayX, replayY⟩
      have bounds := fits (archive.map PProd.fst) agreement
      unfold wordGap at bounds
      constructor <;> omega
    · have agreement := (legal_iff_partial_archive next legal read cost (archive.map PProd.fst) left right).mpr
        ⟨archive, rfl, yCost, xCost, replayY, replayX⟩
      have bounds := fits (archive.map PProd.fst) agreement
      unfold wordGap at bounds
      constructor <;> omega
    · constructor <;> omega

theorem partial_decoder_iff_tagged [DecidableEq R] [DecidableEq S] (next : S → S)
    (legal : S → A → Bool) (read : S → A → R) (cost : S → A → Int) (left right : S) (r : Nat) :
    HasUniformArchiveDecoder (partialStep next legal read) cost equalReading [left, right] r ↔
    HasUniformArchiveDecoder (step next (taggedReading legal read)) cost equalReading [left, right] r := by
  rw [partial_decoder_iff_word_bounds, decoder_iff_matching_word_bounds]
  constructor
  · intro partialFits word agreed
    obtain ⟨front, _, _, allowed, gap⟩ :=
      tagged_gap_has_legal_prefix next legal read cost word left right agreed
    change -(↑(r + r) : Int) ≤ wordGap next cost word left right ∧
      wordGap next cost word left right ≤ (↑(r + r) : Int)
    rw [gap]
    exact partialFits front allowed
  · intro tagged word legalWord
    exact tagged word (compatible_of_legal next legal read word left right legalWord)

end Omega.Computability.ArchivePartialActions
