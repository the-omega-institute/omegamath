/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockUniformRadius
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Every action flips the state of a two-state archive clock and gives the same
reading. The difference of the two compatible replay costs is an alternating
sum of the action-dependent differences between charges in the two states.
-/

public section

namespace Omega.Computability.ArchiveToggle

variable {A : Type}

/-- Signed cost gap of a word, starting on the false side. -/
@[expose] def gap (delta : A → Int) : List A → Int
  | [] => 0
  | a :: rest => delta a - gap delta rest

@[expose] def lower (low high : Int) (length : Nat) : Int :=
  (if length % 2 = 1 then low else 0) - (↑(length / 2) : Int) * (high - low)

@[expose] def upper (low high : Int) (length : Nat) : Int :=
  (↑(length / 2) : Int) * (high - low) + (if length % 2 = 1 then high else 0)

/-- A pair of steps adds at most the spread of the action differences.
An odd final step adds one more difference in the same direction. -/
theorem bounds (delta : A → Int) (low high : Int)
    (between : ∀ action, low ≤ delta action ∧ delta action ≤ high) :
    ∀ word, lower low high word.length ≤ gap delta word ∧ gap delta word ≤ upper low high word.length
  | [] => by simp [lower, upper, gap]
  | [a] => by simpa [lower, upper, gap] using between a
  | a :: b :: rest => by
    have ih := bounds delta low high between rest
    have da := between a
    have db := between b
    have pairs : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
    have parity : (rest.length + 1 + 1) % 2 = rest.length % 2 := by omega
    simp only [List.length_cons, lower, upper, gap, pairs, parity,
      Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    simp only [lower, upper] at ih
    omega

@[expose] def maxWord (best worst : A) : Nat → List A
  | 0 => []
  | 1 => [best]
  | length + 2 => best :: worst :: maxWord best worst length

theorem attaining (delta : A → Int) (best worst : A) :
    ∀ length,
      (maxWord best worst length).length = length ∧
      gap delta (maxWord best worst length) = upper (delta worst) (delta best) length
  | 0 => by simp [maxWord, gap, upper]
  | 1 => by simp [maxWord, gap, upper]
  | length + 2 => by
    have ih := attaining delta best worst length
    have pairs : (length + 2) / 2 = length / 2 + 1 := by omega
    have parity : (length + 2) % 2 = length % 2 := by omega
    simp only [maxWord, List.length_cons, true_and, ih.left, gap, ih.right, upper, pairs, parity,
      Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    omega

theorem attainingLower (delta : A → Int) (best worst : A) :
    ∀ length,
      (maxWord worst best length).length = length ∧
      gap delta (maxWord worst best length) = lower (delta worst) (delta best) length
  | 0 => by simp [maxWord, gap, lower]
  | 1 => by simp [maxWord, gap, lower]
  | length + 2 => by
    have ih := attainingLower delta best worst length
    have pairs : (length + 2) / 2 = length / 2 + 1 := by omega
    have parity : (length + 2) % 2 = length % 2 := by omega
    simp only [maxWord, List.length_cons, true_and, ih.left, gap, ih.right, lower, pairs, parity,
      Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    omega

private theorem bounded_iff (delta : A → Int) (best worst : A)
    (between : ∀ action, delta worst ≤ delta action ∧ delta action ≤ delta best) :
    (∃ width : Int, 0 ≤ width ∧
      ∀ word, -width ≤ gap delta word ∧ gap delta word ≤ width) ↔
    delta worst = delta best := by
  constructor
  · rintro ⟨width, nonnegative, fits⟩
    by_cases different : delta worst = delta best
    · exact different
    exfalso
    have ordered := (between worst).2
    have spread : 1 ≤ delta best - delta worst := by omega
    let rounds := width.toNat + 1
    have roundsBound : width < (rounds : Int) := by
      dsimp [rounds]
      omega
    have lengthHalf : (2 * rounds) / 2 = rounds := by omega
    have lengthParity : (2 * rounds) % 2 ≠ 1 := by omega
    have reached := (attaining delta best worst (2 * rounds)).2
    have within := (fits (maxWord best worst (2 * rounds))).2
    simp only [upper, lengthHalf, lengthParity, ite_false, Int.add_zero] at reached
    have productBound := Int.mul_le_mul_of_nonneg_left spread (show 0 ≤ (rounds : Int) by omega)
    rw [Int.mul_one] at productBound
    omega
  · intro equal
    refine ⟨((delta best).natAbs : Int), by omega, ?_⟩
    intro word
    have limits := bounds delta (delta worst) (delta best) between word
    simp only [upper, lower, equal, Int.sub_self, Int.mul_zero,
      Int.zero_add, Int.sub_zero] at limits
    split at limits <;> omega


open Omega.Computability

@[expose] def step (state : Bool) (_ : A) : Option (PProd Bool PUnit.{1}) :=
  some ⟨!state, .unit⟩

@[expose] def sameReading (_ _ : PUnit.{1}) : Bool := true

private def record (word : List A) : List (PProd A PUnit.{1}) :=
  word.map fun action => ⟨action, .unit⟩

private def actionWord (archive : List (PProd A PUnit.{1})) : List A :=
  archive.map PProd.fst

private theorem record_actionWord (archive : List (PProd A PUnit.{1})) :
    record (actionWord archive) = archive := by
  induction archive with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨action, ⟨⟩⟩ := entry
    exact congrArg (List.cons ⟨action, .unit⟩) ih

private def charge (cost : Bool → A → Int) : List A → Bool → Int
  | [], _ => 0
  | action :: rest, state => cost state action + charge cost rest (!state)

private theorem replay_charge (cost : Bool → A → Int) (word : List A) (start : Bool) :
    replayArchiveClock step cost sameReading (record word) start = some (charge cost word start) := by
  induction word generalizing start with
  | nil => rfl
  | cons action rest ih =>
    change Option.map (cost start action).add
      (replayArchiveClock step cost sameReading (record rest) (!start)) = _
    rw [ih]
    rfl

private theorem charge_gap (cost : Bool → A → Int) (word : List A) :
    charge cost word false - charge cost word true =
      gap (fun action => cost false action - cost true action) word := by
  induction word with
  | nil => rfl
  | cons action rest ih =>
    change (cost false action + charge cost rest true) -
      (cost true action + charge cost rest false) =
      cost false action - cost true action - gap _ rest
    omega


@[expose] def starts : List Bool := [false, true]

@[expose] def costDifference (cost : Bool → A → Int) (action : A) : Int :=
  cost false action - cost true action

private theorem decoder_iff_word_bounds (cost : Bool → A → Int) (r : Nat) :
    HasUniformArchiveDecoder step cost sameReading starts r ↔
    ∀ word,
      -(↑(r + r) : Int) ≤ gap (costDifference cost) word ∧
      gap (costDifference cost) word ≤ (↑(r + r) : Int) := by
  rw [decoder_iff_all_pair_gaps]
  constructor
  · intro fits word
    have h := fits 0 1 false true rfl rfl (record word)
      (charge cost word false) (charge cost word true)
      (replay_charge cost word false) (replay_charge cost word true)
    have forward := h.1
    have backward := h.2
    change charge cost word false - charge cost word true ≤ (↑(r + r) : Int) at forward
    change charge cost word true - charge cost word false ≤ (↑(r + r) : Int) at backward
    have exactGap : charge cost word false - charge cost word true = gap (costDifference cost) word :=
      charge_gap cost word
    constructor <;> omega
  · intro fits i j x y _ _ archive left right hl hr
    let word := actionWord archive
    have replayLeft := replay_charge cost word x
    have replayRight := replay_charge cost word y
    have covers : record word = archive := record_actionWord archive
    rw [covers] at replayLeft replayRight
    have leftCost := Option.some.inj (hl.symm.trans replayLeft)
    have rightCost := Option.some.inj (hr.symm.trans replayRight)
    have gapBounds := fits word
    have exactGap : charge cost word false - charge cost word true = gap (costDifference cost) word :=
      charge_gap cost word
    change left - right ≤ (↑(r + r) : Int) ∧ right - left ≤ (↑(r + r) : Int)
    rw [leftCost, rightCost]
    cases x <;> cases y <;> constructor <;> omega

/-- When the action differences attain their minimum and maximum, a finite
decoder radius is possible exactly if these extremes agree. The least radius
is the rounded-up half of the magnitude of that common difference. -/
theorem radius_iff (cost : Bool → A → Int) (best worst : A) (r : Nat)
    (between : ∀ action, costDifference cost worst ≤ costDifference cost action ∧
      costDifference cost action ≤ costDifference cost best) :
    HasUniformArchiveDecoder step cost sameReading starts r ↔
    costDifference cost worst = costDifference cost best ∧
    archiveRoundedHalf (costDifference cost best).natAbs ≤ r := by
  let letDelta := costDifference cost
  have rounded := archiveRoundedHalf_le_iff (letDelta best).natAbs r
  change archiveRoundedHalf (letDelta best).natAbs ≤ r ↔ (letDelta best).natAbs ≤ r + r at rounded
  rw [decoder_iff_word_bounds]
  constructor
  · intro fits
    have equal := (bounded_iff letDelta best worst between).mp
      ⟨(↑(r + r) : Int), by omega, fits⟩
    have singleton := fits [best]
    change -(↑(r + r) : Int) ≤ letDelta best - 0 ∧ letDelta best - 0 ≤ (↑(r + r) : Int) at singleton
    exact ⟨equal, rounded.mpr (by omega)⟩
  · rintro ⟨equal, radius⟩ word
    change letDelta worst = letDelta best at equal
    have width := rounded.mp radius
    have limits := bounds letDelta (letDelta worst) (letDelta best) between word
    simp only [lower, upper, equal, Int.sub_self, Int.mul_zero, Int.sub_zero, Int.zero_add] at limits
    change -(↑(r + r) : Int) ≤ gap letDelta word ∧ gap letDelta word ≤ (↑(r + r) : Int)
    split at limits <;> omega

end Omega.Computability.ArchiveToggle
