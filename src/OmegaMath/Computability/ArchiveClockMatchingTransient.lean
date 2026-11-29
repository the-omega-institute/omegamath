/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockMatchingPeriod
import all OmegaMath.Computability.ArchiveClockMatchingPeriod
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockPeriodicActions
import Init.Omega

/-! Omega original.

Matching observations may cut off a pair before it reaches a common cycle.
If the cycle can be reached, its compatible words must all have zero signed
gap. Earlier matching prefixes and the first return suffice to find the radius.
-/

public section

namespace Omega.Computability.ArchiveMatchingTransient

open Omega.Computability Omega.Computability.ArchiveTables
open Omega.Computability.ArchiveMatchingActions Omega.Computability.ArchiveMatchingPeriod
open Omega.Computability.ArchivePeriodicActions (blocks cost_append repeated_orbit_gap)
variable {S A R : Type}

private theorem orbit_add (next : S → S) (start : S) (entry period : Nat) :
    clockOrbit next start (entry + period) = clockOrbit next (clockOrbit next start entry) period := by
  induction period with
  | zero => rfl
  | succ _ ih => exact congrArg next ih

private theorem gap_append (next : S → S) (cost : S → A → Int)
    (lead tail : List A) (left right : S) :
    wordGap next cost (lead ++ tail) left right = wordGap next cost lead left right +
      wordGap next cost tail (clockOrbit next left lead.length) (clockOrbit next right lead.length) := by
  unfold wordGap
  rw [cost_append, cost_append]
  omega

@[expose] def TailCancels (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (left right : S) (entry period : Nat) : Prop :=
  ∀ lead cycle : List A, lead.length = entry → cycle.length = period →
    compatible next read lead left right →
    compatible next read cycle (clockOrbit next left entry) (clockOrbit next right entry) →
    wordGap next cost cycle (clockOrbit next left entry) (clockOrbit next right entry) = 0

theorem reduce_after_entry (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (left right : S) (entry period : Nat) (positive : 0 < period)
    (backLeft : clockOrbit next left (entry + period) = clockOrbit next left entry)
    (backRight : clockOrbit next right (entry + period) = clockOrbit next right entry)
    (tailCancels : TailCancels next read cost left right entry period)
    (word : List A) (common : compatible next read word left right) :
    ∃ short, short.length < entry + period ∧ compatible next read short left right ∧
      wordGap next cost word left right = wordGap next cost short left right := by
  by_cases early : word.length < entry
  · exact ⟨word, by omega, common, rfl⟩
  have enough : entry ≤ word.length := by omega
  have leadLength : (word.take entry).length = entry := by simp [Nat.min_eq_left enough]
  have splitWord := List.take_append_drop entry word
  have agreement := (compatible_append_iff next read (word.take entry) (word.drop entry) left right).mp
    (splitWord.symm ▸ common)
  have tailAgreement := agreement.2
  rw [leadLength] at tailAgreement
  rw [orbit_add] at backLeft backRight
  obtain ⟨short, shortLength, shortAgreement, exactGap⟩ :=
    compatible_gap_reduces next read cost (clockOrbit next left entry) (clockOrbit next right entry)
      period positive backLeft backRight
      (fun cycle cycleLength => tailCancels (word.take entry) cycle leadLength cycleLength agreement.1)
      (word.drop entry) tailAgreement
  refine ⟨word.take entry ++ short, by simp [leadLength]; omega, ?_, ?_⟩
  · apply (compatible_append_iff next read (word.take entry) short left right).mpr
    exact ⟨agreement.1, leadLength.symm ▸ shortAgreement⟩
  · have original := gap_append next cost (word.take entry) (word.drop entry) left right
    have reduced := gap_append next cost (word.take entry) short left right
    rw [splitWord, leadLength] at original
    rw [leadLength] at reduced
    omega

theorem decoder_iff_entry_period_words [DecidableEq R] (next : S → S)
    (read : S → A → R) (cost : S → A → Int) (left right : S) (entry period r : Nat)
    (positive : 0 < period)
    (backLeft : clockOrbit next left (entry + period) = clockOrbit next left entry)
    (backRight : clockOrbit next right (entry + period) = clockOrbit next right entry) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    TailCancels next read cost left right entry period ∧
    (∀ word, word.length < entry + period → compatible next read word left right →
      -(↑(r + r) : Int) ≤ wordGap next cost word left right ∧
      wordGap next cost word left right ≤ (↑(r + r) : Int)) := by
  rw [decoder_iff_matching_word_bounds]
  change (∀ word, compatible next read word left right → _ ≤ wordGap next cost word left right ∧
    wordGap next cost word left right ≤ _) ↔ _
  constructor
  · intro fits
    refine ⟨?_, fun word _ => fits word⟩
    intro lead cycle leadLength cycleLength validLead validCycle
    have loopLeft : clockOrbit next (clockOrbit next left entry) cycle.length = clockOrbit next left entry := by
      rw [cycleLength, ← orbit_add, backLeft]
    have loopRight : clockOrbit next (clockOrbit next right entry) cycle.length = clockOrbit next right entry := by
      rw [cycleLength, ← orbit_add, backRight]
    let count := r + r + (r + r) + 1
    have repeatAgree := compatible_repeat next read cycle (clockOrbit next left entry)
      (clockOrbit next right entry) loopLeft loopRight validCycle count
    have longerAgree := (compatible_append_iff next read lead (blocks cycle count) left right).mpr
      ⟨validLead, leadLength.symm ▸ repeatAgree⟩
    have fitsLong := fits (lead ++ blocks cycle count) longerAgree
    have fitsLead := fits lead validLead
    have combined := gap_append next cost lead (blocks cycle count) left right
    rw [leadLength] at combined
    have repeated := repeated_orbit_gap next cost cycle (clockOrbit next left entry)
      (clockOrbit next right entry) loopLeft loopRight count
    change wordGap next cost (blocks cycle count) (clockOrbit next left entry) (clockOrbit next right entry) =
      (count : Int) * wordGap next cost cycle (clockOrbit next left entry) (clockOrbit next right entry) at repeated
    rw [repeated] at combined
    have enough : (↑(r + r + (r + r)) : Int) < (count : Int) := by dsimp [count]; omega
    have nonnegative : 0 ≤ (count : Int) := by omega
    rcases Int.lt_trichotomy (wordGap next cost cycle (clockOrbit next left entry) (clockOrbit next right entry)) 0
      with negative | zero | positiveGap
    · have comparison := Int.mul_le_mul_of_nonneg_left
        (show wordGap next cost cycle (clockOrbit next left entry) (clockOrbit next right entry) ≤ -1 by omega) nonnegative
      simp only [Int.mul_neg, Int.mul_one] at comparison
      omega
    · exact zero
    · have comparison := Int.mul_le_mul_of_nonneg_left
        (show 1 ≤ wordGap next cost cycle (clockOrbit next left entry) (clockOrbit next right entry) by omega) nonnegative
      rw [Int.mul_one] at comparison
      omega
  · rintro ⟨cancel, shortBounds⟩ word agreement
    obtain ⟨short, length, valid, same⟩ :=
      reduce_after_entry next read cost left right entry period positive backLeft backRight cancel word agreement
    rw [same]
    exact shortBounds short length valid

theorem tail_cancels_iff_extrema (next : S → S) (read : S → A → R)
    (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices read cost choose) (left right : S) (entry period : Nat) :
    TailCancels next read cost left right entry period ↔
      matchingExtrema next cost choose entry left right = none ∨
      fitsExtrema 0 (matchingExtrema next cost choose period
        (clockOrbit next left entry) (clockOrbit next right entry)) := by
  have entryExtrema := matchingExtrema_correct next read cost choose certified entry left right
  rw [fits_extrema_iff_word_bounds next read cost choose certified
    (clockOrbit next left entry) (clockOrbit next right entry) period 0]
  cases result : matchingExtrema next cost choose entry left right with
  | none =>
    rw [result] at entryExtrema
    constructor
    · exact fun _ => Or.inl rfl
    · intro _ lead cycle leadLength _ validLead _
      exact False.elim (entryExtrema lead leadLength validLead)
  | some extrema =>
    rw [result] at entryExtrema
    obtain ⟨_, ⟨lead, leadLength, leadOK, _⟩, _⟩ := entryExtrema
    constructor
    · intro cancel
      right
      intro cycle length valid
      have zero := cancel lead cycle leadLength length leadOK valid
      simp [zero]
    · intro outcome _ cycle _ length _ valid
      rcases outcome with noEntry | bounds
      · contradiction
      · have gap := bounds cycle length valid
        omega

theorem decoder_iff_entry_period_extrema [DecidableEq R] (next : S → S) (read : S → A → R)
    (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices read cost choose) (left right : S) (entry period r : Nat)
    (positive : 0 < period)
    (backLeft : clockOrbit next left (entry + period) = clockOrbit next left entry)
    (backRight : clockOrbit next right (entry + period) = clockOrbit next right entry) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    (matchingExtrema next cost choose entry left right = none ∨
      fitsExtrema 0 (matchingExtrema next cost choose period
        (clockOrbit next left entry) (clockOrbit next right entry))) ∧
    ∀ ticks < entry + period,
      fitsExtrema (↑(r + r) : Int) (matchingExtrema next cost choose ticks left right) := by
  rw [decoder_iff_entry_period_words next read cost left right entry period r positive backLeft backRight,
    tail_cancels_iff_extrema next read cost choose certified left right entry period]
  constructor
  · rintro ⟨periodFits, prefixFits⟩
    refine ⟨periodFits, ?_⟩
    intro ticks short
    apply (fits_extrema_iff_word_bounds next read cost choose certified left right ticks (↑(r + r) : Int)).mpr
    intro word length valid
    exact prefixFits word (length.symm ▸ short) valid
  · rintro ⟨periodFits, prefixFits⟩
    refine ⟨periodFits, ?_⟩
    intro word short valid
    exact (fits_extrema_iff_word_bounds next read cost choose certified left right word.length
      (↑(r + r) : Int)).mp (prefixFits word.length short) word rfl valid

end Omega.Computability.ArchiveMatchingTransient
