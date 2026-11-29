/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockMatchingActions
import all OmegaMath.Computability.ArchiveClockPeriodicActions
import Init.Omega

/-! Omega original.

For an action-independent successor, a full common return can be repeated.
The candidate radius is controlled by the extrema of shorter matching words
once every matching full return has zero signed cost difference.
-/

public section

namespace Omega.Computability.ArchiveMatchingPeriod

open Omega.Computability Omega.Computability.ArchiveTables
open Omega.Computability.ArchiveMatchingActions
open Omega.Computability.ArchivePeriodicActions (costAlong)

variable {S A R : Type}

private theorem compatible_repeat (next : S → S) (read : S → A → R)
    (word : List A) (left right : S)
    (backLeft : clockOrbit next left word.length = left)
    (backRight : clockOrbit next right word.length = right)
    (agreement : compatible next read word left right) :
    ∀ times, compatible next read (Omega.Computability.ArchivePeriodicActions.blocks word times) left right
  | 0 => True.intro
  | times + 1 => by
    rw [Omega.Computability.ArchivePeriodicActions.blocks, compatible_append_iff, backLeft, backRight]
    exact ⟨agreement, compatible_repeat next read word left right backLeft backRight agreement times⟩

theorem compatible_gap_reduces (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (left right : S) (period : Nat) (positive : 0 < period)
    (backLeft : clockOrbit next left period = left)
    (backRight : clockOrbit next right period = right)
    (cancels : ∀ word, word.length = period → compatible next read word left right →
      wordGap next cost word left right = 0)
    (word : List A) (agreement : compatible next read word left right) :
    ∃ short, short.length < period ∧ compatible next read short left right ∧
      wordGap next cost word left right = wordGap next cost short left right := by
  by_cases isShort : word.length < period
  · exact ⟨word, isShort, agreement, rfl⟩
  have long : period ≤ word.length := by omega
  have takeLength : (word.take period).length = period := by simp [Nat.min_eq_left long]
  have dropLength : (word.drop period).length < word.length := by simp only [List.length_drop]; omega
  have splitWord := List.take_append_drop period word
  have both := (compatible_append_iff next read (word.take period) (word.drop period) left right).mp
    (splitWord.symm ▸ agreement)
  have tailFits := both.2
  rw [takeLength, backLeft, backRight] at tailFits
  have startZero := cancels (word.take period) takeLength both.1
  have leftTotal := Omega.Computability.ArchivePeriodicActions.cost_append next cost
    (word.take period) (word.drop period) left
  have rightTotal := Omega.Computability.ArchivePeriodicActions.cost_append next cost
    (word.take period) (word.drop period) right
  rw [splitWord, takeLength, backLeft] at leftTotal
  rw [splitWord, takeLength, backRight] at rightTotal
  have reduced : wordGap next cost word left right =
      wordGap next cost (word.drop period) left right := by
    unfold wordGap at *
    omega
  obtain ⟨short, length, valid, same⟩ := compatible_gap_reduces next read cost left right
    period positive backLeft backRight cancels (word.drop period) tailFits
  exact ⟨short, length, valid, reduced.trans same⟩
termination_by word.length

theorem decoder_iff_period_word_bounds [DecidableEq R] (next : S → S)
    (read : S → A → R) (cost : S → A → Int) (left right : S) (period r : Nat)
    (positive : 0 < period)
    (backLeft : clockOrbit next left period = left)
    (backRight : clockOrbit next right period = right) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    (∀ word, word.length = period → compatible next read word left right → wordGap next cost word left right = 0) ∧
    (∀ word, word.length < period → compatible next read word left right →
      -(↑(r + r) : Int) ≤ wordGap next cost word left right ∧
      wordGap next cost word left right ≤ (↑(r + r) : Int)) := by
  rw [decoder_iff_matching_word_bounds]
  change (∀ word, compatible next read word left right → _ ≤ wordGap next cost word left right ∧
    wordGap next cost word left right ≤ _) ↔ _
  constructor
  · intro fits
    refine ⟨?_, fun word _ => fits word⟩
    intro word length agreement
    let count := r + r + 1
    have goodLeft : clockOrbit next left word.length = left := length.symm ▸ backLeft
    have goodRight : clockOrbit next right word.length = right := length.symm ▸ backRight
    have admissible := compatible_repeat next read word left right goodLeft goodRight agreement count
    have bounded := fits (Omega.Computability.ArchivePeriodicActions.blocks word count) admissible
    have exactGap := Omega.Computability.ArchivePeriodicActions.repeated_orbit_gap next cost word
      left right goodLeft goodRight count
    change wordGap next cost (Omega.Computability.ArchivePeriodicActions.blocks word count) left right =
      (count : Int) * wordGap next cost word left right at exactGap
    rw [exactGap] at bounded
    have enough : (↑(r + r) : Int) < (count : Int) := by dsimp [count]; omega
    have nonnegative : 0 ≤ (count : Int) := by omega
    have casesGap : wordGap next cost word left right ≤ -1 ∨
        wordGap next cost word left right = 0 ∨ 1 ≤ wordGap next cost word left right := by omega
    rcases casesGap with negative | equal | positiveGap
    · have comparison := Int.mul_le_mul_of_nonneg_left negative nonnegative
      simp only [Int.mul_neg, Int.mul_one] at comparison
      omega
    · exact equal
    · have comparison := Int.mul_le_mul_of_nonneg_left positiveGap nonnegative
      rw [Int.mul_one] at comparison
      omega
  · rintro ⟨whole, shortBounds⟩ word admissible
    obtain ⟨short, length, valid, same⟩ :=
      compatible_gap_reduces next read cost left right period positive backLeft backRight whole word admissible
    rw [same]
    exact shortBounds short length valid

theorem decoder_iff_period_extrema [DecidableEq R] (next : S → S) (read : S → A → R)
    (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices read cost choose) (left right : S) (period r : Nat)
    (positive : 0 < period)
    (backLeft : clockOrbit next left period = left)
    (backRight : clockOrbit next right period = right) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    fitsExtrema 0 (matchingExtrema next cost choose period left right) ∧
    ∀ ticks < period, fitsExtrema (↑(r + r) : Int) (matchingExtrema next cost choose ticks left right) := by
  rw [decoder_iff_period_word_bounds next read cost left right period r positive backLeft backRight,
    fits_extrema_iff_word_bounds next read cost choose certified left right period 0]
  constructor
  · rintro ⟨allPeriod, bounds⟩
    refine ⟨?_, ?_⟩
    · intro word length valid
      have zero := allPeriod word length valid
      simp [zero]
    · intro ticks short
      apply (fits_extrema_iff_word_bounds next read cost choose certified left right ticks (↑(r + r) : Int)).mpr
      intro word length valid
      exact bounds word (length.symm ▸ short) valid
  · rintro ⟨allPeriod, bounds⟩
    refine ⟨?_, ?_⟩
    · intro word length valid
      have zero := allPeriod word length valid
      omega
    · intro word length valid
      exact (fits_extrema_iff_word_bounds next read cost choose certified left right word.length
        (↑(r + r) : Int)).mp (bounds word.length length) word rfl valid

end Omega.Computability.ArchiveMatchingPeriod
