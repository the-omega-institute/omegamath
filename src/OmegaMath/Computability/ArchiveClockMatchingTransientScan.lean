/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockMatchingScan
public import OmegaMath.Computability.ArchiveClockMatchingTransient
import all OmegaMath.Computability.ArchiveClockMatchingScan
import all OmegaMath.Computability.ArchiveClockOneActionPeriod

/-! Omega original.

Carry the signed prefix extrema across the cycle entry. The scan determines
whether every matching full return adds zero and computes the largest gap
among the earlier matching prefixes.
-/

public section

namespace Omega.Computability.ArchiveMatchingTransientScan

open Omega.Computability Omega.Computability.ArchiveTables
open Omega.Computability.ArchiveMatchingActions Omega.Computability.ArchiveMatchingScan
open Omega.Computability.ArchiveMatchingTransient
variable {S A R : Type}

theorem scan_append (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (tail : Nat) :
    ∀ entry left right lo hi cap,
      scan next cost choose (entry + tail) left right lo hi cap =
      let before := scan next cost choose entry left right lo hi cap
      match before.fst with
      | none => before
      | some seed =>
        scan next cost choose tail (clockOrbit next left entry) (clockOrbit next right entry)
          seed.fst seed.snd before.snd
  | 0, left, right, lo, hi, cap => by simp [scan, clockOrbit]
  | entry + 1, left, right, lo, hi, cap => by
    have shift : entry + 1 + tail = (entry + tail) + 1 := by omega
    rw [shift]
    cases first : choose left right with
    | none => simp [scan, first]
    | some pair =>
      simp only [scan, first, ← clockOrbit_shift]
      exact scan_append next cost choose tail entry (next left) (next right) _ _ _

@[expose] def transientRadius (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (left right : S) (entry period : Nat) : Option Nat :=
  let lead := scan next cost choose entry left right 0 0 0
  match lead.fst with
  | none => some (archiveRoundedHalf lead.snd)
  | some seed =>
    let tail := scan next cost choose period (clockOrbit next left entry) (clockOrbit next right entry)
      seed.fst seed.snd lead.snd
    match tail.fst with
    | none => some (archiveRoundedHalf tail.snd)
    | some closed =>
      if closed.fst = seed.fst ∧ closed.snd = seed.snd then
        some (archiveRoundedHalf tail.snd)
      else none

private theorem scan_before_bound (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices read cost choose)
    (left right : S) (ticks r : Nat) :
    archiveRoundedHalf (scan next cost choose ticks left right 0 0 0).snd ≤ r ↔
      ∀ n < ticks, fitsExtrema (↑(r + r) : Int) (matchingExtrema next cost choose n left right) := by
  rw [scan_eq, Nat.zero_max]
  let spread := maxBefore next cost choose left right 0 0 ticks
  have half := archiveRoundedHalf_le_iff spread r
  change archiveRoundedHalf spread ≤ r ↔ spread ≤ r + r at half
  exact half.trans (maxBefore_fits next read cost choose certified left right (r + r) ticks)

theorem transientRadius_correct [DecidableEq R] (next : S → S) (read : S → A → R)
    (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices read cost choose) (left right : S) (entry period r : Nat)
    (positive : 0 < period)
    (backLeft : clockOrbit next left (entry + period) = clockOrbit next left entry)
    (backRight : clockOrbit next right (entry + period) = clockOrbit next right entry) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    ∃ radius, transientRadius next cost choose left right entry period = some radius ∧ radius ≤ r := by
  rw [decoder_iff_entry_period_extrema next read cost choose certified left right entry period r positive
    backLeft backRight]
  rw [← scan_before_bound next read cost choose certified left right (entry + period) r, scan_append]
  have leadRange : (scan next cost choose entry left right 0 0 0).fst =
      matchingExtrema next cost choose entry left right := by rw [scan_eq, shifted_unbiased]
  unfold transientRadius
  cases initial : scan next cost choose entry left right 0 0 0 with
  | mk range prefixMax =>
    rw [initial] at leadRange
    cases range with
    | none => simp [← leadRange]
    | some seed =>
      dsimp only at leadRange
      let startLeft := clockOrbit next left entry
      let startRight := clockOrbit next right entry
      rw [← leadRange]
      change (some seed = none ∨ fitsExtrema 0
          (matchingExtrema next cost choose period startLeft startRight)) ∧ _ ↔ _
      simp only [Option.some_ne_none, false_or]
      have later := scan_eq next cost choose period startLeft startRight seed.fst seed.snd prefixMax
      have laterRange := congrArg PProd.fst later
      dsimp only at laterRange
      change (scan next cost choose period startLeft startRight seed.fst seed.snd prefixMax).fst =
        shifted next cost choose startLeft startRight seed.fst seed.snd period at laterRange
      cases result : matchingExtrema next cost choose period startLeft startRight with
      | none =>
        simp only [shifted, result, Option.map_none] at laterRange
        rw [laterRange]
        simp [fitsExtrema]
      | some ext =>
        have ordered := extrema_ordered next read cost choose certified startLeft startRight period ext result
        have zero : fitsExtrema 0 (some ext) ↔ ext.fst = 0 ∧ ext.snd = 0 := by
          simp only [fitsExtrema, Int.neg_zero]
          constructor <;> (rintro ⟨a, b⟩; constructor <;> omega)
        simp only [shifted, result, Option.map_some] at laterRange
        rw [laterRange, zero]
        by_cases cancels : ext.fst = 0 ∧ ext.snd = 0
        · simp [cancels]
        · have moved : ¬ (seed.fst + ext.fst = seed.fst ∧ seed.snd + ext.snd = seed.snd) := by
            rintro ⟨lo, hi⟩
            exact cancels ⟨by omega, by omega⟩
          simp [cancels, moved]

end Omega.Computability.ArchiveMatchingTransientScan
