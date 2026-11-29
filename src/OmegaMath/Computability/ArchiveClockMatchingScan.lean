/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockMatchingPeriod
import Init.Omega

/-! Omega original.

Scan a return period once, carrying both attained charge extremes and the
largest earlier gap. Stop when matching readings become impossible.
-/

public section

namespace Omega.Computability.ArchiveMatchingScan

open Omega.Computability Omega.Computability.ArchiveTables
open Omega.Computability.ArchiveMatchingActions Omega.Computability.ArchiveMatchingPeriod
variable {S A R : Type}

private def magnitude : Option (PProd Int Int) → Nat
  | none => 0
  | some pair => max pair.fst.natAbs pair.snd.natAbs

private def shifted (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (left right : S) (lo hi : Int) (ticks : Nat) : Option (PProd Int Int) :=
  (matchingExtrema next cost choose ticks left right).map fun pair =>
    ⟨lo + pair.fst, hi + pair.snd⟩

private def maxBefore (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (left right : S) (lo hi : Int) : Nat → Nat
  | 0 => 0
  | ticks + 1 =>
    max (maxBefore next cost choose left right lo hi ticks)
      (magnitude (shifted next cost choose left right lo hi ticks))

@[expose] def scan (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A)) :
    Nat → S → S → Int → Int → Nat → PProd (Option (PProd Int Int)) Nat
  | 0, _, _, lo, hi, largest => ⟨some ⟨lo, hi⟩, largest⟩
  | ticks + 1, left, right, lo, hi, largest =>
    let current := max largest (max lo.natAbs hi.natAbs)
    match choose left right with
    | none => ⟨none, current⟩
    | some pair =>
      scan next cost choose ticks (next left) (next right)
        (lo + chargeDifference cost left right pair.fst)
        (hi + chargeDifference cost left right pair.snd) current

private theorem shifted_zero (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (lo hi : Int) :
    shifted next cost choose left right lo hi 0 = some ⟨lo, hi⟩ := by
  simp [shifted, matchingExtrema]

private theorem shifted_none (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (lo hi : Int)
    (blocked : choose left right = none) (ticks : Nat) :
    shifted next cost choose left right lo hi (ticks + 1) = none := by
  simp [shifted, matchingExtrema, blocked]

private theorem shifted_step (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (lo hi : Int)
    (pair : PProd A A) (found : choose left right = some pair) (ticks : Nat) :
    shifted next cost choose left right lo hi (ticks + 1) =
      shifted next cost choose (next left) (next right)
        (lo + chargeDifference cost left right pair.fst)
        (hi + chargeDifference cost left right pair.snd) ticks := by
  cases tail : matchingExtrema next cost choose ticks (next left) (next right) with
  | none => simp [shifted, matchingExtrema, found, tail]
  | some extrema => simp [shifted, matchingExtrema, found, tail, Int.add_assoc]

private theorem maxBefore_blocked (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (lo hi : Int)
    (blocked : choose left right = none) :
    ∀ ticks, maxBefore next cost choose left right lo hi (ticks + 1) = max lo.natAbs hi.natAbs
  | 0 => by simp [maxBefore, shifted_zero, magnitude]
  | ticks + 1 => by
    rw [maxBefore, maxBefore_blocked next cost choose left right lo hi blocked ticks,
      shifted_none next cost choose left right lo hi blocked ticks]
    simp [magnitude]

private theorem maxBefore_step (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (lo hi : Int)
    (pair : PProd A A) (found : choose left right = some pair) :
    ∀ ticks, maxBefore next cost choose left right lo hi (ticks + 1) =
      max (max lo.natAbs hi.natAbs) (maxBefore next cost choose (next left) (next right)
        (lo + chargeDifference cost left right pair.fst)
        (hi + chargeDifference cost left right pair.snd) ticks)
  | 0 => by simp [maxBefore, shifted_zero, magnitude]
  | ticks + 1 => by
    rw [maxBefore, maxBefore_step next cost choose left right lo hi pair found ticks,
      shifted_step next cost choose left right lo hi pair found ticks]
    simp only [maxBefore, Nat.max_assoc]

private theorem scan_eq (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A)) :
    ∀ ticks left right lo hi largest,
      scan next cost choose ticks left right lo hi largest =
        ⟨shifted next cost choose left right lo hi ticks,
          max largest (maxBefore next cost choose left right lo hi ticks)⟩
  | 0, _, _, _, _, _ => by simp [scan, shifted_zero, maxBefore]
  | ticks + 1, left, right, lo, hi, largest => by
    cases found : choose left right with
    | none =>
      rw [scan, found, shifted_none next cost choose left right lo hi found ticks,
        maxBefore_blocked next cost choose left right lo hi found ticks]
    | some pair =>
      rw [scan, found]
      dsimp only
      rw [scan_eq next cost choose ticks,
        shifted_step next cost choose left right lo hi pair found ticks,
        maxBefore_step next cost choose left right lo hi pair found ticks, Nat.max_assoc]

private theorem shifted_unbiased (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (ticks : Nat) :
    shifted next cost choose left right 0 0 ticks = matchingExtrema next cost choose ticks left right := by
  unfold shifted
  cases matchingExtrema next cost choose ticks left right with
  | none => rfl
  | some extrema => cases extrema; simp

private theorem extrema_ordered (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices read cost choose)
    (left right : S) (ticks : Nat) (pair : PProd Int Int)
    (computed : matchingExtrema next cost choose ticks left right = some pair) :
    pair.fst ≤ pair.snd := by
  have good := matchingExtrema_correct next read cost choose certified ticks left right
  rw [computed] at good
  obtain ⟨bounds, ⟨lowWord, length, valid, exactGap⟩, _⟩ := good
  exact exactGap ▸ (bounds lowWord length valid).2

private theorem magnitude_fits (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices read cost choose)
    (left right : S) (ticks width : Nat) :
    magnitude (matchingExtrema next cost choose ticks left right) ≤ width ↔
    fitsExtrema (width : Int) (matchingExtrema next cost choose ticks left right) := by
  cases computed : matchingExtrema next cost choose ticks left right with
  | none => simp [magnitude, fitsExtrema]
  | some pair =>
    have ordered := extrema_ordered next read cost choose certified left right ticks pair computed
    simp only [magnitude, fitsExtrema, Nat.max_le]
    constructor
    · rintro ⟨low, high⟩
      constructor <;> omega
    · rintro ⟨low, high⟩
      constructor <;> omega

private theorem maxBefore_fits (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices read cost choose)
    (left right : S) (width : Nat) :
    ∀ period, maxBefore next cost choose left right 0 0 period ≤ width ↔
      ∀ ticks < period, fitsExtrema (width : Int) (matchingExtrema next cost choose ticks left right)
  | 0 => by simp [maxBefore]
  | period + 1 => by
    have earlier := maxBefore_fits next read cost choose certified left right width period
    simp only [maxBefore, Nat.max_le, earlier, shifted_unbiased,
      magnitude_fits next read cost choose certified left right]
    exact ⟨fun ⟨prefixes, last⟩ ticks short =>
      (Nat.lt_succ_iff_lt_or_eq.mp short).elim (prefixes ticks) (fun equal => equal.symm ▸ last),
      fun fits => ⟨fun ticks short => fits ticks (Nat.lt_trans short (Nat.lt_succ_self period)),
        fits period (Nat.lt_succ_self period)⟩⟩

/-- For a joint positive return period, compute the least decoder radius.
An absent result means a compatible word around the period has nonzero gap. -/
@[expose] def periodRadius (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (left right : S) (period : Nat) : Option Nat :=
  let result := scan next cost choose period left right 0 0 0
  match result.fst with
  | none => some (archiveRoundedHalf result.snd)
  | some pair =>
    if pair.fst = 0 ∧ pair.snd = 0 then some (archiveRoundedHalf result.snd) else none

theorem periodRadius_correct [DecidableEq R] (next : S → S) (read : S → A → R)
    (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices read cost choose) (left right : S) (period r : Nat)
    (positive : 0 < period) (backLeft : clockOrbit next left period = left)
    (backRight : clockOrbit next right period = right) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    ∃ minimumRadius, periodRadius next cost choose left right period = some minimumRadius ∧ minimumRadius ≤ r := by
  rw [decoder_iff_period_extrema next read cost choose certified left right period r positive backLeft backRight]
  unfold periodRadius
  rw [scan_eq, shifted_unbiased, Nat.zero_max]
  let width := maxBefore next cost choose left right 0 0 period
  have rounded := archiveRoundedHalf_le_iff width r
  change archiveRoundedHalf width ≤ r ↔ width ≤ r + r at rounded
  have within := maxBefore_fits next read cost choose certified left right (r + r) period
  change width ≤ r + r ↔ _ at within
  rw [← within, ← rounded]
  cases computed : matchingExtrema next cost choose period left right with
  | none => simp [fitsExtrema, width]
  | some pair =>
    have ordered := extrema_ordered next read cost choose certified left right period pair computed
    have zero : fitsExtrema 0 (some pair) ↔ pair.fst = 0 ∧ pair.snd = 0 := by
      simp only [fitsExtrema, Int.neg_zero]
      constructor <;> (rintro ⟨lo, hi⟩; constructor <;> omega)
    rw [zero]
    by_cases cancels : pair.fst = 0 ∧ pair.snd = 0 <;> simp [cancels, width]

end Omega.Computability.ArchiveMatchingScan
