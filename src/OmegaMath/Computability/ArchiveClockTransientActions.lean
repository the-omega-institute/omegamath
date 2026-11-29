/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockPeriodicActions
import all OmegaMath.Computability.ArchiveClockPeriodicActions
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Omega

/-! Omega original.

Two starts can enter their periodic orbits at different times. A common
return time after both entries gives an exact finite set of archive lengths
for the radius computation, provided all words around that period cancel.
-/

public section

namespace Omega.Computability.ArchiveTransientActions

open Omega.Computability Omega.Computability.ArchiveTables
open Omega.Computability.ArchivePeriodicActions

variable {A S : Type}

private theorem orbit_add (next : S → S) (start : S) (entry period : Nat) :
    clockOrbit next start (entry + period) = clockOrbit next (clockOrbit next start entry) period := by
  induction period with
  | zero => rfl
  | succ period ih => exact congrArg next ih

theorem reduce_after_transient (next : S → S) (cost : S → A → Int)
    (entry period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left (entry + period) = clockOrbit next left entry)
    (returnsRight : clockOrbit next right (entry + period) = clockOrbit next right entry)
    (zero : ∀ word, word.length = period →
      costAlong next cost word (clockOrbit next left entry) =
      costAlong next cost word (clockOrbit next right entry))
    (word : List A) :
    ∃ short : List A, short.length < entry + period ∧
      costAlong next cost word left - costAlong next cost word right =
        costAlong next cost short left - costAlong next cost short right := by
  by_cases brief : word.length < entry
  · exact ⟨word, by omega, rfl⟩
  have enough : entry ≤ word.length := by omega
  have prefixLength : (word.take entry).length = entry := by simp [Nat.min_eq_left enough]
  rw [orbit_add] at returnsLeft returnsRight
  obtain ⟨suffix, short, tailGap⟩ := word_cost_reduces_to_remainder next cost period positive
    (clockOrbit next left entry) (clockOrbit next right entry) returnsLeft returnsRight zero (word.drop entry)
  refine ⟨word.take entry ++ suffix, by simp [prefixLength]; omega, ?_⟩
  have splitWord := List.take_append_drop entry word
  have currentLeft := cost_append next cost (word.take entry) (word.drop entry) left
  have currentRight := cost_append next cost (word.take entry) (word.drop entry) right
  have shorterLeft := cost_append next cost (word.take entry) suffix left
  have shorterRight := cost_append next cost (word.take entry) suffix right
  rw [splitWord, prefixLength] at currentLeft currentRight
  rw [prefixLength] at shorterLeft shorterRight
  omega

private theorem bounded_after_transient (next : S → S) (cost : S → A → Int)
    (entry : Nat) (left right : S) (action : A)
    (before : ∃ cap : Int, 0 ≤ cap ∧ ∀ word,
      -cap ≤ costAlong next cost word left - costAlong next cost word right ∧
      costAlong next cost word left - costAlong next cost word right ≤ cap) :
    ∃ cap : Int, 0 ≤ cap ∧ ∀ word,
      -cap ≤ costAlong next cost word (clockOrbit next left entry) -
        costAlong next cost word (clockOrbit next right entry) ∧
      costAlong next cost word (clockOrbit next left entry) -
        costAlong next cost word (clockOrbit next right entry) ≤ cap := by
  obtain ⟨cap, nonnegative, fits⟩ := before
  refine ⟨cap + cap, by omega, ?_⟩
  intro word
  let lead := List.replicate entry action
  have length : lead.length = entry := List.length_replicate
  have beforeLeft := cost_append next cost lead word left
  have beforeRight := cost_append next cost lead word right
  rw [length] at beforeLeft beforeRight
  have leadBounds := fits lead
  have allBounds := fits (lead ++ word)
  constructor <;> omega

theorem decoder_iff_transient_prefixes (next : S → S) (cost : S → A → Int)
    (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (entry period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left (entry + period) = clockOrbit next left entry)
    (returnsRight : clockOrbit next right (entry + period) = clockOrbit next right entry) (r : Nat) :
    let phases := orbitPhases next phaseOf period (clockOrbit next left entry) (clockOrbit next right entry)
    HasUniformArchiveDecoder (fixedStep next) cost sameReading [left, right] r ↔
    (minimum phases = 0 ∧
      (∀ phase ∈ phases, phase.difference phase.lowerAction = phase.difference phase.upperAction)) ∧
      maximumPrefixGap next phaseOf left right (entry + period) ≤ r + r := by
  let startLeft := clockOrbit next left entry
  let startRight := clockOrbit next right entry
  have returnsTailLeft : clockOrbit next startLeft period = startLeft := by
    simpa only [startLeft, ← orbit_add] using returnsLeft
  have returnsTailRight : clockOrbit next startRight period = startRight := by
    simpa only [startRight, ← orbit_add] using returnsRight
  have stability := bounded_orbit_iff next cost phaseOf correct period positive startLeft startRight
    returnsTailLeft returnsTailRight
  rw [decoder_iff_word_bounds, maximumPrefixGap_le]
  constructor
  · intro whole
    have bounded := bounded_after_transient next cost entry left right (phaseOf left right).lowerAction
      ⟨(↑(r + r) : Int), by omega, whole⟩
    refine ⟨stability.mp bounded, ?_⟩
    intro ticks _
    let phases := orbitPhases next phaseOf ticks left right
    let low := phases.map Phase.lowerAction
    let high := phases.map Phase.upperAction
    have lowLength : low.length = ticks := (List.length_map ..).trans (orbit_length next phaseOf ticks left right)
    have highLength : high.length = ticks := (List.length_map ..).trans (orbit_length next phaseOf ticks left right)
    have lowReplay := orbit_phase_gap next cost phaseOf correct low left right
    have highReplay := orbit_phase_gap next cost phaseOf correct high left right
    rw [lowLength, minimum_attained] at lowReplay
    rw [highLength, maximum_attained] at highReplay
    exact ⟨lowReplay.symm ▸ (whole low).1, highReplay.symm ▸ (whole high).2⟩
  · rintro ⟨cancel, prefixFits⟩ word
    have zero := (all_period_words_zero next cost phaseOf correct period startLeft startRight).mpr cancel
    obtain ⟨suffix, short, sameGap⟩ := reduce_after_transient next cost entry period positive
      left right returnsLeft returnsRight zero word
    have extremes := limits (orbitPhases next phaseOf suffix.length left right) suffix
      (orbit_length next phaseOf suffix.length left right)
    have fitted := prefixFits suffix.length short
    have replay := orbit_phase_gap next cost phaseOf correct suffix left right
    rw [sameGap, ← replay]
    exact ⟨Int.le_trans fitted.1 extremes.1, Int.le_trans extremes.2 fitted.2⟩

theorem decoder_iff_joint_period (next : S → S) (cost : S → A → Int)
    (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (left right : S) (leftEntry rightEntry leftPeriod rightPeriod : Nat)
    (leftPositive : 0 < leftPeriod) (rightPositive : 0 < rightPeriod)
    (leftReturns : clockOrbit next left (leftEntry + leftPeriod) = clockOrbit next left leftEntry)
    (rightReturns : clockOrbit next right (rightEntry + rightPeriod) = clockOrbit next right rightEntry)
    (r : Nat) :
    let entry := max leftEntry rightEntry
    let period := Nat.lcm leftPeriod rightPeriod
    let phases := orbitPhases next phaseOf period (clockOrbit next left entry) (clockOrbit next right entry)
    HasUniformArchiveDecoder (fixedStep next) cost sameReading [left, right] r ↔
    (minimum phases = 0 ∧
      (∀ phase ∈ phases, phase.difference phase.lowerAction = phase.difference phase.upperAction)) ∧
      archiveRoundedHalf (maximumPrefixGap next phaseOf left right (entry + period)) ≤ r := by
  let entry := max leftEntry rightEntry
  let period := Nat.lcm leftPeriod rightPeriod
  have positive : 0 < period := Nat.lcm_pos leftPositive rightPositive
  have leftJoint := clockOrbit_period_at_dvd next left leftEntry leftPeriod entry period
    leftReturns (Nat.le_max_left _ _) (Nat.dvd_lcm_left _ _)
  have rightJoint := clockOrbit_period_at_dvd next right rightEntry rightPeriod entry period
    rightReturns (Nat.le_max_right _ _) (Nat.dvd_lcm_right _ _)
  have rounded := archiveRoundedHalf_le_iff (maximumPrefixGap next phaseOf left right (entry + period)) r
  change archiveRoundedHalf (maximumPrefixGap next phaseOf left right (entry + period)) ≤ r ↔
    maximumPrefixGap next phaseOf left right (entry + period) ≤ r + r at rounded
  dsimp only
  rw [rounded]
  exact decoder_iff_transient_prefixes next cost phaseOf correct entry period positive left right
    leftJoint rightJoint r

end Omega.Computability.ArchiveTransientActions
