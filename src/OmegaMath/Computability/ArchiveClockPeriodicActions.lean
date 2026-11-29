/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega

/-! Omega original.

With an action-independent successor and a constant reading, a pair of
possible starts follows the same state orbit for every action word. At each
phase the two replay charges can differ by an amount that depends on the
action. A uniform radius exists exactly when every full period cancels.
-/

public section

namespace Omega.Computability.ArchivePeriodicActions

open Omega.Computability.ArchiveTables

structure Phase (A : Type) where
  difference : A → Int
  lowerAction : A
  upperAction : A
  bounds : ∀ a, difference lowerAction ≤ difference a ∧ difference a ≤ difference upperAction

variable {A : Type}

@[expose] def signedTotal (phases : List (Phase A)) (actions : List A) : Int :=
  (List.zipWith (fun phase action => phase.difference action) phases actions).sum

@[expose] def minimum (phases : List (Phase A)) : Int :=
  (phases.map fun phase => phase.difference phase.lowerAction).sum

@[expose] def maximum (phases : List (Phase A)) : Int :=
  (phases.map fun phase => phase.difference phase.upperAction).sum

theorem limits (phases : List (Phase A)) (actions : List A)
    (sameLength : phases.length = actions.length) :
    minimum phases ≤ signedTotal phases actions ∧ signedTotal phases actions ≤ maximum phases := by
  induction phases generalizing actions with
  | nil => simp [minimum, maximum, signedTotal]
  | cons phase phases ih =>
    cases actions with
    | nil => simp at sameLength
    | cons action actions =>
      have tail := ih actions (Nat.succ.inj sameLength)
      have front := phase.bounds action
      simp only [minimum, maximum, signedTotal, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
      constructor <;> omega

theorem minimum_attained (phases : List (Phase A)) :
    signedTotal phases (phases.map Phase.lowerAction) = minimum phases := by
  induction phases with
  | nil => rfl
  | cons phase phases ih =>
    simp only [signedTotal, minimum, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
    omega

theorem maximum_attained (phases : List (Phase A)) :
    signedTotal phases (phases.map Phase.upperAction) = maximum phases := by
  induction phases with
  | nil => rfl
  | cons phase phases ih =>
    simp only [signedTotal, maximum, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
    omega

private theorem minimum_le_maximum (phases : List (Phase A)) : minimum phases ≤ maximum phases := by
  have h := limits phases (phases.map Phase.lowerAction) (List.length_map ..).symm
  rw [minimum_attained] at h
  exact h.2

private theorem phase_ranges (phases : List (Phase A)) :
    minimum phases = maximum phases ↔
    ∀ phase ∈ phases, phase.difference phase.lowerAction = phase.difference phase.upperAction := by
  induction phases with
  | nil => simp [minimum, maximum]
  | cons phase phases ih =>
    have tail := minimum_le_maximum phases
    have front := (phase.bounds phase.lowerAction).2
    rw [List.forall_mem_cons, ← ih]
    simp only [minimum, maximum, List.map_cons, List.sum_cons] at *
    exact ⟨fun equal => ⟨by omega, by omega⟩, fun ⟨equalFront, equalTail⟩ => by omega⟩

theorem zero_period (phases : List (Phase A)) :
    (∀ actions, phases.length = actions.length → signedTotal phases actions = 0) ↔
    minimum phases = 0 ∧
    (∀ phase ∈ phases, phase.difference phase.lowerAction = phase.difference phase.upperAction) := by
  constructor
  · intro all
    have low := all (phases.map Phase.lowerAction) (List.length_map ..).symm
    have high := all (phases.map Phase.upperAction) (List.length_map ..).symm
    rw [minimum_attained] at low
    rw [maximum_attained] at high
    exact ⟨low, (phase_ranges phases).mp (low.trans high.symm)⟩
  · intro ⟨low, ranges⟩ actions sameLength
    have high := (phase_ranges phases).mpr ranges
    have bound := limits phases actions sameLength
    omega

private theorem signedTotal_append (lead trail : List (Phase A)) (first rest : List A)
    (aligned : lead.length = first.length) :
    signedTotal (lead ++ trail) (first ++ rest) =
      signedTotal lead first + signedTotal trail rest := by
  induction lead generalizing first with
  | nil =>
    cases first with
    | nil => simp [signedTotal]
    | cons action actions => simp at aligned
  | cons phase lead ih =>
    cases first with
    | nil => simp at aligned
    | cons action actions =>
      have later := ih actions (Nat.succ.inj aligned)
      simpa [signedTotal, List.zipWith_cons_cons, Int.add_assoc] using
        congrArg (phase.difference action + ·) later

private def blocks {T : Type} (word : List T) : Nat → List T
  | 0 => []
  | n + 1 => word ++ blocks word n

private theorem signedTotal_blocks (phases : List (Phase A)) (word : List A)
    (aligned : phases.length = word.length) (n : Nat) :
    signedTotal (blocks phases n) (blocks word n) = (n : Int) * signedTotal phases word := by
  induction n with
  | zero => simp [blocks, signedTotal]
  | succ n ih =>
    simp only [blocks, signedTotal_append _ _ _ _ aligned, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem bounded_repetitions (phases : List (Phase A)) :
    (∃ width : Int, 0 ≤ width ∧ ∀ word, phases.length = word.length → ∀ n,
      -width ≤ signedTotal (blocks phases n) (blocks word n) ∧
      signedTotal (blocks phases n) (blocks word n) ≤ width) ↔
    minimum phases = 0 ∧
    (∀ phase ∈ phases, phase.difference phase.lowerAction = phase.difference phase.upperAction) := by
  rw [← zero_period]
  constructor
  · rintro ⟨width, nonnegative, fits⟩ word aligned
    have chosen := fits word aligned (width.toNat + 1)
    rw [signedTotal_blocks _ _ aligned] at chosen
    have tooLong : width < (↑(width.toNat + 1) : Int) := by omega
    have countNonnegative : 0 ≤ (↑(width.toNat + 1) : Int) := by omega
    have nonzeroCases : signedTotal phases word ≤ -1 ∨
        signedTotal phases word = 0 ∨ 1 ≤ signedTotal phases word := by omega
    rcases nonzeroCases with negative | equal | positive
    · have h := Int.mul_le_mul_of_nonneg_left negative countNonnegative
      simp only [Int.mul_neg, Int.mul_one] at h
      omega
    · exact equal
    · have h := Int.mul_le_mul_of_nonneg_left positive countNonnegative
      rw [Int.mul_one] at h
      omega
  · intro zero
    refine ⟨0, by omega, ?_⟩
    intro word aligned n
    rw [signedTotal_blocks _ _ aligned, zero word aligned, Int.mul_zero]
    omega

variable {S : Type}

@[expose] def orbitPhases (next : S → S) (phaseOf : S → S → Phase A) :
    Nat → S → S → List (Phase A)
  | 0, _, _ => []
  | ticks + 1, left, right =>
    phaseOf left right :: orbitPhases next phaseOf ticks (next left) (next right)

@[expose] def costAlong (next : S → S) (cost : S → A → Int) :
    List A → S → Int
  | [], _ => 0
  | action :: rest, state => cost state action + costAlong next cost rest (next state)

theorem orbit_length (next : S → S) (phaseOf : S → S → Phase A) (n : Nat) (left right : S) :
    (orbitPhases next phaseOf n left right).length = n := by
  induction n generalizing left right with
  | zero => simp [orbitPhases]
  | succ n ih => simp [orbitPhases, ih]

theorem orbit_phase_gap (next : S → S) (cost : S → A → Int) (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (word : List A) (left right : S) :
    signedTotal (orbitPhases next phaseOf word.length left right) word =
      costAlong next cost word left - costAlong next cost word right := by
  induction word generalizing left right with
  | nil => simp [signedTotal, orbitPhases, costAlong]
  | cons action rest ih =>
    have suffix := ih (next left) (next right)
    simp only [List.length_cons, orbitPhases, signedTotal, List.zipWith_cons_cons, List.sum_cons,
      costAlong, correct] at *
    omega

private theorem cost_append (next : S → S) (cost : S → A → Int) (first rest : List A) (start : S) :
    costAlong next cost (first ++ rest) start =
      costAlong next cost first start + costAlong next cost rest (clockOrbit next start first.length) := by
  induction first generalizing start with
  | nil => simp [costAlong, clockOrbit]
  | cons action first ih => simp only [List.cons_append, List.length_cons, costAlong, ih, clockOrbit_shift, Int.add_assoc]

private theorem repeated_orbit_gap (next : S → S) (cost : S → A → Int) (word : List A)
    (left right : S) (returnsLeft : clockOrbit next left word.length = left)
    (returnsRight : clockOrbit next right word.length = right) (n : Nat) :
    costAlong next cost (blocks word n) left - costAlong next cost (blocks word n) right =
      (n : Int) * (costAlong next cost word left - costAlong next cost word right) := by
  induction n with
  | zero => simp [blocks, costAlong]
  | succ n ih =>
    simp only [blocks, cost_append, returnsLeft, returnsRight, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem all_period_words_zero (next : S → S) (cost : S → A → Int) (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (period : Nat) (left right : S) :
    (∀ word, word.length = period → costAlong next cost word left = costAlong next cost word right) ↔
      minimum (orbitPhases next phaseOf period left right) = 0 ∧
      (∀ phase ∈ orbitPhases next phaseOf period left right,
        phase.difference phase.lowerAction = phase.difference phase.upperAction) := by
  rw [← zero_period]
  simp only [orbit_length]
  constructor
  · intro all word length
    have gap := orbit_phase_gap next cost phaseOf correct word left right
    rw [length, gap, all word length.symm, Int.sub_self]
  · intro all word length
    have gap := orbit_phase_gap next cost phaseOf correct word left right
    rw [length, all word length.symm] at gap
    omega

theorem word_cost_reduces_to_remainder (next : S → S) (cost : S → A → Int)
    (period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left period = left) (returnsRight : clockOrbit next right period = right)
    (zero : ∀ word, word.length = period → costAlong next cost word left = costAlong next cost word right)
    (word : List A) :
    ∃ suffix : List A, suffix.length < period ∧
      costAlong next cost word left - costAlong next cost word right =
        costAlong next cost suffix left - costAlong next cost suffix right := by
  by_cases short : word.length < period
  · exact ⟨word, short, rfl⟩
  have enough : period ≤ word.length := by omega
  have prefixLength : (word.take period).length = period := by simp [Nat.min_eq_left enough]
  have lengthDrop : (word.drop period).length < word.length := by
    simp only [List.length_drop]
    omega
  have gap : costAlong next cost word left - costAlong next cost word right =
      costAlong next cost (word.drop period) left - costAlong next cost (word.drop period) right := by
    have splitWord := List.take_append_drop period word
    have leftCost := cost_append next cost (word.take period) (word.drop period) left
    have rightCost := cost_append next cost (word.take period) (word.drop period) right
    rw [splitWord, prefixLength, returnsLeft] at leftCost
    rw [splitWord, prefixLength, returnsRight] at rightCost
    have cancel := zero (word.take period) prefixLength
    omega
  obtain ⟨suffix, within, suffixGap⟩ := word_cost_reduces_to_remainder
    next cost period positive left right returnsLeft returnsRight zero (word.drop period)
  exact ⟨suffix, within, gap.trans suffixGap⟩
termination_by word.length

private theorem finite_prefix_bounds (lower upper : Nat → Int) :
    ∀ period, ∃ cap : Int, 0 ≤ cap ∧ ∀ ticks < period, -cap ≤ lower ticks ∧ upper ticks ≤ cap
  | 0 => ⟨0, by omega, fun _ empty => False.elim (by omega)⟩
  | period + 1 => by
    obtain ⟨cap, nonnegative, fits⟩ := finite_prefix_bounds lower upper period
    let wider : Int := cap + (lower period).natAbs + (upper period).natAbs
    refine ⟨wider, by dsimp [wider]; omega, ?_⟩
    intro ticks within
    by_cases equal : ticks = period
    · subst ticks
      dsimp [wider]
      constructor <;> omega
    · have earlier := fits ticks (by omega)
      dsimp [wider]
      constructor <;> omega

theorem bounded_orbit_iff (next : S → S) (cost : S → A → Int) (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left period = left) (returnsRight : clockOrbit next right period = right) :
    (∃ cap : Int, 0 ≤ cap ∧ ∀ word,
      -cap ≤ costAlong next cost word left - costAlong next cost word right ∧
      costAlong next cost word left - costAlong next cost word right ≤ cap) ↔
    minimum (orbitPhases next phaseOf period left right) = 0 ∧
    (∀ phase ∈ orbitPhases next phaseOf period left right,
      phase.difference phase.lowerAction = phase.difference phase.upperAction) := by
  constructor
  · rintro ⟨cap, nonnegative, fits⟩
    refine (bounded_repetitions (orbitPhases next phaseOf period left right)).mp ?_
    refine ⟨cap, nonnegative, ?_⟩
    intro word aligned n
    have length := (orbit_length next phaseOf period left right).symm.trans aligned
    have replay := orbit_phase_gap next cost phaseOf correct word left right
    rw [← length] at replay
    rw [signedTotal_blocks _ _ aligned, replay,
      ← repeated_orbit_gap next cost word left right (length ▸ returnsLeft) (length ▸ returnsRight) n]
    exact fits (blocks word n)
  · intro cancel
    have zero := (all_period_words_zero next cost phaseOf correct period left right).mpr cancel
    let phases := fun ticks => orbitPhases next phaseOf ticks left right
    obtain ⟨cap, nonnegative, fits⟩ := finite_prefix_bounds
      (fun ticks => minimum (phases ticks)) (fun ticks => maximum (phases ticks)) period
    refine ⟨cap, nonnegative, ?_⟩
    intro word
    obtain ⟨suffix, short, exactGap⟩ :=
      word_cost_reduces_to_remainder next cost period positive left right returnsLeft returnsRight zero word
    have extremes := limits (phases suffix.length) suffix (orbit_length next phaseOf suffix.length left right)
    change minimum (orbitPhases next phaseOf suffix.length left right) ≤ _ ∧ _ ≤ _ at extremes
    have fitted := fits suffix.length short
    have replay := orbit_phase_gap next cost phaseOf correct suffix left right
    rw [exactGap, ← replay]
    exact ⟨Int.le_trans fitted.1 extremes.1, Int.le_trans extremes.2 fitted.2⟩

open Omega.Computability

@[expose] def fixedStep (next : S → S) (state : S) (_ : A) : Option (PProd S PUnit.{1}) :=
  some ⟨next state, .unit⟩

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

private theorem replay_costAlong (next : S → S) (cost : S → A → Int) (word : List A) (start : S) :
    replayArchiveClock (fixedStep next) cost sameReading (record word) start =
      some (costAlong next cost word start) := by
  induction word generalizing start with
  | nil => rfl
  | cons action rest ih =>
    change Option.map (cost start action).add
      (replayArchiveClock (fixedStep next) cost sameReading (record rest) (next start)) = _
    rw [ih]
    rfl

private theorem start_in_pair (left right state : S) (index : Nat)
    (present : archiveStartAt [left, right] index = .some state) : state = left ∨ state = right := by
  cases index with
  | zero => exact Or.inl (Option.some.inj present).symm
  | succ index =>
    cases index with
    | zero => exact Or.inr (Option.some.inj present).symm
    | succ _ => cases present

theorem decoder_iff_word_bounds (next : S → S) (cost : S → A → Int) (left right : S) (r : Nat) :
    HasUniformArchiveDecoder (fixedStep next) cost sameReading [left, right] r ↔
    ∀ word,
      -(↑(r + r) : Int) ≤ costAlong next cost word left - costAlong next cost word right ∧
      costAlong next cost word left - costAlong next cost word right ≤ (↑(r + r) : Int) := by
  rw [decoder_iff_all_pair_gaps]
  constructor
  · intro fits word
    have h := fits 0 1 left right rfl rfl (record word)
      (costAlong next cost word left) (costAlong next cost word right)
      (replay_costAlong next cost word left) (replay_costAlong next cost word right)
    have direct := h.1
    have reverse := h.2
    change costAlong next cost word left - costAlong next cost word right ≤ (↑(r + r) : Int) at direct
    change costAlong next cost word right - costAlong next cost word left ≤ (↑(r + r) : Int) at reverse
    exact ⟨by omega, direct⟩
  · intro fits xIndex yIndex x y hx hy archive xCost yCost hxc hyc
    let word := actionWord archive
    have replayX := replay_costAlong next cost word x
    have replayY := replay_costAlong next cost word y
    have covers : record word = archive := record_actionWord archive
    rw [covers] at replayX replayY
    have exactX := Option.some.inj (hxc.symm.trans replayX)
    have exactY := Option.some.inj (hyc.symm.trans replayY)
    have gapBounds := fits word
    change xCost - yCost ≤ (↑(r + r) : Int) ∧ yCost - xCost ≤ (↑(r + r) : Int)
    rw [exactX, exactY]
    rcases start_in_pair left right x xIndex hx with rfl | rfl <;>
      rcases start_in_pair _ _ y yIndex hy with rfl | rfl <;> constructor <;> omega

/-- A finite radius exists exactly when each phase has the same difference
for every action and the sum of those differences over the period is zero. -/
theorem finite_decoder_iff (next : S → S) (cost : S → A → Int) (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left period = left) (returnsRight : clockOrbit next right period = right) :
    (∃ r, HasUniformArchiveDecoder (fixedStep next) cost sameReading [left, right] r) ↔
    minimum (orbitPhases next phaseOf period left right) = 0 ∧
    (∀ phase ∈ orbitPhases next phaseOf period left right,
      phase.difference phase.lowerAction = phase.difference phase.upperAction) := by
  rw [← bounded_orbit_iff next cost phaseOf correct period positive left right returnsLeft returnsRight]
  constructor
  · rintro ⟨r, radius⟩
    exact ⟨(↑(r + r) : Int), by omega, (decoder_iff_word_bounds next cost left right r).mp radius⟩
  · rintro ⟨cap, nonnegative, fits⟩
    refine ⟨archiveRoundedHalf cap.natAbs, (decoder_iff_word_bounds next cost left right _).mpr ?_⟩
    intro word
    have rounded := (archiveRoundedHalf_le_iff cap.natAbs (archiveRoundedHalf cap.natAbs)).mp (Nat.le_refl _)
    change cap.natAbs ≤ archiveRoundedHalf cap.natAbs + archiveRoundedHalf cap.natAbs at rounded
    have chosen := fits word
    constructor <;> omega

/-- Once full periods cancel, checking all shorter prefixes characterizes the
radii that work for archives of every length. -/
theorem radius_iff_period_prefixes (next : S → S) (cost : S → A → Int) (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left period = left) (returnsRight : clockOrbit next right period = right)
    (r : Nat) :
    HasUniformArchiveDecoder (fixedStep next) cost sameReading [left, right] r ↔
    (minimum (orbitPhases next phaseOf period left right) = 0 ∧
      (∀ phase ∈ orbitPhases next phaseOf period left right,
        phase.difference phase.lowerAction = phase.difference phase.upperAction)) ∧
    (∀ ticks < period,
      -(↑(r + r) : Int) ≤ minimum (orbitPhases next phaseOf ticks left right) ∧
      maximum (orbitPhases next phaseOf ticks left right) ≤ (↑(r + r) : Int)) := by
  constructor
  · intro radius
    refine ⟨(finite_decoder_iff next cost phaseOf correct period positive left right
      returnsLeft returnsRight).mp ⟨r, radius⟩, ?_⟩
    intro ticks _
    let phases := orbitPhases next phaseOf ticks left right
    let minWord := phases.map Phase.lowerAction
    let maxWord := phases.map Phase.upperAction
    have minLength : minWord.length = ticks :=
      (List.length_map ..).trans (orbit_length next phaseOf ticks left right)
    have maxLength : maxWord.length = ticks :=
      (List.length_map ..).trans (orbit_length next phaseOf ticks left right)
    have minGap := orbit_phase_gap next cost phaseOf correct minWord left right
    rw [minLength] at minGap
    change signedTotal phases minWord = _ at minGap
    rw [minimum_attained] at minGap
    have maxGap := orbit_phase_gap next cost phaseOf correct maxWord left right
    rw [maxLength] at maxGap
    change signedTotal phases maxWord = _ at maxGap
    rw [maximum_attained] at maxGap
    have fits := (decoder_iff_word_bounds next cost left right r).mp radius
    exact ⟨minGap.symm ▸ (fits minWord).1, maxGap.symm ▸ (fits maxWord).2⟩
  · rintro ⟨cancel, prefixBounds⟩
    apply (decoder_iff_word_bounds next cost left right r).mpr
    intro word
    have zero := (all_period_words_zero next cost phaseOf correct period left right).mpr cancel
    obtain ⟨suffix, short, exactGap⟩ :=
      word_cost_reduces_to_remainder next cost period positive left right returnsLeft returnsRight zero word
    have extremes := limits (orbitPhases next phaseOf suffix.length left right) suffix
      (orbit_length next phaseOf suffix.length left right)
    have fitted := prefixBounds suffix.length short
    have replay := orbit_phase_gap next cost phaseOf correct suffix left right
    rw [exactGap, ← replay]
    exact ⟨Int.le_trans fitted.1 extremes.1, Int.le_trans extremes.2 fitted.2⟩

private def prefixGapByLength (next : S → S) (phaseOf : S → S → Phase A)
    (left right : S) (low high : Int) : Nat → Nat
  | 0 => 0
  | ticks + 1 =>
    let phases := orbitPhases next phaseOf ticks left right
    max (prefixGapByLength next phaseOf left right low high ticks)
      (max (low + minimum phases).natAbs (high + maximum phases).natAbs)

/-- Scan from the given states, signed prefix extremes, and largest gap so far. -/
@[expose] def scanPrefixGap (next : S → S) (phaseOf : S → S → Phase A) :
    Nat → S → S → Int → Int → Nat → Nat
  | 0, _, _, _, _, largest => largest
  | ticks + 1, left, right, low, high, largest =>
    let phase := phaseOf left right
    let current := max low.natAbs high.natAbs
    scanPrefixGap next phaseOf ticks (next left) (next right)
      (low + phase.difference phase.lowerAction) (high + phase.difference phase.upperAction)
      (max largest current)

private theorem prefixGapByLength_step (next : S → S) (phaseOf : S → S → Phase A) :
    ∀ ticks left right low high,
      prefixGapByLength next phaseOf left right low high (ticks + 1) =
      max (max low.natAbs high.natAbs)
        (prefixGapByLength next phaseOf (next left) (next right)
          (low + (phaseOf left right).difference (phaseOf left right).lowerAction)
          (high + (phaseOf left right).difference (phaseOf left right).upperAction) ticks)
  | 0, _, _, _, _ => by simp [prefixGapByLength, orbitPhases, minimum, maximum]
  | ticks + 1, left, right, low, high => by
    rw [prefixGapByLength, prefixGapByLength_step next phaseOf ticks left right low high]
    simp only [prefixGapByLength, orbitPhases, minimum, maximum, List.map_cons, List.sum_cons,
      Nat.max_assoc, Int.add_assoc]

private theorem scanPrefixGap_eq (next : S → S) (phaseOf : S → S → Phase A) :
    ∀ ticks left right low high largest,
      scanPrefixGap next phaseOf ticks left right low high largest =
        max largest (prefixGapByLength next phaseOf left right low high ticks)
  | 0, _, _, _, _, _ => by simp [scanPrefixGap, prefixGapByLength]
  | ticks + 1, left, right, low, high, largest => by
    rw [scanPrefixGap, scanPrefixGap_eq next phaseOf ticks, prefixGapByLength_step, Nat.max_assoc]

/-- The largest absolute signed gap over all shorter words, computed by
maintaining both extreme prefix charges along one pass through the orbit. -/
@[expose] def maximumPrefixGap (next : S → S) (phaseOf : S → S → Phase A)
    (left right : S) (period : Nat) : Nat :=
  scanPrefixGap next phaseOf period left right 0 0 0

private theorem prefixGapByLength_le (next : S → S) (phaseOf : S → S → Phase A)
    (left right : S) (width : Nat) :
    ∀ period, prefixGapByLength next phaseOf left right 0 0 period ≤ width ↔
    ∀ ticks < period,
      -(width : Int) ≤ minimum (orbitPhases next phaseOf ticks left right) ∧
      maximum (orbitPhases next phaseOf ticks left right) ≤ (width : Int)
  | 0 => by simp [prefixGapByLength]
  | period + 1 => by
    let phases := orbitPhases next phaseOf period left right
    have ordered := minimum_le_maximum phases
    have earlier := prefixGapByLength_le next phaseOf left right width period
    simp only [prefixGapByLength, Int.zero_add, Nat.max_le, earlier]
    constructor
    · rintro ⟨previousBounds, lowerMagnitude, upperMagnitude⟩ ticks short
      rcases Nat.lt_succ_iff_lt_or_eq.mp short with previous | last
      · exact previousBounds ticks previous
      · subst ticks
        exact ⟨by omega, by omega⟩
    · intro bounds
      have last := bounds period (Nat.lt_succ_self period)
      change -(width : Int) ≤ minimum phases ∧ maximum phases ≤ (width : Int) at last
      refine ⟨fun ticks short => bounds ticks (Nat.lt_trans short (Nat.lt_succ_self period)), ?_, ?_⟩
      · change (minimum phases).natAbs ≤ width
        omega
      · change (maximum phases).natAbs ≤ width
        omega

private theorem maximumPrefixGap_le (next : S → S) (phaseOf : S → S → Phase A)
    (left right : S) (width period : Nat) :
    maximumPrefixGap next phaseOf left right period ≤ width ↔
    ∀ ticks < period,
      -(width : Int) ≤ minimum (orbitPhases next phaseOf ticks left right) ∧
      maximum (orbitPhases next phaseOf ticks left right) ≤ (width : Int) := by
  rw [maximumPrefixGap, scanPrefixGap_eq, Nat.zero_max]
  exact prefixGapByLength_le next phaseOf left right width period

/-- When a finite radius exists, the least one is half the maximum prefix
gap rounded up. -/
theorem radius_iff_maximum_prefix_gap (next : S → S) (cost : S → A → Int)
    (phaseOf : S → S → Phase A)
    (correct : ∀ left right action,
      (phaseOf left right).difference action = cost left action - cost right action)
    (period : Nat) (positive : 0 < period) (left right : S)
    (returnsLeft : clockOrbit next left period = left) (returnsRight : clockOrbit next right period = right)
    (r : Nat) :
    HasUniformArchiveDecoder (fixedStep next) cost sameReading [left, right] r ↔
    (minimum (orbitPhases next phaseOf period left right) = 0 ∧
      (∀ phase ∈ orbitPhases next phaseOf period left right,
        phase.difference phase.lowerAction = phase.difference phase.upperAction)) ∧
    archiveRoundedHalf (maximumPrefixGap next phaseOf left right period) ≤ r := by
  have rounded := archiveRoundedHalf_le_iff (maximumPrefixGap next phaseOf left right period) r
  change archiveRoundedHalf (maximumPrefixGap next phaseOf left right period) ≤ r ↔
    maximumPrefixGap next phaseOf left right period ≤ r + r at rounded
  rw [radius_iff_period_prefixes next cost phaseOf correct period positive left right returnsLeft returnsRight,
    ← maximumPrefixGap_le next phaseOf left right (r + r) period, rounded]

end Omega.Computability.ArchivePeriodicActions
