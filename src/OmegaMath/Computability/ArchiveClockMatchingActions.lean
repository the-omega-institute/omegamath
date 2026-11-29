/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockPeriodicActions
import all OmegaMath.Computability.ArchiveClockPeriodicActions
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega

/-! Omega original.

The next state is independent of the action, while the reading may depend on
both. At each pair of states only actions with matching readings can extend
a common archive. The exact charge extrema add along the pair orbit.
-/

public section
namespace Omega.Computability.ArchiveMatchingActions

open Omega.Computability Omega.Computability.ArchivePeriodicActions
open Omega.Computability.ArchiveTables
variable {S A R : Type}

@[expose] def step (next : S → S) (reading : S → A → R) (state : S) (action : A) :
    Option (PProd S R) := some ⟨next state, reading state action⟩

private def record (next : S → S) (reading : S → A → R) : List A → S → List (PProd A R)
  | [], _ => []
  | action :: tail, state => ⟨action, reading state action⟩ :: record next reading tail (next state)

@[expose] def compatible (next : S → S) (reading : S → A → R) : List A → S → S → Prop
  | [], _, _ => True
  | action :: tail, left, right =>
    reading right action = reading left action ∧ compatible next reading tail (next left) (next right)

@[expose] def equalReading [DecidableEq R] (a b : R) : Bool := decide (a = b)

private theorem replay_of_left_record [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (word : List A) (left right : S) :
    replayArchiveClock (step next reading) cost equalReading (record next reading word left) right =
      some (costAlong next cost word right) ↔ compatible next reading word left right := by
  induction word generalizing left right with
  | nil => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | cons action tail ih =>
    have prev := ih (next left) (next right)
    change Bool.rec none
      (Option.map (cost right action).add (replayArchiveClock (step next reading) cost equalReading
        (record next reading tail (next left)) (next right)))
      (decide (reading right action = reading left action)) =
      some (cost right action + costAlong next cost tail (next right)) ↔
      reading right action = reading left action ∧ compatible next reading tail (next left) (next right)
    by_cases readingMatches : reading right action = reading left action
    · simp only [readingMatches, decide_true, true_and, ← prev]
      generalize replayArchiveClock (step next reading) cost equalReading
        (record next reading tail (next left)) (next right) = value
      cases value with
      | none => simp
      | some amount =>
        simp only [Option.map_some, Option.some.injEq]
        change cost right action + amount = cost right action + costAlong next cost tail (next right) ↔ _
        omega
    · simp [readingMatches]

private theorem compatible_self (next : S → S) (reading : S → A → R) (word : List A) (state : S) :
    compatible next reading word state state := by
  induction word generalizing state with
  | nil => trivial
  | cons action tail ih => exact ⟨rfl, ih (next state)⟩

private theorem replay_witness [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (archive : List (PProd A R)) (start : S) (total : Int)
    (replays : replayArchiveClock (step next reading) cost equalReading archive start = some total) :
    record next reading (archive.map PProd.fst) start = archive ∧
    costAlong next cost (archive.map PProd.fst) start = total := by
  induction archive generalizing start total with
  | nil =>
    change some (0 : Int) = some total at replays
    exact ⟨rfl, Option.some.inj replays⟩
  | cons entry tail ih =>
    obtain ⟨action, observed⟩ := entry
    change Bool.rec none
      (Option.map (cost start action).add (replayArchiveClock (step next reading) cost equalReading
        tail (next start)))
      (decide (reading start action = observed)) = some total at replays
    by_cases readingAgrees : reading start action = observed
    · simp only [readingAgrees, decide_true] at replays
      generalize evidence : replayArchiveClock (step next reading) cost equalReading
        tail (next start) = tailCost at replays
      cases tailCost with
      | none => cases replays
      | some charge =>
        obtain ⟨tailRecord, tailWitness⟩ := ih (next start) charge evidence
        change some (cost start action + charge) = some total at replays
        simp only [List.map_cons, record, costAlong, tailRecord, tailWitness, readingAgrees]
        exact ⟨True.intro, Option.some.inj replays⟩
    · simp [readingAgrees] at replays

theorem compatible_iff_common_archive [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (word : List A) (left right : S) :
    compatible next reading word left right ↔
      ∃ archive : List (PProd A R), archive.map PProd.fst = word ∧
      ∃ x y, replayArchiveClock (step next reading) cost equalReading archive left = some x ∧
        replayArchiveClock (step next reading) cost equalReading archive right = some y := by
  constructor
  · intro readingAgrees
    let archive := record next reading word left
    have projects : ∀ (actions : List A) state,
        (record next reading actions state).map PProd.fst = actions := by
      intro actions
      induction actions with
      | nil => intro; rfl
      | cons action rest ih => intro state; simp [record, ih]
    exact ⟨archive, projects word left, costAlong next cost word left, costAlong next cost word right,
      (replay_of_left_record next reading cost word left left).mpr (compatible_self next reading word left),
      (replay_of_left_record next reading cost word left right).mpr readingAgrees⟩
  · rintro ⟨archive, actions, x, y, first, second⟩
    obtain ⟨canonical, _⟩ := replay_witness next reading cost archive left x first
    obtain ⟨_, total⟩ := replay_witness next reading cost archive right y second
    have rightReplay := second
    rw [← canonical, ← total, actions] at rightReplay
    exact (replay_of_left_record next reading cost word left right).mp rightReplay

theorem compatible_append_iff (next : S → S) (reading : S → A → R) (first rest : List A)
    (left right : S) :
    compatible next reading (first ++ rest) left right ↔
    compatible next reading first left right ∧
      compatible next reading rest (clockOrbit next left first.length) (clockOrbit next right first.length) := by
  induction first generalizing left right with
  | nil => simp [compatible, clockOrbit]
  | cons action tail ih =>
    simp only [List.cons_append, List.length_cons, compatible, ih, clockOrbit_shift, and_assoc]

theorem blocked_after_phase (next : S → S) (reading : S → A → R)
    (left right : S) (ticks : Nat)
    (unmatched : ∀ action, reading (clockOrbit next right ticks) action ≠
      reading (clockOrbit next left ticks) action)
    (word : List A) (longer : ticks < word.length) :
    ¬ compatible next reading word left right := by
  intro valid
  have splitWord := List.take_append_drop ticks word
  have prefixLength : (word.take ticks).length = ticks := by
    simp [Nat.min_eq_left (Nat.le_of_lt longer)]
  have tail := (compatible_append_iff next reading (word.take ticks) (word.drop ticks) left right).mp
    (splitWord.symm ▸ valid)
  have common := tail.2
  rw [prefixLength] at common
  generalize suffix : word.drop ticks = residual at common
  cases residual with
  | nil =>
    have length := congrArg List.length suffix
    simp only [List.length_drop, List.length_nil] at length
    omega
  | cons action remainder => exact unmatched action common.1

theorem decoder_iff_matching_word_bounds [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (left right : S) (r : Nat) :
    HasUniformArchiveDecoder (step next reading) cost equalReading [left, right] r ↔
    ∀ word, compatible next reading word left right →
      -(↑(r + r) : Int) ≤ costAlong next cost word left - costAlong next cost word right ∧
      costAlong next cost word left - costAlong next cost word right ≤ (↑(r + r) : Int) := by
  rw [decoder_iff_all_pair_gaps]
  constructor
  · intro fits word agreement
    have a := (replay_of_left_record next reading cost word left left).mpr
      (compatible_self next reading word left)
    have b := (replay_of_left_record next reading cost word left right).mpr agreement
    have both := fits 0 1 left right rfl rfl (record next reading word left) _ _ a b
    have direct := both.1
    have reverse := both.2
    change costAlong next cost word left - costAlong next cost word right ≤ (↑(r + r) : Int) at direct
    change costAlong next cost word right - costAlong next cost word left ≤ (↑(r + r) : Int) at reverse
    exact ⟨by omega, direct⟩
  · intro fits xIndex yIndex x y hx hy archive xCost yCost replayX replayY
    let word := archive.map PProd.fst
    obtain ⟨_, totalX⟩ := replay_witness next reading cost archive x xCost replayX
    obtain ⟨_, totalY⟩ := replay_witness next reading cost archive y yCost replayY
    change xCost - yCost ≤ (↑(r + r) : Int) ∧ yCost - xCost ≤ (↑(r + r) : Int)
    rw [← totalX, ← totalY]
    have allowedX := start_in_pair left right x xIndex hx
    have allowedY := start_in_pair left right y yIndex hy
    rcases allowedX with hxLeft | hxRight <;> rcases allowedY with hyLeft | hyRight <;> subst x <;> subst y
    · constructor <;> omega
    · have agreement := (compatible_iff_common_archive next reading cost word left right).mpr
        ⟨archive, rfl, xCost, yCost, replayX, replayY⟩
      have bounds := fits word agreement
      dsimp only [word] at bounds
      constructor <;> omega
    · have agreement := (compatible_iff_common_archive next reading cost word left right).mpr
        ⟨archive, rfl, yCost, xCost, replayY, replayX⟩
      have bounds := fits word agreement
      dsimp only [word] at bounds
      constructor <;> omega
    · constructor <;> omega

theorem decoder_iff_before_block [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (left right : S) (ticks r : Nat)
    (unmatched : ∀ action, reading (clockOrbit next right ticks) action ≠
      reading (clockOrbit next left ticks) action) :
    HasUniformArchiveDecoder (step next reading) cost equalReading [left, right] r ↔
    ∀ word, word.length ≤ ticks → compatible next reading word left right →
      -(↑(r + r) : Int) ≤ costAlong next cost word left - costAlong next cost word right ∧
      costAlong next cost word left - costAlong next cost word right ≤ (↑(r + r) : Int) := by
  rw [decoder_iff_matching_word_bounds]
  exact ⟨fun all word _ => all word, fun bounded word agreement =>
    bounded word (Nat.le_of_not_gt (fun long =>
      blocked_after_phase next reading left right ticks unmatched word long agreement)) agreement⟩

@[expose] def chargeDifference (cost : S → A → Int) (left right : S) (action : A) : Int :=
  cost left action - cost right action

@[expose] def wordGap (next : S → S) (cost : S → A → Int) (word : List A) (left right : S) : Int :=
  costAlong next cost word left - costAlong next cost word right

private theorem wordGap_cons (next : S → S) (cost : S → A → Int) (action : A)
    (word : List A) (left right : S) :
    wordGap next cost (action :: word) left right =
      chargeDifference cost left right action + wordGap next cost word (next left) (next right) := by
  simp only [wordGap, costAlong, chargeDifference]
  omega

@[expose] def CertifiesChoices (reading : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) : Prop :=
  ∀ left right,
    match choose left right with
    | none => ∀ action, reading right action ≠ reading left action
    | some extrema =>
      reading right extrema.fst = reading left extrema.fst ∧
      reading right extrema.snd = reading left extrema.snd ∧
      ∀ action, reading right action = reading left action →
        chargeDifference cost left right extrema.fst ≤ chargeDifference cost left right action ∧
        chargeDifference cost left right action ≤ chargeDifference cost left right extrema.snd

@[expose] def matchingExtrema (next : S → S) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) : Nat → S → S → Option (PProd Int Int)
  | 0, _, _ => some ⟨0, 0⟩
  | ticks + 1, left, right => do
    let first ← choose left right
    let rest ← matchingExtrema next cost choose ticks (next left) (next right)
    return ⟨chargeDifference cost left right first.fst + rest.fst,
      chargeDifference cost left right first.snd + rest.snd⟩

@[expose] def ExtremaSpec (next : S → S) (reading : S → A → R) (cost : S → A → Int)
    (ticks : Nat) (left right : S) : Option (PProd Int Int) → Prop
  | none => ∀ word, word.length = ticks → ¬ compatible next reading word left right
  | some extrema =>
    (∀ word, word.length = ticks → compatible next reading word left right →
      extrema.fst ≤ wordGap next cost word left right ∧ wordGap next cost word left right ≤ extrema.snd) ∧
    (∃ word, word.length = ticks ∧ compatible next reading word left right ∧
      wordGap next cost word left right = extrema.fst) ∧
    (∃ word, word.length = ticks ∧ compatible next reading word left right ∧
      wordGap next cost word left right = extrema.snd)

theorem matchingExtrema_correct (next : S → S) (reading : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices reading cost choose) :
    ∀ ticks left right,
      ExtremaSpec next reading cost ticks left right (matchingExtrema next cost choose ticks left right)
  | 0, left, right => by
    refine ⟨?_, ⟨[], rfl, True.intro, by simp [wordGap, costAlong]⟩,
      ⟨[], rfl, True.intro, by simp [wordGap, costAlong]⟩⟩
    intro word length _
    cases word
    · simp [wordGap, costAlong]
    · simp at length
  | ticks + 1, left, right => by
    have first := certified left right
    have tail := matchingExtrema_correct next reading cost choose certified ticks (next left) (next right)
    cases firstChoice : choose left right with
    | none =>
      rw [firstChoice] at first
      simp only [matchingExtrema, firstChoice, ExtremaSpec]
      intro word length valid
      cases word with
      | nil => simp at length
      | cons action rest => exact first action valid.1
    | some firstPair =>
      rw [firstChoice] at first
      cases tailChoice : matchingExtrema next cost choose ticks (next left) (next right) with
      | none =>
        rw [tailChoice] at tail
        simp only [matchingExtrema, firstChoice, tailChoice, ExtremaSpec]
        intro word length valid
        cases word with
        | nil => simp at length
        | cons action rest => exact tail rest (Nat.succ.inj length) valid.2
      | some tailPair =>
        rw [tailChoice] at tail
        simp only [matchingExtrema, firstChoice, tailChoice, ExtremaSpec]
        obtain ⟨bounded, ⟨lowWord, lowLength, lowValid, lowExact⟩,
          ⟨highWord, highLength, highValid, highExact⟩⟩ := tail
        refine ⟨?_, ⟨firstPair.fst :: lowWord, congrArg Nat.succ lowLength,
          ⟨first.1, lowValid⟩, by rw [wordGap_cons, lowExact]⟩,
          ⟨firstPair.snd :: highWord, congrArg Nat.succ highLength,
          ⟨first.2.1, highValid⟩, by rw [wordGap_cons, highExact]⟩⟩
        intro word length valid
        cases word with
        | nil => simp at length
        | cons action rest =>
          have firstBounds := first.2.2 action valid.1
          have tailBounds := bounded rest (Nat.succ.inj length) valid.2
          rw [wordGap_cons]
          dsimp only
          exact ⟨by omega, by omega⟩

@[expose] def fitsExtrema (width : Int) : Option (PProd Int Int) → Prop
  | none => True
  | some extrema => -width ≤ extrema.fst ∧ extrema.snd ≤ width

theorem fits_extrema_iff_word_bounds (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices reading cost choose) (left right : S) (ticks : Nat) (width : Int) :
    fitsExtrema width (matchingExtrema next cost choose ticks left right) ↔
    ∀ word, word.length = ticks → compatible next reading word left right →
      -width ≤ wordGap next cost word left right ∧ wordGap next cost word left right ≤ width := by
  have correct := matchingExtrema_correct next reading cost choose certified ticks left right
  cases result : matchingExtrema next cost choose ticks left right with
  | none =>
    rw [result] at correct
    exact ⟨fun _ word length valid => False.elim (correct word length valid), fun _ => True.intro⟩
  | some extrema =>
    rw [result] at correct
    obtain ⟨bounds, ⟨loWord, loLength, loValid, loExact⟩,
      ⟨hiWord, hiLength, hiValid, hiExact⟩⟩ := correct
    refine ⟨fun fits word length valid => ?_, fun all => ?_⟩
    · exact ⟨Int.le_trans fits.1 (bounds word length valid).1,
        Int.le_trans (bounds word length valid).2 fits.2⟩
    · exact ⟨loExact ▸ (all loWord loLength loValid).1, hiExact ▸ (all hiWord hiLength hiValid).2⟩

theorem decoder_iff_extrema_before_block [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices reading cost choose) (left right : S) (ticks r : Nat)
    (unmatched : ∀ action, reading (clockOrbit next right ticks) action ≠
      reading (clockOrbit next left ticks) action) :
    HasUniformArchiveDecoder (step next reading) cost equalReading [left, right] r ↔
    ∀ n ≤ ticks, fitsExtrema (↑(r + r) : Int) (matchingExtrema next cost choose n left right) := by
  rw [decoder_iff_before_block next reading cost left right ticks r unmatched]
  constructor
  · intro fits n within
    apply (fits_extrema_iff_word_bounds next reading cost choose certified left right n (↑(r + r) : Int)).mpr
    intro word length valid
    exact fits word (length.symm ▸ within) valid
  · intro fits word within valid
    exact (fits_extrema_iff_word_bounds next reading cost choose certified left right word.length
      (↑(r + r) : Int)).mp (fits word.length within) word rfl valid

end Omega.Computability.ArchiveMatchingActions
