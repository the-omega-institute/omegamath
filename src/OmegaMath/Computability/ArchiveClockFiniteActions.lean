/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockOrbitReturn
public import OmegaMath.Computability.ArchiveClockEnumeratedActions
public import OmegaMath.Computability.ArchiveClockMatchingTransientScan
import all OmegaMath.Computability.ArchiveClockUniformRadius
import Init.Omega

/-! Omega original.

Find the common orbit window from the state list, select the extremizing
matching actions from the action list, and compute the least decoder radius.
-/

public section

namespace Omega.Computability.ArchiveFiniteActions

open Omega.Computability.ArchiveMatchingActions
open Omega.Computability.ArchiveOrbitReturn
open Omega.Computability.ArchiveEnumeratedActions (select select_correct)
open Omega.Computability.ArchiveMatchingTransientScan (transientRadius transientRadius_correct)

variable {S A R : Type}

/-- Compute the least radius for a pair of starts using complete lists of states
and actions. An absent result means that the pair has no finite radius. -/
@[expose] def pairRadius [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A) (left right : S) : Option Nat := do
  let (entry, period) ← jointOrbitReturn next states left right
  transientRadius next cost (select reading cost actions) left right entry period

theorem pairRadius_correct [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A)
    (allStates : ∀ state, state ∈ states) (allActions : ∀ action, action ∈ actions) (left right : S) (r : Nat) :
    HasUniformArchiveDecoder (step next reading) cost equalReading [left, right] r ↔
    ∃ radius, pairRadius next reading cost states actions left right = some radius ∧ radius ≤ r := by
  obtain ⟨entry, period, window, positive, backLeft, backRight⟩ :=
    jointOrbitReturn_exists next states allStates left right
  have range := transientRadius_correct next reading cost (select reading cost actions)
    (select_correct reading cost actions allActions) left right entry period r positive backLeft backRight
  simpa [pairRadius, window] using range

private theorem archiveStartAt_getElem (starts : List S) (index : Nat) :
    archiveStartAt starts index = starts[index]? := by
  induction starts generalizing index with
  | nil => rfl
  | cons state tail ih =>
    cases index with
    | zero => rfl
    | succ index => exact ih index

private theorem decoder_iff_member_pairs [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (starts : List S) (r : Nat) :
    HasUniformArchiveDecoder (step next reading) cost equalReading starts r ↔
      ∀ left ∈ starts, ∀ right ∈ starts,
        HasUniformArchiveDecoder (step next reading) cost equalReading [left, right] r := by
  simp only [decoder_iff_all_pair_gaps]
  constructor
  · intro global left hasLeft right hasRight i j x y hx hy
    have memberX := List.mem_of_getElem? ((archiveStartAt_getElem _ _).symm.trans hx)
    have memberY := List.mem_of_getElem? ((archiveStartAt_getElem _ _).symm.trans hy)
    have inList : ∀ state ∈ [left, right], state ∈ starts := by
      intro state member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim (fun atLeft => atLeft.symm ▸ hasLeft) (fun atRight => atRight.symm ▸ hasRight)
    obtain ⟨xi, hxAt⟩ := List.mem_iff_getElem?.mp (inList x memberX)
    obtain ⟨yj, hyAt⟩ := List.mem_iff_getElem?.mp (inList y memberY)
    exact global xi yj x y ((archiveStartAt_getElem _ _).trans hxAt) ((archiveStartAt_getElem _ _).trans hyAt)
  · intro pair i j left right hx hy
    have hasLeft := List.mem_of_getElem? ((archiveStartAt_getElem _ _).symm.trans hx)
    have hasRight := List.mem_of_getElem? ((archiveStartAt_getElem _ _).symm.trans hy)
    exact pair left hasLeft right hasRight 0 1 left right rfl rfl

@[expose] def maximumRadius {T : Type} (query : T → Option Nat) : List T → Option Nat
  | [] => some 0
  | input :: rest =>
    match query input with
    | none => none
    | some here => (maximumRadius query rest).map (max here)

private theorem maximumRadius_correct {T : Type} (query : T → Option Nat) (limit : Nat) :
    ∀ inputs, (∃ radius, maximumRadius query inputs = some radius ∧ radius ≤ limit) ↔
      ∀ input ∈ inputs, ∃ radius, query input = some radius ∧ radius ≤ limit
  | [] => by simp [maximumRadius]
  | input :: rest => by
    have earlier := maximumRadius_correct query limit rest
    cases current : query input with
    | none =>
      simp only [maximumRadius, current, reduceCtorEq, false_and, exists_false]
      exact ⟨False.elim, fun all => by simpa [current] using all input List.mem_cons_self⟩
    | some here =>
      cases later : maximumRadius query rest with
      | none =>
        simp only [maximumRadius, current, later, Option.map_none, reduceCtorEq, false_and, exists_false]
        exact ⟨False.elim, fun all => by
          have found := earlier.mpr (fun item member => all item (List.mem_cons_of_mem input member))
          simp [later] at found⟩
      | some there =>
        have computed : maximumRadius query (input :: rest) = some (max here there) := by
          simp [maximumRadius, current, later]
        rw [computed]
        constructor
        · rintro ⟨radius, result, fits⟩ item member
          have both := Nat.max_le.mp (show max here there ≤ limit from (Option.some.inj result).symm ▸ fits)
          rcases List.mem_cons.mp member with same | tail
          · subst item
            exact ⟨here, current, both.1⟩
          · exact earlier.mp ⟨there, later, both.2⟩ item tail
        · intro all
          obtain ⟨radius, fromHead, fitsHead⟩ := all input List.mem_cons_self
          obtain ⟨radiusTail, fromTail, fitsTail⟩ := earlier.mpr
            (fun item member => all item (List.mem_cons_of_mem input member))
          have hereExact : here = radius := Option.some.inj (current.symm.trans fromHead)
          have thereExact : there = radiusTail := Option.some.inj (later.symm.trans fromTail)
          exact ⟨max here there, rfl, Nat.max_le.mpr
            ⟨hereExact.symm ▸ fitsHead, thereExact.symm ▸ fitsTail⟩⟩

/-- Compute the least uniform radius over all allowed starts. -/
@[expose] def startsRadius [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A) (starts : List S) : Option Nat :=
  maximumRadius (fun left => maximumRadius (pairRadius next reading cost states actions left) starts) starts

theorem startsRadius_correct [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A)
    (allStates : ∀ state, state ∈ states) (allActions : ∀ action, action ∈ actions)
    (starts : List S) (r : Nat) :
    HasUniformArchiveDecoder (step next reading) cost equalReading starts r ↔
    ∃ radius, startsRadius next reading cost states actions starts = some radius ∧ radius ≤ r := by
  rw [decoder_iff_member_pairs]
  unfold startsRadius
  rw [maximumRadius_correct]
  simp only [maximumRadius_correct, ← pairRadius_correct next reading cost states actions allStates allActions]

end Omega.Computability.ArchiveFiniteActions
