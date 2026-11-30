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


private def uncachedStartsRadius [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A) (starts : List S) : Option Nat :=
  maximumRadius (fun left => maximumRadius (pairRadius next reading cost states actions left) starts) starts

private theorem uncachedStartsRadius_correct [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A)
    (allStates : ∀ state, state ∈ states) (allActions : ∀ action, action ∈ actions)
    (starts : List S) (r : Nat) :
    HasUniformArchiveDecoder (step next reading) cost equalReading starts r ↔
    ∃ radius, uncachedStartsRadius next reading cost states actions starts = some radius ∧ radius ≤ r := by
  rw [decoder_iff_member_pairs]
  unfold uncachedStartsRadius
  rw [maximumRadius_correct]
  simp only [maximumRadius_correct, ← pairRadius_correct next reading cost states actions allStates allActions]

abbrev Window := Nat × Nat

@[expose] def cache [DecidableEq S] (next : S → S) (states : List S) :
    List S → Option (List (S × Window))
  | [] => some []
  | state :: rest =>
    match orbitReturn next states state with
    | none => none
    | some window => (cache next states rest).map ((state, window) :: ·)

private theorem cache_filled [DecidableEq S] (next : S → S) (states : List S) :
    ∀ starts rows, cache next states starts = some rows →
      rows.map Prod.fst = starts ∧ ∀ row ∈ rows, orbitReturn next states row.1 = some row.2
  | [], rows, found => by
    have empty : [] = rows := Option.some.inj found
    subst rows
    simp
  | state :: rest, rows, found => by
    cases head : orbitReturn next states state with
    | none => simp [cache, head] at found
    | some window =>
      cases tail : cache next states rest with
      | none => simp [cache, head, tail] at found
      | some remaining =>
        have atRows : (state, window) :: remaining = rows := by simpa [cache, head, tail] using found
        subst rows
        obtain ⟨order, sound⟩ := cache_filled next states rest remaining tail
        refine ⟨by simp [order], ?_⟩
        intro row member
        rcases List.mem_cons.mp member with atHead | inTail
        · subst row
          exact head
        · exact sound row inTail

private theorem cache_miss [DecidableEq S] (next : S → S) (states : List S) :
    ∀ starts, cache next states starts = none →
      ∃ state ∈ starts, orbitReturn next states state = none
  | [], noneFound => by cases noneFound
  | state :: rest, noneFound => by
    cases head : orbitReturn next states state with
    | none => exact ⟨state, List.mem_cons_self, head⟩
    | some window =>
      cases tail : cache next states rest with
      | none =>
        obtain ⟨missing, member, failure⟩ := cache_miss next states rest tail
        exact ⟨missing, List.mem_cons_of_mem state member, failure⟩
      | some remaining => simp [cache, head, tail] at noneFound

@[expose] def startsRadius [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A) (starts : List S) : Option Nat := do
  let rows ← cache next states starts
  let choices := select reading cost actions
  maximumRadius (fun left => maximumRadius (fun right =>
    transientRadius next cost choices left.1 right.1
      (max left.2.1 right.2.1) (Nat.lcm left.2.2 right.2.2)) rows) rows

private theorem same_bounds_with_cache [DecidableEq S] [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (states : List S) (actions : List A)
    (starts : List S) (r : Nat) (rows : List (S × Window))
    (windowCache : cache next states starts = some rows) :
    (∃ radius, startsRadius next reading cost states actions starts = some radius ∧ radius ≤ r) ↔
    ∃ radius, uncachedStartsRadius next reading cost states actions starts = some radius ∧ radius ≤ r := by
  obtain ⟨order, valid⟩ := cache_filled next states starts rows windowCache
  have compute : startsRadius next reading cost states actions starts =
      maximumRadius (fun left => maximumRadius (fun right =>
        transientRadius next cost (select reading cost actions) left.1 right.1
          (max left.2.1 right.2.1) (Nat.lcm left.2.2 right.2.2)) rows) rows := by
    simp [startsRadius, windowCache]
  rw [compute, uncachedStartsRadius, maximumRadius_correct, maximumRadius_correct]
  simp only [maximumRadius_correct]
  have direct : ∀ l ∈ rows, ∀ q ∈ rows,
      transientRadius next cost (select reading cost actions) l.1 q.1
        (max l.2.1 q.2.1) (Nat.lcm l.2.2 q.2.2) =
      pairRadius next reading cost states actions l.1 q.1 := by
    intro l left q right
    obtain ⟨a, ea, pa⟩ := l
    obtain ⟨b, eb, pb⟩ := q
    have lfound : orbitReturn next states a = some (ea, pa) := valid _ left
    have rfound : orbitReturn next states b = some (eb, pb) := valid _ right
    simp [pairRadius, jointOrbitReturn, lfound, rfound]
  constructor
  · intro fits first firstAllowed second secondAllowed
    rw [← order] at firstAllowed secondAllowed
    obtain ⟨l, left, rfl⟩ := List.mem_map.mp firstAllowed
    obtain ⟨q, right, rfl⟩ := List.mem_map.mp secondAllowed
    simpa only [direct l left q right] using fits l left q right
  · intro fits l left q right
    have lmem : l.1 ∈ starts := order ▸ List.mem_map_of_mem left
    have rmem : q.1 ∈ starts := order ▸ List.mem_map_of_mem right
    simpa only [direct l left q right] using fits l.1 lmem q.1 rmem

private theorem cached_radius_same_bounds [DecidableEq S] [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (states : List S) (actions : List A)
    (starts : List S) (r : Nat) :
    (∃ radius, startsRadius next reading cost states actions starts = some radius ∧ radius ≤ r) ↔
    ∃ radius, uncachedStartsRadius next reading cost states actions starts = some radius ∧ radius ≤ r := by
  cases cached : cache next states starts with
  | some rows => exact same_bounds_with_cache next reading cost states actions starts r rows cached
  | none =>
    obtain ⟨missing, allowed, unavailable⟩ := cache_miss next states starts cached
    simp only [startsRadius, cached]
    change (∃ radius, none = some radius ∧ radius ≤ r) ↔ _
    simp only [reduceCtorEq, false_and, exists_false]
    rw [uncachedStartsRadius, maximumRadius_correct]
    simp only [maximumRadius_correct]
    refine ⟨False.elim, fun fits => ?_⟩
    obtain ⟨radius, computed, _⟩ := fits missing allowed missing allowed
    simp [pairRadius, jointOrbitReturn, unavailable] at computed

private theorem option_eq_of_bounds (first second : Option Nat)
    (bounds : ∀ r, (∃ radius, first = some radius ∧ radius ≤ r) ↔
      ∃ radius, second = some radius ∧ radius ≤ r) : first = second := by
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some b =>
      have impossible := (bounds b).mpr ⟨b, rfl, Nat.le_refl _⟩
      simp at impossible
  | some a =>
    cases second with
    | none =>
      have impossible := (bounds a).mp ⟨a, rfl, Nat.le_refl _⟩
      simp at impossible
    | some b =>
      obtain ⟨bl, hb, ble⟩ := (bounds a).mp ⟨a, rfl, Nat.le_refl _⟩
      obtain ⟨al, ha, ale⟩ := (bounds b).mpr ⟨b, rfl, Nat.le_refl _⟩
      have theSame := Nat.le_antisymm ((Option.some.inj ha).symm ▸ ale) ((Option.some.inj hb).symm ▸ ble)
      exact congrArg some theSame

private theorem cached_radius_exact [DecidableEq S] [DecidableEq R] (next : S → S)
    (reading : S → A → R) (cost : S → A → Int) (states : List S) (actions : List A) (starts : List S) :
    startsRadius next reading cost states actions starts =
    uncachedStartsRadius next reading cost states actions starts :=
  option_eq_of_bounds _ _ (cached_radius_same_bounds next reading cost states actions starts)

/-- Compute the least uniform radius over all allowed starts. -/
theorem startsRadius_correct [DecidableEq S] [DecidableEq R] (next : S → S) (reading : S → A → R)
    (cost : S → A → Int) (states : List S) (actions : List A)
    (allStates : ∀ state, state ∈ states) (allActions : ∀ action, action ∈ actions)
    (starts : List S) (r : Nat) :
    HasUniformArchiveDecoder (step next reading) cost equalReading starts r ↔
    ∃ radius, startsRadius next reading cost states actions starts = some radius ∧ radius ≤ r := by
  rw [cached_radius_exact]
  exact uncachedStartsRadius_correct next reading cost states actions allStates allActions starts r

end Omega.Computability.ArchiveFiniteActions
