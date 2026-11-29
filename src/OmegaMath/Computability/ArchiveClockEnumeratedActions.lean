/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockMatchingScan
import Init.Data.List.MinMax

/-! Omega original.

A complete list of actions supplies the extremizing actions needed by the
period scan. The list is filtered by equality of the two readings before
selecting the smallest and largest signed cost differences.
-/

public section

namespace Omega.Computability.ArchiveEnumeratedActions

open Omega.Computability Omega.Computability.ArchiveTables
open Omega.Computability.ArchiveMatchingActions Omega.Computability.ArchiveMatchingScan
variable {S A R : Type}

@[expose] def select [DecidableEq R] (read : S → A → R) (cost : S → A → Int)
    (actions : List A) (left right : S) : Option (PProd A A) :=
  let shared := actions.filter (fun action => equalReading (read right action) (read left action))
  let gap := chargeDifference cost left right
  if h : shared = [] then none else some (PProd.mk (shared.minOn gap h) (shared.maxOn gap h))

theorem select_correct [DecidableEq R] (read : S → A → R) (cost : S → A → Int)
    (actions : List A) (complete : ∀ a, a ∈ actions) :
    CertifiesChoices read cost (select read cost actions) := by
  intro left right
  let shared := actions.filter (fun action => equalReading (read right action) (read left action))
  let gap := chargeDifference cost left right
  have valid : ∀ action, action ∈ shared ↔ read right action = read left action := by
    intro action
    simp [shared, List.mem_filter, complete action, equalReading]
  by_cases noneShared : shared = []
  · have emptyChoice : select read cost actions left right = none := by
      change (if h : shared = [] then none else some (PProd.mk (shared.minOn gap h) (shared.maxOn gap h))) = none
      rw [dite_eq_left noneShared]
    rw [emptyChoice]
    intro action agreement
    have member := (valid action).mpr agreement
    simp [noneShared] at member
  · have exactChoice : select read cost actions left right =
        some ⟨shared.minOn gap noneShared, shared.maxOn gap noneShared⟩ := by
      change (if h : shared = [] then none else some (PProd.mk (shared.minOn gap h) (shared.maxOn gap h))) = _
      rw [dite_eq_right noneShared]
    rw [exactChoice]
    refine ⟨(valid _).mp List.minOn_mem, (valid _).mp List.maxOn_mem, ?_⟩
    intro action agreement
    have member := (valid action).mpr agreement
    exact ⟨List.apply_minOn_le_of_mem member, List.le_apply_maxOn_of_mem member⟩

@[expose] def enumeratedPeriodRadius [DecidableEq R] (next : S → S) (read : S → A → R) (cost : S → A → Int)
    (actions : List A) (left right : S) (period : Nat) : Option Nat :=
  periodRadius next cost (select read cost actions) left right period

theorem enumeratedPeriodRadius_correct [DecidableEq R] (next : S → S)
    (read : S → A → R) (cost : S → A → Int)
    (actions : List A) (complete : ∀ a, a ∈ actions) (left right : S) (period r : Nat)
    (positive : 0 < period) (backLeft : clockOrbit next left period = left)
    (backRight : clockOrbit next right period = right) :
    HasUniformArchiveDecoder (step next read) cost equalReading [left, right] r ↔
    ∃ minimumRadius, enumeratedPeriodRadius next read cost actions left right period = some minimumRadius ∧
      minimumRadius ≤ r :=
  periodRadius_correct next read cost (select read cost actions) (select_correct read cost actions complete)
    left right period r positive backLeft backRight

end Omega.Computability.ArchiveEnumeratedActions
