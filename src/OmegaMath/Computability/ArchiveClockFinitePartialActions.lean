/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockFiniteActions
public import OmegaMath.Computability.ArchiveClockPartialActions
import all OmegaMath.Computability.ArchiveClockFiniteActions

/-! Omega original.

Compute the least radius for finite state and action lists when action
legality varies and each legal action uses the same successor.
-/

public section

namespace Omega.Computability.ArchiveFinitePartialActions

open Omega.Computability.ArchiveFiniteActions
open Omega.Computability.ArchiveMatchingActions
open Omega.Computability.ArchivePartialActions

variable {S A R : Type}

theorem partial_starts_iff_tagged [DecidableEq S] [DecidableEq R] (next : S → S)
    (legal : S → A → Bool) (reading : S → A → R) (cost : S → A → Int) (starts : List S) (r : Nat) :
    HasUniformArchiveDecoder (partialStep next legal reading) cost equalReading starts r ↔
    HasUniformArchiveDecoder (step next (taggedReading legal reading)) cost equalReading starts r := by
  rw [decoder_iff_member_pairs (partialStep next legal reading) _ cost starts r,
    decoder_iff_member_pairs (step next (taggedReading legal reading)) _ cost starts r]
  simp only [partial_decoder_iff_tagged]

/-- With complete state and action lists, return the least integer decoder
radius, or report that no finite radius works. -/
@[expose] def partialStartsRadius [DecidableEq S] [DecidableEq R] (next : S → S)
    (legal : S → A → Bool) (reading : S → A → R) (cost : S → A → Int)
    (states : List S) (actions : List A) (starts : List S) : Option Nat :=
  startsRadius next (taggedReading legal reading) cost states actions starts

theorem partialStartsRadius_correct [DecidableEq S] [DecidableEq R] (next : S → S)
    (legal : S → A → Bool) (reading : S → A → R) (cost : S → A → Int)
    (states : List S) (actions : List A) (allStates : ∀ s, s ∈ states) (allActions : ∀ a, a ∈ actions)
    (starts : List S) (r : Nat) :
    HasUniformArchiveDecoder (partialStep next legal reading) cost equalReading starts r ↔
    ∃ radius, partialStartsRadius next legal reading cost states actions starts = some radius ∧ radius ≤ r := by
  rw [partial_starts_iff_tagged]
  exact startsRadius_correct next (taggedReading legal reading) cost states actions allStates allActions starts r

end Omega.Computability.ArchiveFinitePartialActions
