/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockReachableHorizon
import all OmegaMath.Computability.ArchiveClockReachableHorizon

import all OmegaMath.Computability.ArchiveClockIndexedLasso
import all OmegaMath.Computability.ArchiveClockIndexedLassoCompleteness
import all OmegaMath.Computability.ArchiveClockIndexedRadius

/-! Omega original.

Recover a labelled nonzero closed return using the reachable search horizon.
-/

public section
namespace Omega.Computability.ArchiveTables

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

/-- Extract a labelled lasso at the number of distinct off-diagonal reachable rows. -/
def extractIndexedArchiveLassoAtReachableHorizon
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A) (starts : List S) :
    Option (IndexedArchiveLasso S A R) :=
  let graph := archiveIndexedGraph vertices index step cost sameReading actions
  let reachable := reachableIndices graph ((orderedStarts starts).map index)
  let cutoff := (reachable.filter (offDiagonalRow vertices index)).length
  extractIndexedArchiveLassoAt vertices index step cost sameReading actions cutoff starts

theorem extractIndexedArchiveLassoAtReachableHorizon_sound
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (actions : List A) (starts : List S) (w : IndexedArchiveLasso S A R)
    (found : extractIndexedArchiveLassoAtReachableHorizon vertices index step cost
      sameReading actions starts = some w) :
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let roots : List (PProd S S) := starts.flatMap fun x => starts.map fun y => ⟨x,y⟩
    let reachable := reachableIndices graph (roots.map index)
    let cutoff := (reachable.filter (fun row =>
      match vertices[row]? with
      | none => false
      | some p => index ⟨p.fst,p.fst⟩ != row)).length
    w.initial.archive.length + w.cycle.archive.length ≤ cutoff ∧
      ∃ x y, archiveStartAt starts w.leftStart = some x ∧
        archiveStartAt starts w.rightStart = some y ∧
        archiveWeightedWalk step cost w.initial.archive ⟨x,y⟩ w.initial.finalPair w.initial.gap ∧
        archiveWeightedWalk step cost w.cycle.archive w.initial.finalPair w.initial.finalPair w.cycle.gap ∧
        w.cycle.gap ≠ 0 ∧ ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r :=
  extractIndexedArchiveLassoAt_sound vertices index located step cost sameReading reflects actions
    _ starts w found

/-- With complete actions and pair indices, the reachable search returns a certificate
exactly when no finite uniform decoder exists. -/
theorem extractIndexedArchiveLassoAtReachableHorizon_iff_no_uniform_decoder
    (vertices : Array (PProd S S)) (index : PProd S S → Nat)
    (located : ∀ p, vertices[index p]? = some p)
    (step : S → A → Option (PProd S R)) (cost : S → A → Int)
    (sameReading : R → R → Bool) (actions : List A)
    (reflects : ∀ a b, sameReading a b = true ↔ a = b)
    (complete : ∀ a, ∃ i, archiveStartAt actions i = some a) (starts : List S) :
    (∃ w, extractIndexedArchiveLassoAtReachableHorizon vertices index step cost
      sameReading actions starts = some w) ↔ ∀ r, ¬ HasUniformArchiveDecoder step cost sameReading starts r := by
  constructor
  · intro ⟨w, found⟩ r decoder
    obtain ⟨_, _, _, _, _, _, _, _, unbounded⟩ := extractIndexedArchiveLassoAtReachableHorizon_sound
      vertices index located step cost sameReading reflects actions starts w found
    exact unbounded r decoder
  · intro unbounded
    let graph := archiveIndexedGraph vertices index step cost sameReading actions
    let reachable := reachableIndices graph ((orderedStarts starts).map index)
    let cutoff := (reachable.filter (offDiagonalRow vertices index)).length
    let stable := archiveIndexedStableForStarts vertices index step cost sameReading actions cutoff starts
    have correct : stable = true ↔ ∃ r, HasUniformArchiveDecoder step cost sameReading starts r :=
      indexedArchiveStableAtReachableHorizon_iff_has_decoder vertices index located step cost
        sameReading actions reflects complete starts
    have unstable : stable = false := by
      cases test : stable with
      | false => rfl
      | true =>
        obtain ⟨r, decoder⟩ := correct.mp test
        exact (unbounded r decoder).elim
    obtain ⟨w, found, _, _⟩ := extractIndexedArchiveLassoAt_complete_of_unstable vertices index located
      step cost sameReading actions reflects complete starts cutoff (Nat.le_refl cutoff) unstable
    exact ⟨w, found⟩

end Omega.Computability.ArchiveTables
