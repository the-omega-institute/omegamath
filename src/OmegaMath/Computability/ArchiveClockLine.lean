/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockPairBudget
public import OmegaMath.Computability.ArchiveClockListing

/-! Omega original.

The ends of a line of places, steps along the line in both directions, and the list of places.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
universe u

section Line
variable {H : Nat}

/-- The highest place. -/
def archiveLineTop (H : Nat) : ArchiveLine H := ⟨H, Nat.zero, rfl⟩

/-- The lowest place. -/
def archiveLineBottom (H : Nat) : ArchiveLine H := ⟨Nat.zero, H, Nat.zero_add H⟩

/-- Every place is in the list of places. -/
theorem archiveLinePlaces_mem (x : ArchiveLine H) : List.Mem x (archiveLinePlaces H) :=
  (archiveStartAt_mem_iff x _).mpr (archiveLinePlaces_complete x)

/-- The list of places has no repetition. -/
theorem archiveLinePlaces_nodup (H : Nat) : (archiveLinePlaces H).Nodup :=
  (archiveStartAt_nodup_iff _).mpr archiveLinePlaces_injective

/-- Go one place up, with a given value at the highest place. -/
def archiveRaise {T : Type u} (x : ArchiveLine H) (atTop : T) (go : ArchiveLine H → T) : T :=
  ArchiveLine.casesOn (motive := fun _ => T) x (fun b a => Nat.casesOn
    (motive := fun a => Eq (b.add a) H → T) a (fun _ => atTop)
    (fun a h => go ⟨b.succ, a, (Nat.succ_add b a).trans h⟩))

/-- Go one place down, with a given value at the lowest place. -/
def archiveDrop {T : Type u} (x : ArchiveLine H) (atLow : T) (go : ArchiveLine H → T) : T :=
  ArchiveLine.casesOn (motive := fun _ => T) x (fun b a => Nat.casesOn
    (motive := fun b => Eq (b.add a) H → T) b (fun _ => atLow)
    (fun b h => go ⟨b, a.succ, (Nat.succ_add b a).symm.trans h⟩))

/-- To prove something for all places, treat the highest place and the places with one above. -/
theorem archiveLine_byRaise {P : ArchiveLine H → Prop} (top : P (archiveLineTop H))
    (step : ∀ (b a : Nat) (h : Eq (b.add a.succ) H), P ⟨b, a.succ, h⟩) (x : ArchiveLine H) : P x :=
  ArchiveLine.casesOn (motive := P) x (fun b a => Nat.casesOn
    (motive := fun a => ∀ h : Eq (b.add a) H, P ⟨b, a, h⟩) a
    (fun h => Eq.subst (motive := P) (ArchiveLine.ext (x := archiveLineTop H)
      (y := ArchiveLine.mk b Nat.zero h) h.symm) top)
    (fun a h => step b a h))

/-- To prove something for all places, treat the lowest place and the places with one below. -/
theorem archiveLine_byDrop {P : ArchiveLine H → Prop} (low : P (archiveLineBottom H))
    (step : ∀ (b a : Nat) (h : Eq (b.succ.add a) H), P ⟨b.succ, a, h⟩) (x : ArchiveLine H) : P x :=
  ArchiveLine.casesOn (motive := P) x (fun b a => Nat.casesOn
    (motive := fun b => ∀ h : Eq (b.add a) H, P ⟨b, a, h⟩) b
    (fun h => Eq.subst (motive := P) (ArchiveLine.ext (x := archiveLineBottom H)
      (y := ArchiveLine.mk Nat.zero a h) rfl) low)
    (fun b h => step b a h))

end Line

end Omega.Computability
