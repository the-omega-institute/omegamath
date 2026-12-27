/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Basic
public import OmegaMath.Data.FiniteIndex

/-!
Omega original.

Functions on finitely many indices: case analysis, extension by one value, and choosing
finitely many values at once.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A family of nonempty choices, one for every element of `ι`, has a choosing function. -/
def AxisChoice (ι : Type v) (B : Type w) : Prop :=
  ∀ r : ι → B → Prop, (∀ i, Exists (r i)) → Exists fun f : ι → B => ∀ i, r i (f i)

namespace FiniteIndex

/-- There is no index below zero. -/
theorem elimZero : FiniteIndex Nat.zero → False :=
  FiniteIndex.rec (motive := fun n _ => Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) n)
    True.intro (fun _ _ => True.intro)

private def Covers : (n : Nat) → (FiniteIndex n → Prop) → Prop :=
  Nat.rec (motive := fun n => (FiniteIndex n → Prop) → Prop) (fun _ => True)
    (fun n _ p => And (p .zero) (∀ j : FiniteIndex n, p j.succ))

private theorem of_covers {n : Nat} (i : FiniteIndex n) : ∀ p, Covers n p → p i :=
  FiniteIndex.rec (motive := fun n i => ∀ p, Covers n p → p i)
    (fun _ h => h.left) (fun _ _ _ h => h.right _) i

/-- **Case analysis.** What holds at the first index and at every later one holds at all. -/
theorem all_succ {n : Nat} {p : FiniteIndex n.succ → Prop} (zero : p .zero)
    (succ : ∀ i : FiniteIndex n, p i.succ) (i : FiniteIndex n.succ) : p i :=
  of_covers i p (And.intro zero succ)

/-- Two later indices are equal only if their predecessors are. -/
theorem succ_injective {n : Nat} {i j : FiniteIndex n} (h : Eq i.succ j.succ) : Eq i j :=
  let pred (k : FiniteIndex n.succ) : FiniteIndex n :=
    FiniteIndex.rec (motive := fun m _ => (FiniteIndex m.pred → FiniteIndex n) → FiniteIndex n)
      (fun _ => i) (fun k _ back => back k) k (fun k => k)
  congrArg pred h

/-- The first index is not a later one. -/
theorem zero_ne_succ {n : Nat} (i : FiniteIndex n) : Not (Eq FiniteIndex.zero i.succ) :=
  fun h => Eq.subst (motive := FiniteIndex.rec (motive := fun _ _ => Prop) True
    (fun _ _ => False)) h True.intro

/-- The number of indices before an index. -/
def val {n : Nat} (i : FiniteIndex n) : Nat :=
  FiniteIndex.rec (motive := fun _ _ => Nat) .zero (fun _ k => k.succ) i

/-- Different indices have different numbers of indices before them. -/
theorem val_injective {n : Nat} : ∀ i j : FiniteIndex n, Eq i.val j.val → Eq i j :=
  Nat.rec (motive := fun n => ∀ i j : FiniteIndex n, Eq i.val j.val → Eq i j)
    (fun i _ _ => False.elim (elimZero i))
    (fun n ih => all_succ (n := n)
      (p := fun i => ∀ j : FiniteIndex n.succ, Eq i.val j.val → Eq i j)
      (all_succ (n := n) (p := fun j => Eq Nat.zero j.val → Eq FiniteIndex.zero j)
        (fun _ => rfl) (fun _ h => False.elim (Nat.succ_ne_zero _ h.symm)))
      (fun i => all_succ (n := n) (p := fun j => Eq i.val.succ j.val → Eq i.succ j)
        (fun h => False.elim (Nat.succ_ne_zero _ h))
        (fun j h => congrArg FiniteIndex.succ (ih i j (Nat.succ.inj h))))) n

/-- The function on `n + 1` indices with first value `b` and the later values given by `f`. -/
def extend {B : Type w} {n : Nat} (b : B) (f : FiniteIndex n → B) (i : FiniteIndex n.succ) : B :=
  FiniteIndex.rec (motive := fun m _ => (FiniteIndex m.pred → B) → B)
    (fun _ => b) (fun j _ g => g j) i f

/-- Finitely many choices can be made at once. -/
theorem axisChoice (B : Type w) : ∀ n : Nat, AxisChoice (FiniteIndex n) B :=
  Nat.rec (motive := fun n => AxisChoice (FiniteIndex n) B)
    (fun _ _ => Exists.intro (fun i => False.elim (elimZero i))
      (fun i => False.elim (elimZero i)))
    (fun _ ih r h => Exists.elim (h .zero) (fun b hb =>
      Exists.elim (ih (fun i => r i.succ) (fun i => h i.succ)) (fun f hf =>
        Exists.intro (extend b f) (fun i =>
          all_succ (p := fun i => r i (extend b f i)) hb hf i))))

end FiniteIndex

/-- Choices over `ι` can be made when `ι` is a retract of a type over which they can. -/
theorem AxisChoice.of_retract {ι : Type v} {κ : Type x} {B : Type w} (h : AxisChoice κ B)
    (enter : ι → κ) (back : κ → ι) (same : ∀ i, Eq (back (enter i)) i) : AxisChoice ι B :=
  fun r hr => Exists.elim (h (fun k => r (back k)) (fun k => hr (back k))) (fun f hf =>
    Exists.intro (fun i => f (enter i)) (fun i =>
      Eq.subst (motive := fun j => r j (f (enter i))) (same i) (hf (enter i))))

end Omega
