/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.ListSum
import OmegaInit.Data.Nat.Basic

/-!
Omega original.

The members of a list as a function of their place. A sum over the places of a list is the sum over
the list, and a relation between all earlier and later members holds for the members at two places.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

variable {B : Type}

/-- The member of a list at a place, and `d` at the places behind the list. -/
def memberAt (d : B) (L : List B) : Nat → B :=
  List.rec (motive := fun _ => Nat → B) (fun _ => d)
    (fun b _ rest j => Nat.casesOn (motive := fun _ => B) j b rest) L

/-- At the places of the list the values are members. -/
theorem mem_memberAt (d : B) (L : List B) :
    ∀ j, Nat.lt j L.length → List.Mem (memberAt d L j) L :=
  List.rec (motive := fun L => ∀ j, Nat.lt j L.length → List.Mem (memberAt d L j) L)
    (fun j h => False.elim (Nat.not_lt_zero j h))
    (fun b L ih j => Nat.casesOn (motive := fun j => Nat.lt j L.length.succ →
        List.Mem (memberAt d (List.cons b L) j) (List.cons b L)) j
      (fun _ => List.Mem.head L)
      (fun j h => List.Mem.tail b (ih j (Nat.lt_of_succ_lt_succ h)))) L

/-- A relation between all earlier and later members holds for the members at two places. -/
theorem pairwise_memberAt (d : B) {R : B → B → Prop} {L : List B} (h : List.Pairwise R L) :
    ∀ i j, Nat.lt i j → Nat.lt j L.length → R (memberAt d L i) (memberAt d L j) :=
  List.Pairwise.rec (motive := fun L _ =>
      ∀ i j, Nat.lt i j → Nat.lt j L.length → R (memberAt d L i) (memberAt d L j))
    (fun _ j _ h => False.elim (Nat.not_lt_zero j h))
    (fun {b L} first _ ih i j => Nat.casesOn (motive := fun j => Nat.lt i j →
        Nat.lt j L.length.succ → R (memberAt d (List.cons b L) i) (memberAt d (List.cons b L) j)) j
      (fun l _ => False.elim (Nat.not_lt_zero i l))
      (fun j l h => Nat.casesOn (motive := fun i => Nat.lt i j.succ →
          R (memberAt d (List.cons b L) i) (memberAt d L j)) i
        (fun _ => first _ (mem_memberAt d L j (Nat.lt_of_succ_lt_succ h)))
        (fun i l => ih i j (Nat.lt_of_succ_lt_succ l) (Nat.lt_of_succ_lt_succ h)) l)) h

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- The coefficients of a list of values are the values of the members. -/
theorem coeff_map_memberAt (d : B) (f : B → A) (zero : Eq (f d) r.zero) (L : List B) :
    ∀ j, Eq (coeff r.toCommSemiringOps (List.map f L) j) (f (memberAt d L j)) :=
  List.rec (motive := fun L =>
      ∀ j, Eq (coeff r.toCommSemiringOps (List.map f L) j) (f (memberAt d L j)))
    (fun _ => zero.symm)
    (fun b L ih j => Nat.casesOn (motive := fun j => Eq
        (coeff r.toCommSemiringOps (List.map f (List.cons b L)) j)
        (f (memberAt d (List.cons b L) j))) j rfl ih) L

variable (law : r.Laws)
include law

/-- The sum over the places of a list is the sum over the list. -/
theorem sum_memberAt (d : B) (L : List B) (g : B → A) :
    r.eqv (r.toCommSemiringOps.sum (fun j => g (memberAt d L j)) L.length) (sumOver r L g) :=
  List.rec (motive := fun L => r.eqv
      (r.toCommSemiringOps.sum (fun j => g (memberAt d L j)) L.length) (sumOver r L g))
    (law.refl _)
    (fun b L ih => law.trans
      (law.toCommSemiringLaws.sum_succ_head (fun j => g (memberAt d (List.cons b L) j)) L.length)
      (law.add_congr (law.refl (g b)) ih)) L

end Omega.CoeffList
