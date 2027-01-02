/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Adjugate

/-!
Omega original.

A relation between the elements of two structures with the operations of a commutative ring that is
respected by the operations relates the determinants of entrywise related matrices. No law of a ring
is needed, so one of the structures may consist of intervals or of sequences.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

variable {A B : Type} {relation : A → A → Prop} {relation' : B → B → Prop}

/-- The relation holds between the constants zero and one of the two structures, and it is respected
by sum, product and negation. -/
structure Respected (r : CommRingOps A relation) (s : CommRingOps B relation') (S : A → B → Prop) :
    Prop where
  zero : S r.zero s.zero
  one : S r.one s.one
  add : ∀ {a a' b b'}, S a b → S a' b' → S (r.add a a') (s.add b b')
  mul : ∀ {a a' b b'}, S a b → S a' b' → S (r.mul a a') (s.mul b b')
  neg : ∀ {a b}, S a b → S (r.neg a) (s.neg b)

/-- Choices between related values are related. -/
theorem pick_related {S : A → B → Prop} {a a' : A} {b b' : B} (h : S a b) (h' : S a' b')
    (i j : Nat) : S (pick a a' i j) (pick b b' i j) :=
  Nat.rec (motive := fun i => ∀ j : Nat, S (pick a a' i j) (pick b b' i j))
    (fun j => Nat.casesOn (motive := fun j : Nat =>
        S (pick a a' Nat.zero j) (pick b b' Nat.zero j)) j h (fun _ => h'))
    (fun i ih j => Nat.casesOn (motive := fun j : Nat =>
        S (pick a a' i.succ j) (pick b b' i.succ j)) j h' (fun j => ih j)) i j

variable {r : CommRingOps A relation} {s : CommRingOps B relation'} {S : A → B → Prop}

private theorem expand_related (h : Respected r s S) {m : Nat → Nat → A} {m' : Nat → Nat → B}
    (entries : ∀ i j, S (m i j) (m' i j)) (c : Nat) (rows : List Nat) :
    ∀ (g : List (Nat → A) → A) (g' : List (Nat → B) → B),
      (∀ k, S (g (each m k)) (g' (each m' k))) →
        S (expand r c g (each m rows)) (expand s c g' (each m' rows)) :=
  List.rec (motive := fun rows => ∀ (g : List (Nat → A) → A) (g' : List (Nat → B) → B),
      (∀ k, S (g (each m k)) (g' (each m' k))) →
        S (expand r c g (each m rows)) (expand s c g' (each m' rows))) (fun _ _ _ => h.zero)
    (fun i rows ih _ _ same => h.add (h.mul (entries i c) (same rows))
      (h.neg (ih _ _ (fun k => same (.cons i k))))) rows

/-- If a relation is respected by the operations of two structures and relates the entries of two
matrices, then it relates their determinants. -/
theorem det_related (h : Respected r s S) (n : Nat) {m : Nat → Nat → A} {m' : Nat → Nat → B}
    (entries : ∀ i j, S (m i j) (m' i j)) : S (det r n m) (det s n m') :=
  have all : ∀ c (rows : List Nat), S (minor r n c (each m rows)) (minor s n c (each m' rows)) :=
    Nat.rec (motive := fun n => ∀ c (rows : List Nat),
        S (minor r n c (each m rows)) (minor s n c (each m' rows)))
      (fun _ rows => List.casesOn (motive := fun rows =>
          S (minor r Nat.zero _ (each m rows)) (minor s Nat.zero _ (each m' rows))) rows h.one
        (fun _ _ => h.zero))
      (fun _ ih c rows => expand_related h entries c rows _ _ (ih c.succ)) n
  Eq.subst (motive := fun l => S (minor r n Nat.zero l) (det s n m'))
    (each_rowsFrom m n Nat.zero (fun i => i))
    (Eq.subst (motive := fun l =>
        S (minor r n Nat.zero (each m (rowsFrom n Nat.zero (fun i => i)))) (minor s n Nat.zero l))
      (each_rowsFrom m' n Nat.zero (fun i => i)) (all Nat.zero (rowsFrom n Nat.zero (fun i => i))))

/-- If a relation is respected by the operations of two structures and relates the entries of two
matrices, then it relates the entries of their adjugates. -/
theorem adjugate_related (h : Respected r s S) (n : Nat) {m : Nat → Nat → A} {m' : Nat → Nat → B}
    (entries : ∀ i j, S (m i j) (m' i j)) (i k : Nat) :
    S (adjugate r n m i k) (adjugate s n m' i k) :=
  det_related h n (fun a b => pick_related (A := Nat → A) (B := Nat → B)
    (S := fun u u' => ∀ b, S (u b) (u' b))
    (fun b => pick_related h.one h.zero i b) (entries a) k a b)

/-- If a relation is respected by the operations and relates `y` to `y'` and the entries of `m` to
those of `m'`, then it relates the entries of `y 1 - m` to those of `y' 1 - m'`. -/
theorem entry_related (h : Respected r s S) {y : A} {y' : B} (hy : S y y') {m : Nat → Nat → A}
    {m' : Nat → Nat → B} (entries : ∀ i j, S (m i j) (m' i j)) (i j : Nat) :
    S (r.sub (pick y r.zero i j) (m i j)) (s.sub (pick y' s.zero i j) (m' i j)) :=
  h.add (pick_related hy h.zero i j) (h.neg (entries i j))

end Omega.Determinant
