/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Basic
public import OmegaMath.Algebra.BigOperators.NewtonErrorBounds

/-!
Omega original.

The change of an integer determinant under a change of all entries, bounded by the sums of the
absolute values in the columns. Both sides are homogeneous of the same degree in the entries, so
the bound for rational matrices follows by clearing a common denominator.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate (values)
open NewtonErrorBounds (Bounded bounded_add bounded_mul)

private def v (i : Nat) : Expr := .var i

private theorem bound_nonneg {a b : Int} (h : Bounded a b) : Int.NonNeg b :=
  NonnegativityCertificate.nonneg (values (.cons a (.cons b .nil))) (v 1)
    (.close 1 0 (.cons 1 (.cons 1 .nil)))
    (.cons ((v 1).sub (v 0)) (.cons ((v 1).sub (v 0).neg) .nil)) rfl ⟨h.left, h.right, True.intro⟩

private theorem bounded_neg {a b : Int} (h : Bounded a b) : Bounded a.neg b :=
  ⟨h.right, Eq.subst (motive := fun t : Int => t.le b) (Int.neg_neg a).symm h.left⟩

private theorem bounded_natAbs (a : Int) : Bounded a (.ofNat a.natAbs) :=
  ⟨Int.le_natAbs, Eq.subst (motive := fun k => a.neg.le (.ofNat k)) (Int.natAbs_neg a)
    Int.le_natAbs⟩

private theorem bounded_eq {a a' b b' : Int} (h : Bounded a b) (e : Eq a a') (f : Eq b b') :
    Bounded a' b' :=
  Eq.subst (motive := fun t => Bounded t b') e (Eq.subst (motive := Bounded a) f h)

variable {I : Type}

private def listSum (m : I → Nat → Int) (l : List I) (j : Nat) : Int :=
  List.rec Int.zero (fun i _ rest => (Int.ofNat (m i j).natAbs).add rest) l

private theorem listSum_tail (m : I → Nat → Int) (i : I) (l : List I) (j : Nat) :
    (listSum m l j).le (listSum m (.cons i l) j) :=
  NonnegativityCertificate.nonneg (values (.cons (.ofNat (m i j).natAbs) (.cons
    (listSum m l j) .nil)))
    (((v 0).add (v 1)).sub (v 1)) (.close 0 0 (.cons 1 .nil)) (.cons (v 0) .nil) rfl
    ⟨.mk _, True.intro⟩

private def Below (m : I → Nat → Int) (l : List I) (s : Nat → Int) : Prop :=
  ∀ j, (listSum m l j).le (s j)

private theorem below_cons (m : I → Nat → Int) (i : I) (l k : List I)
    (h : Below m k (listSum m l)) : Below m (.cons i k) (listSum m (.cons i l)) :=
  fun j => NonnegativityCertificate.nonneg (values (.cons (.ofNat (m i j).natAbs)
      (.cons (listSum m k j) (.cons (listSum m l j) .nil))))
    (((v 0).add (v 2)).sub ((v 0).add (v 1))) (.close 0 0 (.cons 1 .nil))
    (.cons ((v 2).sub (v 1)) .nil) rfl ⟨h j, True.intro⟩

private theorem below_trans (m : I → Nat → Int) (l : List I) {s t : Nat → Int} (h : Below m l s)
    (g : ∀ j, (s j).le (t j)) : Below m l t := fun j => Int.le_trans (h j) (g j)

private theorem expand_bounds (m e : I → Nat → Int) (c : Nat) (K K' : Int) (l : List I)
    (g h : List (Nat → Int) → Int)
    (bounds : ∀ k, Below m k (listSum m l) → Below e k (listSum e l) →
      And (Bounded (g (each m k)) K)
        (Bounded ((h (each (fun i j => (m i j).add (e i j)) k)).sub (g (each m k))) (K'.sub K))) :
    And (Bounded (expand intRing c g (each m l)) ((listSum m l c).mul K))
      (Bounded ((expand intRing c h (each (fun i j => (m i j).add (e i j)) l)).sub
          (expand intRing c g (each m l)))
        ((((listSum m l c).add (listSum e l c)).mul K').sub ((listSum m l c).mul K))) :=
  let new := fun i j => (m i j).add (e i j)
  List.rec (motive := fun l => ∀ g h : List (Nat → Int) → Int,
      (∀ k, Below m k (listSum m l) → Below e k (listSum e l) →
        And (Bounded (g (each m k)) K)
          (Bounded ((h (each new k)).sub (g (each m k))) (K'.sub K))) →
      And (Bounded (expand intRing c g (each m l)) ((listSum m l c).mul K))
        (Bounded ((expand intRing c h (each new l)).sub (expand intRing c g (each m l)))
          ((((listSum m l c).add (listSum e l c)).mul K').sub ((listSum m l c).mul K))))
    (fun _ _ _ =>
      let env := values (.cons K (.cons K' .nil))
      let z : Expr := .const Int.zero
      ⟨bounded_eq (a := Int.zero) (b := Int.zero) ⟨.mk 0, .mk 0⟩ rfl (Expr.certify env z (z.mul
        (v 0)) rfl),
        bounded_eq (a := Int.zero) (b := Int.zero) ⟨.mk 0, .mk 0⟩ rfl
          (Expr.certify env z (((z.add z).mul (v 1)).sub (z.mul (v 0))) rfl)⟩)
    (fun i l ih g h bounds =>
      let X := g (each m l)
      let Y := h (each new l)
      let p : Int := .ofNat (m i c).natAbs
      let q : Int := .ofNat (e i c).natAbs
      have here := bounds l (listSum_tail m i l) (listSum_tail e i l)
      have next := ih (fun k => g (.cons (m i) k)) (fun k => h (.cons (new i) k))
        (fun k hm he => bounds (.cons i k) (below_cons m i l k hm) (below_cons e i l k he))
      have hp := bounded_natAbs (m i c)
      have hq := bounded_natAbs (e i c)
      have hY : Bounded Y K' := bounded_eq (bounded_add here.left here.right)
        (Expr.certify (values (.cons X (.cons Y .nil))) ((v 0).add ((v 1).sub (v 0))) (v 1) rfl)
        (Expr.certify (values (.cons K (.cons K' .nil))) ((v 0).add ((v 1).sub (v 0))) (v 1) rfl)
      let R := expand intRing c (fun k => g (.cons (m i) k)) (each m l)
      let S := expand intRing c (fun k => h (.cons (new i) k)) (each new l)
      ⟨bounded_eq (bounded_add (bounded_mul hp here.left) (bounded_neg next.left)) rfl
          (Expr.certify (values (.cons p (.cons K (.cons (listSum m l c) .nil))))
            (((v 0).mul (v 1)).add ((v 2).mul (v 1))) (((v 0).add (v 2)).mul (v 1)) rfl),
        bounded_eq (bounded_add (bounded_add (bounded_mul hp here.right) (bounded_mul hq hY))
            (bounded_neg next.right))
          (Expr.certify (values (.cons (m i c) (.cons (e i c) (.cons X (.cons Y (.cons R
              (.cons S .nil)))))))
            ((((v 0).mul ((v 3).sub (v 2))).add ((v 1).mul (v 3))).add ((v 5).sub (v 4)).neg)
            ((((v 0).add (v 1)).mul (v 3)).sub (v 5) |>.sub (((v 0).mul (v 2)).sub (v 4))) rfl)
          (Expr.certify (values (.cons p (.cons q (.cons (listSum m l c) (.cons (listSum e l c)
              (.cons K (.cons K' .nil)))))))
            ((((v 0).mul ((v 5).sub (v 4))).add ((v 1).mul (v 5))).add
              ((((v 2).add (v 3)).mul (v 5)).sub ((v 2).mul (v 4))))
            ((((v 0).add (v 2)).add ((v 1).add (v 3))).mul (v 5) |>.sub
              (((v 0).add (v 2)).mul (v 4))) rfl)⟩) l g h bounds

private theorem minor_bounds (m e : I → Nat → Int) (s t : Nat → Int) (n c : Nat) (l : List I)
    (hs : Below m l s) (ht : Below e l t) :
    let P := productFrom intRing n c s
    let P' := productFrom intRing n c (fun j => (s j).add (t j))
    And (Bounded (minor intRing n c (each m l)) P)
      (Bounded ((minor intRing n c (each (fun i j => (m i j).add (e i j)) l)).sub
        (minor intRing n c (each m l))) (P'.sub P)) :=
  let new := fun i j => (m i j).add (e i j)
  Nat.rec (motive := fun n => ∀ (c : Nat) (l : List I), Below m l s → Below e l t →
      And (Bounded (minor intRing n c (each m l)) (productFrom intRing n c s))
        (Bounded ((minor intRing n c (each new l)).sub (minor intRing n c (each m l)))
          ((productFrom intRing n c (fun j => (s j).add (t j))).sub (productFrom intRing n c s))))
    (fun _ l _ _ => List.casesOn (motive := fun l =>
        And (Bounded (minor intRing 0 c (each m l)) Int.one)
          (Bounded ((minor intRing 0 c (each new l)).sub (minor intRing 0 c (each m l)))
            (Int.one.sub Int.one))) l
      ⟨⟨.mk 0, .mk 2⟩, ⟨.mk 0, .mk 0⟩⟩ (fun _ _ => ⟨⟨.mk 1, .mk 1⟩, ⟨.mk 0, .mk 0⟩⟩))
    (fun n ih c l hs ht =>
      let K := productFrom intRing n c.succ s
      let K' := productFrom intRing n c.succ (fun j => (s j).add (t j))
      let a := listSum m l c
      let b := listSum e l c
      have small := expand_bounds m e c K K' l (minor intRing n c.succ) (minor intRing n c.succ)
        (fun k hm he => ih c.succ k (below_trans m k hm hs) (below_trans e k he ht))
      have rest := ih c.succ l hs ht
      have hK := bound_nonneg rest.left
      have gap := bound_nonneg rest.right
      let env := values (.cons a (.cons b (.cons (s c) (.cons (t c) (.cons K (.cons K' .nil))))))
      let dK := (v 5).sub (v 4)
      have first : (a.mul K).le ((s c).mul K) := NonnegativityCertificate.nonneg env
        (((v 2).mul (v 4)).sub ((v 0).mul (v 4))) (.close 0 0 (.cons 1 .nil))
        (.cons (((v 2).sub (v 0)).mul (v 4)) .nil) rfl ⟨Int.nonneg_mul (hs c) hK, True.intro⟩
      have second : (((a.add b).mul K').sub (a.mul K)).le
          ((((s c).add (t c)).mul K').sub ((s c).mul K)) := NonnegativityCertificate.nonneg env
        (((((v 2).add (v 3)).mul (v 5)).sub ((v 2).mul (v 4))).sub
          ((((v 0).add (v 1)).mul (v 5)).sub ((v 0).mul (v 4))))
        (.close 0 0 (.cons 1 (.cons 1 (.cons 1 .nil))))
        (.cons (((v 2).sub (v 0)).mul dK) (.cons (((v 3).sub (v 1)).mul dK)
          (.cons (((v 3).sub (v 1)).mul (v 4)) .nil))) rfl
        ⟨Int.nonneg_mul (hs c) gap, Int.nonneg_mul (ht c) gap, Int.nonneg_mul (ht c) hK,
          True.intro⟩
      ⟨⟨Int.le_trans small.left.left first, Int.le_trans small.left.right first⟩,
        ⟨Int.le_trans small.right.left second, Int.le_trans small.right.right second⟩⟩)
    n c l hs ht

/-- The sum of the absolute values of the first `n` entries in column `j`. -/
def columnSum (n : Nat) (m : Nat → Nat → Int) (j : Nat) : Int :=
  sumFrom intRing n 0 (fun i => .ofNat (m i j).natAbs)

private theorem listSum_indices (m : Nat → Nat → Int) (n a j : Nat) :
    Eq (listSum m (rowsFrom n a (fun i => i)) j)
      (sumFrom intRing n a (fun i => .ofNat (m i j).natAbs)) :=
  Nat.rec (motive := fun n => ∀ a, Eq (listSum m (rowsFrom n a (fun i => i)) j)
      (sumFrom intRing n a (fun i => .ofNat (m i j).natAbs))) (fun _ => rfl)
    (fun _ ih a => congrArg (Int.ofNat (m a j).natAbs).add (ih a.succ)) n a

/-- Let `s j` and `t j` be upper bounds for the column sums of the absolute values of `m` and `e`.
Then the determinant of `m` is at most the product of all `s j` in absolute value, and adding `e` to
`m` changes it by at most the product of all `s j + t j` minus the product of all `s j`. -/
theorem det_perturbation_of_le (n : Nat) (m e : Nat → Nat → Int) (s t : Nat → Int)
    (hs : ∀ j, (columnSum n m j).le (s j)) (ht : ∀ j, (columnSum n e j).le (t j)) :
    let P := productFrom intRing n 0 s
    let P' := productFrom intRing n 0 (fun j => (s j).add (t j))
    And (Bounded (det intRing n m) P) (Bounded ((det intRing n (fun i j => (m i j).add (e i j))).sub
      (det intRing n m)) (P'.sub P)) :=
  let l := rowsFrom n 0 (fun i => i)
  let new := fun i j => (m i j).add (e i j)
  have main := minor_bounds m e s t n 0 l
    (fun j => Int.le_trans (Int.le_of_eq (listSum_indices m n 0 j)) (hs j))
    (fun j => Int.le_trans (Int.le_of_eq (listSum_indices e n 0 j)) (ht j))
  let goal := fun (k k' : List (Nat → Int)) =>
    And (Bounded (minor intRing n 0 k) (productFrom intRing n 0 s))
      (Bounded ((minor intRing n 0 k').sub (minor intRing n 0 k))
        ((productFrom intRing n 0 (fun j => (s j).add (t j))).sub (productFrom intRing n 0 s)))
  Eq.subst (motive := fun k => goal k (rowsFrom n 0 new)) (each_rowsFrom m n 0 (fun i => i))
    (Eq.subst (motive := goal (each m l)) (each_rowsFrom new n 0 (fun i => i)) main)

/-- If the determinant of `m` exceeds the bound for its change in absolute value, then the
determinant of `m+e` is not zero. -/
theorem det_ne_zero_of_perturbation (n : Nat) (m e : Nat → Nat → Int) (s t : Nat → Int)
    (hs : ∀ j, (columnSum n m j).le (s j)) (ht : ∀ j, (columnSum n e j).le (t j))
    (large : Not (Bounded (det intRing n m)
      ((productFrom intRing n 0 (fun j => (s j).add (t j))).sub (productFrom intRing n 0 s)))) :
    Not (Eq (det intRing n (fun i j => (m i j).add (e i j))) Int.zero) := fun zero =>
  let d := det intRing n m
  large (bounded_eq (bounded_neg (det_perturbation_of_le n m e s t hs ht).right)
    ((congrArg (fun a : Int => (a.sub d).neg) zero).trans
      (Expr.certify (values (.cons d .nil)) ((Expr.const Int.zero).sub (v 0)).neg (v 0) rfl)) rfl)

/-- The absolute value of an integer determinant is at most the product of its column sums of
absolute values. -/
theorem det_le_columnSums (n : Nat) (m : Nat → Nat → Int) :
    Bounded (det intRing n m) (productFrom intRing n 0 (columnSum n m)) :=
  (det_perturbation_of_le n m (fun _ _ => Int.zero) (columnSum n m) (columnSum n
    (fun _ _ => Int.zero))
    (fun _ => Int.le_refl _) (fun _ => Int.le_refl _)).left

/-- If `s j` and `t j` are the column sums of the absolute values of `m` and `e`, then adding `e` to
`m` changes the determinant by at most the product of all `s j + t j` minus the product of all
`s j`. -/
theorem det_perturbation (n : Nat) (m e : Nat → Nat → Int) :
    Bounded ((det intRing n (fun i j => (m i j).add (e i j))).sub (det intRing n m))
      ((productFrom intRing n 0 (fun j => (columnSum n m j).add (columnSum n e j))).sub
        (productFrom intRing n 0 (columnSum n m))) :=
  (det_perturbation_of_le n m e (columnSum n m) (columnSum n e) (fun _ => Int.le_refl _)
    (fun _ => Int.le_refl _)).right

end Omega.Determinant
