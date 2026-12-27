/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Squared distances to two different anchors determine all squared distances on a line, and the
positions up to a shift and a reflection.
-/

noncomputable section

@[expose] public section

namespace Omega.TwoAnchors

open Geometry.BargmannGram.Polynomial (Expr)

variable {I : Type u}

/-- The squared distance between two positions. -/
def distance (s : I → Int) (i j : I) : Int := ((s i).sub (s j)).mul ((s i).sub (s j))

/-- The combination of the squared distances to the anchors `p` and `q` that is linear in the
position. -/
def coordinate (s : I → Int) (p q i : I) : Int :=
  ((distance s p i).add (distance s p q)).sub (distance s q i)

/-- The coordinate is twice the product of the anchor difference and the difference to the first
anchor. -/
theorem coordinate_eq (s : I → Int) (p q i : I) : Eq (coordinate s p q i)
    ((Int.ofNat 2).mul (((s q).sub (s p)).mul ((s i).sub (s p)))) :=
  let x := Expr.var
  let d := fun a b : Expr => (a.sub b).mul (a.sub b)
  Expr.certify (NonnegativityCertificate.values (.cons (s p) (.cons (s q) (.cons (s i) .nil))))
    (((d (x 0) (x 2)).add (d (x 0) (x 1))).sub (d (x 1) (x 2)))
    ((Expr.const (.ofNat 2)).mul (((x 1).sub (x 0)).mul ((x 2).sub (x 0)))) rfl

/-- Four times the anchor distance times any squared distance is the squared difference of two
coordinates, so the distances to the anchors give all distances without square roots. -/
theorem distance_eq (s : I → Int) (p q i j : I) :
    Eq ((Int.ofNat 4).mul ((distance s p q).mul (distance s i j)))
      (((coordinate s p q i).sub (coordinate s p q j)).mul
        ((coordinate s p q i).sub (coordinate s p q j))) :=
  let x := Expr.var
  let d := fun a b : Expr => (a.sub b).mul (a.sub b)
  let t := fun a : Expr => ((d (x 0) a).add (d (x 0) (x 1))).sub (d (x 1) a)
  Expr.certify (NonnegativityCertificate.values (.cons (s p) (.cons (s q) (.cons (s i)
      (.cons (s j) .nil)))))
    ((Expr.const (.ofNat 4)).mul ((d (x 0) (x 1)).mul (d (x 2) (x 3))))
    (((t (x 2)).sub (t (x 3))).mul ((t (x 2)).sub (t (x 3)))) rfl

/-- Two families of positions with the same squared distances to two different anchors differ by a
shift, or by a shift and a reflection. -/
theorem shift_or_reflection (s t : I → Int) (p q : I) (anchors : Not (Eq (s p) (s q)))
    (between : Eq (distance s p q) (distance t p q))
    (first : ∀ i, Eq (distance s p i) (distance t p i))
    (second : ∀ i, Eq (distance s q i) (distance t q i)) :
    Exists (fun c : Int => Or (∀ i, Eq (t i) (c.add (s i))) (∀ i, Eq (t i) (c.sub (s i)))) :=
  let x := Expr.var
  let env := NonnegativityCertificate.values (.cons (s p) (.cons (s q) (.cons (t p) (.cons
    (t q) .nil))))
  let values := fun i => NonnegativityCertificate.values
    (.cons (s p) (.cons (s q) (.cons (t p) (.cons (t q) (.cons (s i) (.cons (t i) .nil))))))
  let b := (s q).sub (s p)
  have nonzero : Not (Eq b Int.zero) := fun h => anchors (Int.sub_eq_zero.mp h).symm
  have product : ∀ i, Eq (((t q).sub (t p)).mul ((t i).sub (t p))) (b.mul ((s i).sub (s p))) :=
    fun i => Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero 1)
      ((coordinate_eq t p q i).symm.trans ((Eq.map₂ Int.sub (Eq.map₂ Int.add (first i).symm
        between.symm) (second i).symm).trans (coordinate_eq s p q i)))
  have squares : Eq ((((t q).sub (t p)).sub b).mul (((t q).sub (t p)).add b)) Int.zero :=
    (Expr.certify env ((((x 3).sub (x 2)).sub ((x 1).sub (x 0))).mul
        (((x 3).sub (x 2)).add ((x 1).sub (x 0))))
      ((((x 3).sub (x 2)).mul ((x 3).sub (x 2))).sub (((x 1).sub (x 0)).mul ((x 1).sub (x 0))))
      rfl).trans ((congrArg (fun u : Int => u.sub (b.mul b)) (product q)).trans
        (Int.sub_self (b.mul b)))
  (Int.mul_eq_zero.mp squares).elim
    (fun h => ⟨(t p).sub (s p), Or.inl (fun i =>
      have same : Eq ((t q).sub (t p)) b := Int.sub_eq_zero.mp h
      have e : Eq ((t i).sub (t p)) ((s i).sub (s p)) := Int.eq_of_mul_eq_mul_left nonzero
        ((congrArg (fun u : Int => u.mul ((t i).sub (t p))) same.symm).trans (product i))
      (Expr.certify (values i) (x 5) (((x 5).sub (x 2)).add (x 2)) rfl).trans
        ((congrArg (fun u : Int => u.add (t p)) e).trans (Expr.certify (values i)
          (((x 4).sub (x 0)).add (x 2)) (((x 2).sub (x 0)).add (x 4)) rfl)))⟩)
    (fun h => ⟨(t p).add (s p), Or.inr (fun i =>
      have opposite : Eq ((t q).sub (t p)) b.neg :=
        (Expr.certify env ((x 3).sub (x 2)) ((((x 3).sub (x 2)).add ((x 1).sub (x 0))).add
          ((x 1).sub (x 0)).neg) rfl).trans ((congrArg (fun u : Int => u.add b.neg) h).trans
            (Int.zero_add b.neg))
      have e : Eq ((t i).sub (t p)).neg ((s i).sub (s p)) := Int.eq_of_mul_eq_mul_left nonzero
        ((Expr.certify (values i) (((x 1).sub (x 0)).mul ((x 5).sub (x 2)).neg)
          (((x 1).sub (x 0)).neg.mul ((x 5).sub (x 2))) rfl).trans
          ((congrArg (fun u : Int => u.mul ((t i).sub (t p))) opposite.symm).trans (product i)))
      (Expr.certify (values i) (x 5) ((x 2).sub ((x 5).sub (x 2)).neg) rfl).trans
        ((congrArg (t p).sub e).trans (Expr.certify (values i)
          ((x 2).sub ((x 4).sub (x 0))) (((x 2).add (x 0)).sub (x 4)) rfl)))⟩)

end Omega.TwoAnchors
