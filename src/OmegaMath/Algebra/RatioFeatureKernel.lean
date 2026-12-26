/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

A rational kernel given by finitely many features with nonnegative weights has nonnegative
quadratic forms in every commutative ring that receives the ratios and has a compatible notion of
nonnegative element, in particular in every ordered field.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- A commutative ring with a set of nonnegative elements, closed under sums and products and
containing all squares, and a map from the ratios that respects sums, products and
nonnegativity. Every ordered field with its embedding of the rationals is an example. -/
structure RatioCone {R : Type} {rel : R → R → Prop} (s : CommRingOps R rel) (nonneg : R → Prop)
    (cast : FiniteRatio → R) : Prop where
  laws : s.Laws
  nonneg_congr : ∀ {a b}, s.eqv a b → nonneg a → nonneg b
  nonneg_add : ∀ {a b}, nonneg a → nonneg b → nonneg (s.add a b)
  nonneg_mul : ∀ {a b}, nonneg a → nonneg b → nonneg (s.mul a b)
  nonneg_square : ∀ a, nonneg (s.mul a a)
  cast_congr : ∀ {x y : FiniteRatio}, x.Equivalent y → s.eqv (cast x) (cast y)
  cast_add : ∀ x y : FiniteRatio, s.eqv (cast (x.add y)) (s.add (cast x) (cast y))
  cast_mul : ∀ x y : FiniteRatio, s.eqv (cast (x.mul y)) (s.mul (cast x) (cast y))
  cast_nonneg : ∀ {x : FiniteRatio}, FiniteRatio.Le FiniteRatio.zero x → nonneg (cast x)

/-- The quadratic form `∑ i < n, ∑ j < n, w i * M i j * w j`. -/
def quadraticForm {R : Type} {rel : R → R → Prop} (s : CommRingOps R rel)
    (M : Nat → Nat → R) (w : Nat → R) (n : Nat) : R :=
  sumRange s.zero s.add (fun i =>
    sumRange s.zero s.add (fun j => s.mul (s.mul (w i) (M i j)) (w j)) n) n

/-- A rational kernel is positive semidefinite when its quadratic forms at any finite list of
points and with any coefficients from any ring as in `RatioCone` are nonnegative; the rings are
those whose elements form a type in the lowest universe `Type`. -/
def PositiveSemidefinite {X : Type} (K : X → X → FiniteRatio) : Prop :=
  ∀ {R : Type} {rel : R → R → Prop} (s : CommRingOps R rel) (nonneg : R → Prop)
    (cast : FiniteRatio → R), RatioCone s nonneg cast →
    ∀ (n : Nat) (x : Nat → X) (w : Nat → R),
      nonneg (quadraticForm s (fun i j => cast (K (x i) (x j))) w n)

namespace FiniteRatio

/-- The square of a ratio is nonnegative. -/
theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (le_total zero x).elim (fun h => mul_nonneg h h) (fun h =>
    le_congr (equivalent_refl zero)
      (equivalent_trans (neg_mul x x.neg)
        (equivalent_trans (neg_congr (mul_neg x x)) (neg_neg (x.mul x))))
      (mul_nonneg (neg_nonneg h) (neg_nonneg h)))

/-- The ratios themselves, with their order and the identity map, are an example. -/
theorem ratioCone : RatioCone rationalRing (Le zero) (fun x => x) where
  laws := rationalRingLaws
  nonneg_congr := fun h => le_congr (equivalent_refl zero) h
  nonneg_add := fun h g => le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
    (add_le_add h g)
  nonneg_mul := mul_nonneg
  nonneg_square := square_nonneg
  cast_congr := fun h => h
  cast_add := fun _ _ => equivalent_refl _
  cast_mul := fun _ _ => equivalent_refl _
  cast_nonneg := fun h => h

end FiniteRatio

section Forms

variable {R : Type} {rel : R → R → Prop} {s : CommRingOps R rel} (law : s.Laws)
include law

private theorem form_congr {M N : Nat → Nat → R} (h : ∀ i j, s.eqv (M i j) (N i j))
    (w : Nat → R) (n : Nat) : s.eqv (quadraticForm s M w n) (quadraticForm s N w n) :=
  RangeRing.sum_congr s law _ _ (fun i => RangeRing.sum_congr s law _ _ (fun j =>
    law.mul_congr (law.mul_congr (law.refl (w i)) (h i j)) (law.refl (w j))) n) n

private theorem form_add (M N : Nat → Nat → R) (w : Nat → R) (n : Nat) :
    s.eqv (quadraticForm s (fun i j => s.add (M i j) (N i j)) w n)
      (s.add (quadraticForm s M w n) (quadraticForm s N w n)) :=
  law.trans (RangeRing.sum_congr s law _ _ (fun i => law.trans
      (RangeRing.sum_congr s law _ _ (fun j =>
        law.trans (law.mul_congr (law.mul_add (w i) (M i j) (N i j)) (law.refl (w j)))
          (law.add_mul (s.mul (w i) (M i j)) (s.mul (w i) (N i j)) (w j))) n)
      (RangeRing.sum_add s law _ _ n)) n)
    (RangeRing.sum_add s law _ _ n)

private theorem rank_one (c : R) (u w : Nat → R) (i j : Nat) :
    s.eqv (s.mul (s.mul (w i) (s.mul c (s.mul (u i) (u j)))) (w j))
      (s.mul c (s.mul (s.mul (w i) (u i)) (s.mul (w j) (u j)))) :=
  Polynomial.prove s law
    (.cons c (.cons (w i) (.cons (w j) (.cons (u i) (.cons (u j) (.nil s))))))
    (.mul (.mul Polynomial.e1 (.mul Polynomial.e0 (.mul Polynomial.e3 Polynomial.e4)))
      Polynomial.e2)
    (.mul Polynomial.e0 (.mul (.mul Polynomial.e1 Polynomial.e3)
      (.mul Polynomial.e2 Polynomial.e4))) rfl

private theorem form_rank_one (c : R) (u w : Nat → R) (n : Nat) :
    let total := sumRange s.zero s.add (fun i => s.mul (w i) (u i)) n
    s.eqv (quadraticForm s (fun i j => s.mul c (s.mul (u i) (u j))) w n)
      (s.mul c (s.mul total total)) :=
  law.trans (RangeRing.sum_congr s law _ _ (fun i => law.trans
      (RangeRing.sum_congr s law _ _ (fun j => rank_one law c u w i j) n)
      (RangeBilinear.sum_mul_left s law c _ n)) n)
    (law.trans (RangeBilinear.sum_mul_left s law c _ n)
      (law.mul_congr (law.refl c) (RangeBilinear.sum_mul_sum s law _ _ n n)))

private theorem form_zero (w : Nat → R) (n : Nat) :
    s.eqv (quadraticForm s (fun _ _ => s.zero) w n) s.zero :=
  law.trans (RangeRing.sum_congr s law _ _ (fun i => law.trans
      (RangeRing.sum_congr s law _ _ (fun j => law.trans
        (law.mul_congr (law.mul_zero (w i)) (law.refl (w j))) (law.zero_mul (w j))) n)
      (RangeBilinear.sum_zero s law n)) n)
    (RangeBilinear.sum_zero s law n)

end Forms

/-- A kernel of the form `K x y = ∑ k < m, c k * (φ k x * φ k y)` with nonnegative weights `c` is
positive semidefinite. -/
theorem positiveSemidefinite_of_features {X : Type} {K : X → X → FiniteRatio} (m : Nat)
    (c : Nat → FiniteRatio) (φ : Nat → X → FiniteRatio)
    (hc : ∀ k, FiniteRatio.Le FiniteRatio.zero (c k))
    (features : ∀ x y, (K x y).Equivalent (sumRange FiniteRatio.zero FiniteRatio.add
      (fun k => (c k).mul ((φ k x).mul (φ k y))) m)) : PositiveSemidefinite K :=
  fun {R _} s nonneg cast cone n x w =>
    let law := cone.laws
    have cast_zero : s.eqv (cast FiniteRatio.zero) s.zero :=
      law.add_left_cancel (law.trans (law.symm (cone.cast_add FiniteRatio.zero FiniteRatio.zero))
        (law.trans (cone.cast_congr (rationalRingLaws.add_zero FiniteRatio.zero))
          (law.symm (law.add_zero (cast FiniteRatio.zero)))))
    have nonneg_zero : nonneg s.zero :=
      cone.nonneg_congr (law.mul_zero s.zero) (cone.nonneg_square s.zero)
    let partialKernel (m : Nat) (i j : Nat) : R := cast (sumRange FiniteRatio.zero FiniteRatio.add
      (fun k => (c k).mul ((φ k (x i)).mul (φ k (x j)))) m)
    have grow : ∀ m, nonneg (quadraticForm s (partialKernel m) w n) :=
      Nat.rec (motive := fun m => nonneg (quadraticForm s (partialKernel m) w n))
        (cone.nonneg_congr (law.symm (law.trans
          (form_congr law (fun _ _ => cast_zero) w n) (form_zero law w n))) nonneg_zero)
        (fun m ih =>
          let u (i : Nat) : R := cast (φ m (x i))
          cone.nonneg_congr (law.symm (law.trans
            (form_congr law (fun i j => law.trans (cone.cast_add _ _)
              (law.add_congr (law.refl (partialKernel m i j))
                (law.trans (cone.cast_mul (c m) _) (law.mul_congr (law.refl (cast (c m)))
                  (cone.cast_mul (φ m (x i)) (φ m (x j))))))) w n)
            (form_add law (partialKernel m) (fun i j => s.mul (cast (c m)) (s.mul (u i) (u j)))
              w n)))
            (cone.nonneg_add ih (cone.nonneg_congr
              (law.symm (form_rank_one law (cast (c m)) u w n))
              (cone.nonneg_mul (cone.cast_nonneg (hc m)) (cone.nonneg_square _)))))
    cone.nonneg_congr (form_congr law (fun i j =>
      cone.cast_congr (FiniteRatio.equivalent_symm (features (x i) (x j)))) w n) (grow m)

end Omega
