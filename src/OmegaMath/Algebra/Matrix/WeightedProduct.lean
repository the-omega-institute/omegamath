/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Eigenvector
public import OmegaMath.Algebra.Matrix.Symmetric
import OmegaMath.Matrix.CubicTrace

/-!
Omega original.

The inner product `w 0 u 0 v 0 + ... + w (n-1) u (n-1) v (n-1)` of two vectors for given weights
over a commutative ring. A matrix that is symmetric for the weights can be moved from one argument
to the other. Hence two vectors that it multiplies by `x` and by `y` are orthogonal if `x - y` is
invertible.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open Polynomial (Variables prove e0 e1 e2 e3)
open Determinant (ScalesBy)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The inner product of the first `n` entries of two vectors for the weights `w`. -/
def weightedDot (n : Nat) (w u v : Nat → A) : A :=
  r.toCommSemiringOps.sum (fun i => r.mul (w i) (r.mul (u i) (v i))) n

/-- The product of a matrix of size `n` and a vector. -/
def apply (n : Nat) (m : Nat → Nat → A) (v : Nat → A) (i : Nat) : A := dot r n (m i) v

variable {r} (law : r.Laws)
include law

/-- For the weights one the inner product is the usual one. -/
theorem weightedDot_one (n : Nat) (u v : Nat → A) :
    r.eqv (weightedDot r n (fun _ => r.one) u v) (dot r n u v) :=
  RangeRing.sum_congr r law _ _ (fun _ => law.one_mul _) n

/-- The inner product is symmetric. -/
theorem weightedDot_comm (n : Nat) (w u v : Nat → A) :
    r.eqv (weightedDot r n w u v) (weightedDot r n w v u) :=
  RangeRing.sum_congr r law _ _ (fun i => law.mul_congr (law.refl (w i))
    (law.mul_comm (u i) (v i))) n

/-- The inner product depends only on the first `n` entries. -/
theorem weightedDot_congr {n : Nat} {w u u' v v' : Nat → A}
    (hu : ∀ i, Nat.lt i n → r.eqv (u i) (u' i)) (hv : ∀ i, Nat.lt i n → r.eqv (v i) (v' i)) :
    r.eqv (weightedDot r n w u v) (weightedDot r n w u' v') :=
  law.toCommSemiringLaws.sum_congr n (fun i hi => law.mul_congr (law.refl (w i))
    (law.mul_congr (hu i hi) (hv i hi)))

/-- A scalar factor of the second vector can be moved out of the inner product. -/
theorem weightedDot_smul (n : Nat) (w u : Nat → A) (c : A) (v : Nat → A) :
    r.eqv (weightedDot r n w u (fun i => r.mul c (v i))) (r.mul c (weightedDot r n w u v)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun i => prove r law
      (.cons (w i) (.cons (u i) (.cons c (.cons (v i) (.nil r)))))
      (e0.mul (e1.mul (e2.mul e3))) (e2.mul (e0.mul (e1.mul e3))) rfl) n)
    (RangeBilinear.sum_mul_left r law c (fun i => r.mul (w i) (r.mul (u i) (v i))) n)

/-- A vector that vanishes at the first `n` places is orthogonal to every vector. -/
theorem weightedDot_eq_zero {n : Nat} {w u v : Nat → A}
    (h : ∀ i, Nat.lt i n → r.eqv (v i) r.zero) : r.eqv (weightedDot r n w u v) r.zero :=
  let l := law.toCommSemiringLaws
  l.sum_eq_zero n (fun i hi => l.mul_of_right_zero _ (l.mul_of_right_zero _ (h i hi)))

omit law in
/-- A homomorphism maps the inner product to the inner product of the images. -/
theorem map_weightedDot {B : Type} {relation' : B → B → Prop} {s : CommRingOps B relation'}
    (lawS : s.Laws) {f : A → B} (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) {n : Nat}
    {w : Nat → A} {w' : Nat → B} (hw : ∀ i, Nat.lt i n → s.eqv (f (w i)) (w' i))
    (u v : Nat → A) : s.eqv (f (weightedDot r n w u v))
      (weightedDot s n w' (fun i => f (u i)) (fun i => f (v i))) :=
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → s.eqv (f (w i)) (w' i)) →
      s.eqv (f (weightedDot r n w u v)) (weightedDot s n w' (fun i => f (u i)) (fun i => f (v i))))
    (fun _ => hf.map_zero)
    (fun n ih hw => lawS.trans (hf.map_add _ _) (lawS.add_congr
      (ih (fun i hi => hw i (Nat.le.step hi))) (lawS.trans (hf.map_mul _ _)
        (lawS.mul_congr (hw n (Nat.lt_succ_self n)) (hf.map_mul _ _))))) n hw

/-- **Symmetric matrices and the inner product.** A matrix that is symmetric for the weights can be
moved from the second vector to the first one. -/
theorem SymmetricFor.weightedDot_apply {n : Nat} {w : Nat → A} {m : Nat → Nat → A}
    (h : SymmetricFor r n w m) (u v : Nat → A) :
    r.eqv (weightedDot r n w u (apply r n m v)) (weightedDot r n w (apply r n m u) v) :=
  let S := r.toCommSemiringOps.sum
  let l := law.toCommSemiringLaws
  have left : r.eqv (weightedDot r n w u (apply r n m v))
      (S (fun i => S (fun j => r.mul (r.mul (r.mul (w i) (m i j)) (u i)) (v j)) n) n) :=
    RangeRing.sum_congr r law _ _ (fun i => law.trans
      (law.trans (law.symm (law.mul_assoc (w i) (u i) _))
        (law.symm (RangeBilinear.sum_mul_left r law (r.mul (w i) (u i))
          (fun j => r.mul (m i j) (v j)) n)))
      (RangeRing.sum_congr r law _ _ (fun j => prove r law
        (.cons (w i) (.cons (u i) (.cons (m i j) (.cons (v j) (.nil r)))))
        ((e0.mul e1).mul (e2.mul e3)) (((e0.mul e2).mul e1).mul e3) rfl) n)) n
  have right : r.eqv (weightedDot r n w (apply r n m u) v)
      (S (fun j => S (fun i => r.mul (r.mul (r.mul (w j) (m j i)) (u i)) (v j)) n) n) :=
    RangeRing.sum_congr r law _ _ (fun j => law.trans
      (law.trans (prove r law (.cons (w j) (.cons (apply r n m u j) (.cons (v j) (.nil r))))
          (e0.mul (e1.mul e2)) ((e0.mul e2).mul e1) rfl)
        (law.symm (RangeBilinear.sum_mul_left r law (r.mul (w j) (v j))
          (fun i => r.mul (m j i) (u i)) n)))
      (RangeRing.sum_congr r law _ _ (fun i => prove r law
        (.cons (w j) (.cons (u i) (.cons (m j i) (.cons (v j) (.nil r)))))
        ((e0.mul e3).mul (e2.mul e1)) (((e0.mul e2).mul e1).mul e3) rfl) n)) n
  law.trans left (law.trans (Matrix.CubicTrace.sum_swap r law
      (fun i j => r.mul (r.mul (r.mul (w i) (m i j)) (u i)) (v j)) n n)
    (law.trans (l.sum_congr n (fun j hj => l.sum_congr n (fun i hi =>
        law.mul_congr (law.mul_congr (h i j hi hj) (law.refl (u i))) (law.refl (v j)))))
      (law.symm right)))

/-- If a matrix multiplies `v` by `y`, then the inner product of `u` with the product of the matrix
and `v` is `y` times the inner product of `u` and `v`. -/
theorem weightedDot_apply_of_scales {n : Nat} {m : Nat → Nat → A} {y : A} {v : Nat → A}
    (h : ScalesBy r n m y v) (w u : Nat → A) :
    r.eqv (weightedDot r n w u (apply r n m v)) (r.mul y (weightedDot r n w u v)) :=
  law.trans (weightedDot_congr law (fun _ _ => law.refl _) (fun i hi => h i hi))
    (weightedDot_smul law n w u y v)

/-- **Orthogonal eigenvectors.** If a matrix that is symmetric for the weights multiplies `u` by `x`
and `v` by `y`, and `x - y` is invertible, then `u` and `v` are orthogonal. -/
theorem SymmetricFor.weightedDot_eq_zero {n : Nat} {w : Nat → A} {m : Nat → Nat → A}
    (h : SymmetricFor r n w m) {x y : A} (unit : r.Divides (r.sub x y) r.one) {u v : Nat → A}
    (hu : ScalesBy r n m x u) (hv : ScalesBy r n m y v) :
    r.eqv (weightedDot r n w u v) r.zero :=
  let d := weightedDot r n w u v
  have first : r.eqv (weightedDot r n w (apply r n m u) v) (r.mul x d) :=
    law.trans (weightedDot_comm law n w (apply r n m u) v)
      (law.trans (weightedDot_apply_of_scales law hu w v)
        (law.mul_congr (law.refl x) (weightedDot_comm law n w v u)))
  have same : r.eqv (r.mul x d) (r.mul y d) :=
    law.trans (law.symm first) (law.trans (law.symm (SymmetricFor.weightedDot_apply law h u v))
      (weightedDot_apply_of_scales law hv w u))
  unit.elim (fun c hc => law.trans (law.symm (law.one_mul d))
    (law.trans (law.mul_congr hc (law.refl d))
      (law.trans (prove r law (.cons x (.cons y (.cons c (.cons d (.nil r)))))
          (((e0.sub e1).mul e2).mul e3) (e2.mul ((e0.mul e3).sub (e1.mul e3))) rfl)
        (law.trans (law.mul_congr (law.refl c) (law.sub_eq_zero_iff.mpr same))
          (law.mul_zero c)))))

end Omega.RangeMatrix
