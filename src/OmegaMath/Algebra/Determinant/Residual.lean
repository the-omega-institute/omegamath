/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Eigenvector

/-!
Omega original.

The error `m v - y v` of an approximate eigenvector over a commutative ring. For every element `y`,
a column of the adjugate of `y 1 - m` satisfies all eigenvector equations except one, and the error
in the remaining equation is minus the value of the characteristic polynomial at `y`. Conversely,
the errors of any vector determine the product of this value with each entry of the vector.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open CoeffList (eval)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The entry `i` of `m v - y v`. -/
def residual (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) (i : Nat) : A :=
  r.sub (RangeMatrix.dot r n (m i) v) (r.mul y (v i))

/-- The column `k` of the adjugate of `y 1 - m`. -/
def adjugateColumn (n : Nat) (m : Nat → Nat → A) (y : A) (k j : Nat) : A :=
  adjugate r n (shifted r y m) j k

variable {r} (law : r.Laws)
include law

/-- The matrix multiplies a vector by `y` exactly when all errors are zero. -/
theorem scalesBy_iff_residual (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) :
    Iff (ScalesBy r n m y v) (∀ i, Nat.lt i n → r.eqv (residual r n m y v i) r.zero) :=
  Iff.intro (fun h i hi => law.sub_eq_zero_iff.mpr (h i hi))
    (fun h i hi => law.sub_eq_zero_iff.mp (h i hi))

/-- A factor of the vector is a factor of the error. -/
theorem residual_smul (n : Nat) (m : Nat → Nat → A) (y s : A) (v : Nat → A) (i : Nat) :
    r.eqv (residual r n m y (fun j => r.mul s (v j)) i) (r.mul s (residual r n m y v i)) :=
  let D := RangeMatrix.dot r n (m i) v
  have pull : r.eqv (RangeMatrix.dot r n (m i) (fun j => r.mul s (v j))) (r.mul s D) :=
    law.trans (RangeRing.sum_congr r law _ _ (fun j => Polynomial.prove r law
        (.cons (m i j) (.cons s (.cons (v j) (.nil r))))
        ((Polynomial.Expr.var 0).mul ((Polynomial.Expr.var 1).mul (.var 2)))
        ((Polynomial.Expr.var 1).mul ((Polynomial.Expr.var 0).mul (.var 2))) rfl) n)
      (RangeBilinear.sum_mul_left r law s (fun j => r.mul (m i j) (v j)) n)
  law.trans (law.sub_congr pull (law.refl _)) (Polynomial.prove r law
    (.cons s (.cons D (.cons y (.cons (v i) (.nil r)))))
    (((Polynomial.Expr.var 0).mul (.var 1)).sub
      ((Polynomial.Expr.var 2).mul ((Polynomial.Expr.var 0).mul (.var 3))))
    ((Polynomial.Expr.var 0).mul ((Polynomial.Expr.var 1).sub
      ((Polynomial.Expr.var 2).mul (.var 3)))) rfl)

/-- The error is minus the image under `y 1 - m`. -/
theorem residual_eq_neg (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) {i : Nat}
    (hi : Nat.lt i n) :
    r.eqv (residual r n m y v i) (r.neg (RangeMatrix.dot r n (shifted r y m i) v)) :=
  law.trans (Polynomial.prove r law
      (.cons (RangeMatrix.dot r n (m i) v) (.cons (r.mul y (v i)) (.nil r)))
      ((Polynomial.Expr.var 0).sub (.var 1)) ((Polynomial.Expr.var 1).sub (.var 0)).neg rfl)
    (law.neg_congr (law.symm (shifted_product law n y m (fun k _ => v k) hi Nat.zero)))

/-- For every `y`, the column `k` of the adjugate of `y 1 - m` satisfies the eigenvector equations
except the equation `k`, where the error is minus the value of the characteristic polynomial. -/
theorem residual_adjugateColumn (n : Nat) (m : Nat → Nat → A) (y : A) {i k : Nat}
    (hi : Nat.lt i n) (hk : Nat.lt k n) :
    r.eqv (residual r n m y (adjugateColumn r n m y k) i)
      (r.neg (r.mul (eval r.toCommSemiringOps (charpoly r n m) y) (RangeMatrix.identity r i k))) :=
  law.trans (residual_eq_neg law n m y _ hi) (law.neg_congr
    (law.trans (product_adjugate law n (shifted r y m) hi hk)
      (law.mul_congr (law.symm (eval_charpoly law n m y)) (law.refl _))))

/-- For every vector, the product of the value of the characteristic polynomial at `y` with an entry
of the vector is minus the pairing of a row of the adjugate of `y 1 - m` with the errors. -/
theorem eval_charpoly_mul_eq (n : Nat) (m : Nat → Nat → A) (y : A) (v : Nat → A) {j : Nat}
    (hj : Nat.lt j n) :
    r.eqv (r.mul (eval r.toCommSemiringOps (charpoly r n m) y) (v j))
      (r.neg (RangeMatrix.dot r n (adjugate r n (shifted r y m) j) (residual r n m y v))) :=
  let S := shifted r y m
  let a := adjugate r n S j
  law.trans (law.mul_congr (eval_charpoly law n m y) (law.refl _))
    (law.trans (det_mul_eq_adjugate_dot law n S v hj)
      (law.trans (law.toCommSemiringLaws.sum_congr n
          (g := fun i => r.neg (r.mul (a i) (residual r n m y v i))) (fun i hi =>
            law.trans (Polynomial.prove r law
                (.cons (a i) (.cons (RangeMatrix.dot r n (S i) v) (.nil r)))
                ((Polynomial.Expr.var 0).mul (.var 1))
                ((Polynomial.Expr.var 0).mul (Polynomial.Expr.var 1).neg).neg rfl)
              (law.neg_congr (law.mul_congr (law.refl _)
                (law.symm (residual_eq_neg law n m y v hi))))))
        (RangeRing.sum_neg r law (fun i => r.mul (a i) (residual r n m y v i)) n)))

end Omega.Determinant
