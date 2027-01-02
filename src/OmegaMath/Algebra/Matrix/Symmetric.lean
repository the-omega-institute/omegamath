/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaMath.Matrix.CubicTrace
public import OmegaMath.Algebra.Matrix.Polynomial

/-!
Omega original.

Symmetric matrices over a commutative ring, and matrices that become symmetric when their rows are
multiplied by given weights. Every value of a polynomial at such a matrix has the same symmetry. The
trace of the square of a symmetric matrix is the sum of the squares of its entries.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The matrix `m` of size `n` agrees with its transpose. -/
def IsSymmetric (n : Nat) (m : Nat → Nat → A) : Prop :=
  ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (m i j) (m j i)

/-- The matrix `m` of size `n` becomes symmetric when row `i` is multiplied by `w i`. -/
def SymmetricFor (n : Nat) (w : Nat → A) (m : Nat → Nat → A) : Prop :=
  IsSymmetric r n (fun i j => r.mul (w i) (m i j))

variable {r} (law : r.Laws)
include law

/-- A matrix is symmetric exactly when it is symmetric for the weights one. -/
theorem isSymmetric_iff_symmetricFor_one (n : Nat) (m : Nat → Nat → A) :
    Iff (IsSymmetric r n m) (SymmetricFor r n (fun _ => r.one) m) :=
  ⟨fun h i j hi hj => law.mul_congr (law.refl _) (h i j hi hj), fun h i j hi hj =>
    law.trans (law.symm (law.one_mul _)) (law.trans (h i j hi hj) (law.one_mul _))⟩

/-- If two matrices are symmetric for the same weights, then the product of the first and the second
becomes, after multiplication of the rows by the weights, the transpose of the product of the second
and the first. -/
theorem SymmetricFor.product {n : Nat} {w : Nat → A} {L M : Nat → Nat → A}
    (hL : SymmetricFor r n w L) (hM : SymmetricFor r n w M) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) : r.eqv (r.mul (w i) (RangeMatrix.product r n L M i j))
      (r.mul (w j) (RangeMatrix.product r n M L j i)) :=
  law.trans (law.symm (RangeBilinear.sum_mul_left r law (w i) (fun k => r.mul (L i k) (M k j)) n))
    (law.trans (law.toCommSemiringLaws.sum_congr n (fun k hk =>
        law.trans (law.symm (law.mul_assoc (w i) (L i k) (M k j)))
          (law.trans (law.mul_congr (hL i k hi hk) (law.refl _))
            (law.trans (prove r law (.cons (w k) (.cons (L k i) (.cons (M k j) (.nil r))))
                ((e0.mul e1).mul e2) ((e0.mul e2).mul e1) rfl)
              (law.trans (law.mul_congr (hM k j hk hj) (law.refl _))
                (law.mul_assoc (w j) (M j k) (L k i)))))))
      (RangeBilinear.sum_mul_left r law (w j) (fun k => r.mul (M j k) (L k i)) n))

/-- Every value of a polynomial at a matrix that is symmetric for some weights is symmetric for the
same weights. -/
theorem SymmetricFor.matrixValue {n : Nat} {w : Nat → A} {m : Nat → Nat → A}
    (h : SymmetricFor r n w m) (p : List A) :
    SymmetricFor r n w (RangeMatrix.matrixValue r n m p) :=
  List.rec (motive := fun p => SymmetricFor r n w (RangeMatrix.matrixValue r n m p))
    (fun _ _ _ _ => law.trans (law.mul_zero _) (law.symm (law.mul_zero _)))
    (fun a p ih i j hi hj =>
      let V := RangeMatrix.matrixValue r n m p
      have off : Not (Eq i j) →
          r.eqv (r.mul (w i) (identity r i j)) (r.mul (w j) (identity r j i)) := fun ne =>
        law.trans (law.trans (law.mul_congr (law.refl _) (Determinant.identity_ne law ne))
            (law.mul_zero _))
          (law.symm (law.trans (law.mul_congr (law.refl _)
            (Determinant.identity_ne law (fun e => ne e.symm))) (law.mul_zero _)))
      have one : r.eqv (r.mul (w i) (identity r i j)) (r.mul (w j) (identity r j i)) :=
        (Nat.lt_trichotomy i j).elim
          (fun l => off (fun e => Nat.lt_irrefl j (Eq.subst (motive := fun t => Nat.lt t j) e l)))
          (fun g => g.elim (fun e => Eq.subst (motive := fun j =>
              r.eqv (r.mul (w i) (identity r i j)) (r.mul (w j) (identity r j i))) e (law.refl _))
            (fun l => off (fun e => Nat.lt_irrefl j (Eq.subst (motive := Nat.lt j) e l))))
      have rest : r.eqv (r.mul (w i) (RangeMatrix.product r n m V i j))
          (r.mul (w j) (RangeMatrix.product r n m V j i)) :=
        law.trans (SymmetricFor.product law h ih hi hj)
          (law.mul_congr (law.refl _) (law.symm (product_matrixValue_comm law n m p hj hi)))
      have split : ∀ i j, r.eqv (r.mul (w i)
          (r.add (r.mul a (identity r i j)) (RangeMatrix.product r n m V i j)))
          (r.add (r.mul a (r.mul (w i) (identity r i j)))
            (r.mul (w i) (RangeMatrix.product r n m V i j))) := fun i j =>
        prove r law (.cons (w i) (.cons a (.cons (identity r i j)
            (.cons (RangeMatrix.product r n m V i j) (.nil r)))))
          (e0.mul ((e1.mul e2).add e3)) ((e1.mul (e0.mul e2)).add (e0.mul e3)) rfl
      law.trans (split i j) (law.trans
        (law.add_congr (law.mul_congr (law.refl a) one) rest) (law.symm (split j i)))) p

/-- Every value of a polynomial at a symmetric matrix is symmetric. -/
theorem IsSymmetric.matrixValue {n : Nat} {m : Nat → Nat → A} (h : IsSymmetric r n m)
    (p : List A) : IsSymmetric r n (RangeMatrix.matrixValue r n m p) :=
  (isSymmetric_iff_symmetricFor_one law n _).mpr (SymmetricFor.matrixValue law
    ((isSymmetric_iff_symmetricFor_one law n m).mp h) p)

/-- The trace of the square of a symmetric matrix is the sum of the squares of its entries. -/
theorem IsSymmetric.trace_product_self {n : Nat} {m : Nat → Nat → A} (h : IsSymmetric r n m) :
    r.eqv (trace r n (RangeMatrix.product r n m m))
      (r.toCommSemiringOps.sum
        (fun i => r.toCommSemiringOps.sum (fun j => r.square (m i j)) n) n) :=
  law.toCommSemiringLaws.sum_congr n (fun i hi => law.toCommSemiringLaws.sum_congr n
    (fun j hj => law.mul_congr (law.refl _) (law.symm (h i j hi hj))))

/-- The trace of a product does not depend on the order of the factors. -/
theorem trace_product_comm (n : Nat) (L M : Nat → Nat → A) :
    r.eqv (trace r n (RangeMatrix.product r n L M)) (trace r n (RangeMatrix.product r n M L)) :=
  law.trans (Matrix.CubicTrace.sum_swap r law (fun i k => r.mul (L i k) (M k i)) n n)
    (RangeRing.sum_congr r law _ _ (fun i => RangeRing.sum_congr r law _ _
      (fun k => law.mul_comm (L k i) (M i k)) n) n)

end Omega.RangeMatrix
