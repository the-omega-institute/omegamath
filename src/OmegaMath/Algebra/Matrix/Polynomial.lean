/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.CayleyHamilton
public import OmegaMath.Algebra.Ring.Comaximal

/-!
Omega original.

Values of polynomials at a square matrix over a commutative ring, computed by Horner's rule. The
value of a sum is the sum of the values and the value of a product is the product of the values, so
all values of polynomials at one matrix commute.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The value of the polynomial `p` at the matrix `m` of size `n`, by Horner's rule. -/
def matrixValue (n : Nat) (m : Nat → Nat → A) (p : List A) : Nat → Nat → A :=
  List.rec (motive := fun _ => Nat → Nat → A) (fun _ _ => r.zero)
    (fun a _ value i j => r.add (r.mul a (identity r i j)) (product r n m value i j)) p

/-- The quotient of `p (X) 1 - p (m)` by `X 1 - m`, a matrix of polynomials, by Horner's rule. -/
def quotientMatrix (n : Nat) (m : Nat → Nat → A) (p : List A) : Nat → Nat → List A :=
  List.rec (motive := fun _ => Nat → Nat → List A) (fun _ _ => (polyRing r).zero)
    (fun _ p quotient i j => (polyRing r).add ((polyRing r).mul p (identity (polyRing r) i j))
      (product (polyRing r) n (fun i j => C (m i j)) quotient i j)) p

variable {r} (law : r.Laws)
include law

/-! ### Products of matrices of a given size -/

/-- An entry of a product depends only on the row of the first factor and the column of the second
factor, at the indices below the size. -/
theorem product_congr_of_lt (n : Nat) {M M' N N' : Nat → Nat → A} {i j : Nat}
    (hM : ∀ k, Nat.lt k n → r.eqv (M i k) (M' i k))
    (hN : ∀ k, Nat.lt k n → r.eqv (N k j) (N' k j)) :
    r.eqv (product r n M N i j) (product r n M' N' i j) :=
  law.toCommSemiringLaws.sum_congr n (fun k hk => law.mul_congr (hM k hk) (hN k hk))

/-- The product is additive in the second factor. -/
theorem product_add (n : Nat) (L M N : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n L (fun i j => r.add (M i j) (N i j)) i j)
      (r.add (product r n L M i j) (product r n L N i j)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun k => law.mul_add (L i k) (M k j) (N k j)) n)
    (RangeRing.sum_add r law (fun k => r.mul (L i k) (M k j)) (fun k => r.mul (L i k) (N k j)) n)

/-- The product is additive in the first factor. -/
theorem add_product (n : Nat) (L M N : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n (fun i j => r.add (L i j) (M i j)) N i j)
      (r.add (product r n L N i j) (product r n M N i j)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun k => law.add_mul (L i k) (M i k) (N k j)) n)
    (RangeRing.sum_add r law (fun k => r.mul (L i k) (N k j)) (fun k => r.mul (M i k) (N k j)) n)

/-- The product of differences in the second factor. -/
theorem product_sub (n : Nat) (L M N : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n L (fun i j => r.sub (M i j) (N i j)) i j)
      (r.sub (product r n L M i j) (product r n L N i j)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun k => prove r law
      (.cons (L i k) (.cons (M k j) (.cons (N k j) (.nil r)))) (e0.mul (e1.sub e2))
        ((e0.mul e1).sub (e0.mul e2)) rfl) n)
    (RangeRing.sum_sub r law (fun k => r.mul (L i k) (M k j)) (fun k => r.mul (L i k) (N k j)) n)

/-- A scalar factor of the second matrix can be moved out of a product. -/
theorem product_smul (n : Nat) (c : A) (L M : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n L (fun i j => r.mul c (M i j)) i j) (r.mul c (product r n L M i j)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun k => prove r law
      (.cons (L i k) (.cons c (.cons (M k j) (.nil r)))) (e0.mul (e1.mul e2))
        (e1.mul (e0.mul e2)) rfl) n)
    (RangeBilinear.sum_mul_left r law c (fun k => r.mul (L i k) (M k j)) n)

/-- A scalar factor of the first matrix can be moved out of a product. -/
theorem smul_product (n : Nat) (c : A) (L M : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n (fun i j => r.mul c (L i j)) M i j) (r.mul c (product r n L M i j)) :=
  law.trans (RangeRing.sum_congr r law _ _ (fun k => law.mul_assoc c (L i k) (M k j)) n)
    (RangeBilinear.sum_mul_left r law c (fun k => r.mul (L i k) (M k j)) n)

/-- A product with a zero column vanishes. -/
theorem product_eq_zero (n : Nat) {L M : Nat → Nat → A} {i j : Nat}
    (h : ∀ k, Nat.lt k n → r.eqv (M k j) r.zero) : r.eqv (product r n L M i j) r.zero :=
  law.toCommSemiringLaws.sum_eq_zero n
    (fun k hk => law.toCommSemiringLaws.mul_of_right_zero (L i k) (h k hk))

/-! ### Values of polynomials at a matrix -/

/-- A polynomial whose coefficients are zero has the value zero. -/
theorem matrixValue_eq_zero (n : Nat) (m : Nat → Nat → A) {p : List A}
    (h : ∀ k, r.eqv (coeff r.toCommSemiringOps p k) r.zero) (i j : Nat) :
    r.eqv (matrixValue r n m p i j) r.zero :=
  List.rec (motive := fun p => (∀ k, r.eqv (coeff r.toCommSemiringOps p k) r.zero) →
      ∀ i, r.eqv (matrixValue r n m p i j) r.zero)
    (fun _ _ => law.refl r.zero)
    (fun _ _ ih h _ => law.toCommSemiringLaws.add_eq_zero
      (law.toCommSemiringLaws.mul_of_left_zero (h Nat.zero) _)
      (product_eq_zero law n (fun k _ => ih (fun k => h k.succ) k))) p h i

/-- The value of a polynomial at a matrix depends only on the coefficients of the polynomial and on
the entries of the matrix below the size. -/
theorem matrixValue_congr (n : Nat) {m m' : Nat → Nat → A}
    (hm : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (m i j) (m' i j)) {p q : List A}
    (h : Same r.toCommSemiringOps p q) {i : Nat} (hi : Nat.lt i n) (j : Nat) :
    r.eqv (matrixValue r n m p i j) (matrixValue r n m' q i j) :=
  List.rec (motive := fun p => ∀ q, Same r.toCommSemiringOps p q → ∀ i, Nat.lt i n →
      r.eqv (matrixValue r n m p i j) (matrixValue r n m' q i j))
    (fun _ h i _ => law.symm (matrixValue_eq_zero law n m' (fun k => law.symm (h k)) i j))
    (fun a p ih q => List.casesOn (motive := fun q => Same r.toCommSemiringOps (List.cons a p) q →
        ∀ i, Nat.lt i n →
          r.eqv (matrixValue r n m (List.cons a p) i j) (matrixValue r n m' q i j))
      q (fun h i _ => matrixValue_eq_zero law n m h i j)
      (fun _ q h i hi => law.add_congr (law.mul_congr (h Nat.zero) (law.refl _))
        (product_congr_of_lt law n (fun k hk => hm i k hi hk)
          (fun k hk => ih q (fun k => h k.succ) k hk)))) p q h i hi

/-- The value of a constant polynomial is a multiple of the identity matrix. -/
theorem matrixValue_C (n : Nat) (m : Nat → Nat → A) (c : A) (i j : Nat) :
    r.eqv (matrixValue r n m (C c) i j) (r.mul c (identity r i j)) :=
  law.trans (law.add_congr (law.refl _) (product_eq_zero law n (fun _ _ => law.refl r.zero)))
    (law.add_zero _)

/-- The value of the polynomial `X` is the matrix. -/
theorem matrixValue_X (n : Nat) (m : Nat → Nat → A) (i : Nat) {j : Nat} (hj : Nat.lt j n) :
    r.eqv (matrixValue r n m (X r.toCommSemiringOps) i j) (m i j) :=
  law.trans (law.add_congr (law.zero_mul _)
      (law.trans (product_congr_of_lt law n (fun _ _ => law.refl _)
          (fun k _ => law.trans (matrixValue_C law n m r.one k j) (law.one_mul _)))
        (Determinant.product_identity law n m i hj)))
    (law.zero_add _)

/-- The value of a sum of polynomials is the sum of the values. -/
theorem matrixValue_add (n : Nat) (m : Nat → Nat → A) (p q : List A) (i j : Nat) :
    r.eqv (matrixValue r n m ((polyRing r).add p q) i j)
      (r.add (matrixValue r n m p i j) (matrixValue r n m q i j)) :=
  List.rec (motive := fun p => ∀ q i, r.eqv (matrixValue r n m ((polyRing r).add p q) i j)
      (r.add (matrixValue r n m p i j) (matrixValue r n m q i j)))
    (fun _ _ => law.symm (law.zero_add _))
    (fun a p ih q => List.casesOn (motive := fun q => ∀ i,
        r.eqv (matrixValue r n m ((polyRing r).add (List.cons a p) q) i j)
          (r.add (matrixValue r n m (List.cons a p) i j) (matrixValue r n m q i j)))
      q (fun _ => law.symm (law.add_zero _))
      (fun b q i => law.trans (law.add_congr (law.refl _)
          (law.trans (product_congr_of_lt law n
              (N' := fun i j => r.add (matrixValue r n m p i j) (matrixValue r n m q i j))
              (fun _ _ => law.refl _) (fun k _ => ih q k))
            (product_add law n m (matrixValue r n m p) (matrixValue r n m q) i j)))
        (prove r law (.cons a (.cons b (.cons (identity r i j)
            (.cons (product r n m (matrixValue r n m p) i j)
              (.cons (product r n m (matrixValue r n m q) i j) (.nil r))))))
          (((e0.add e1).mul e2).add (e3.add e4))
          (((e0.mul e2).add e3).add ((e1.mul e2).add e4)) rfl))) p q i

/-- The value of a scalar multiple is the scalar multiple of the value. -/
theorem matrixValue_smul (n : Nat) (m : Nat → Nat → A) (c : A) (p : List A) (i j : Nat) :
    r.eqv (matrixValue r n m (smul r.toCommSemiringOps c p) i j)
      (r.mul c (matrixValue r n m p i j)) :=
  List.rec (motive := fun p => ∀ i,
      r.eqv (matrixValue r n m (smul r.toCommSemiringOps c p) i j)
        (r.mul c (matrixValue r n m p i j)))
    (fun _ => law.symm (law.mul_zero c))
    (fun a p ih i => law.trans (law.add_congr (law.refl _)
        (law.trans (product_congr_of_lt law n (N' := fun i j => r.mul c (matrixValue r n m p i j))
            (fun _ _ => law.refl _) (fun k _ => ih k))
          (product_smul law n c m (matrixValue r n m p) i j)))
      (prove r law (.cons c (.cons a (.cons (identity r i j)
          (.cons (product r n m (matrixValue r n m p) i j) (.nil r)))))
        (((e0.mul e1).mul e2).add (e0.mul e3)) (e0.mul ((e1.mul e2).add e3)) rfl)) p i

/-- The value of a product of polynomials is the product of the values. -/
theorem matrixValue_mul (n : Nat) (m : Nat → Nat → A) (p q : List A) {i : Nat} (hi : Nat.lt i n)
    (j : Nat) : r.eqv (matrixValue r n m ((polyRing r).mul p q) i j)
      (product r n (matrixValue r n m p) (matrixValue r n m q) i j) :=
  let Q := matrixValue r n m q
  List.rec (motive := fun p => ∀ i, Nat.lt i n →
      r.eqv (matrixValue r n m ((polyRing r).mul p q) i j)
        (product r n (matrixValue r n m p) Q i j))
    (fun _ _ => law.symm (law.toCommSemiringLaws.sum_eq_zero n (fun _ _ => law.zero_mul _)))
    (fun a p ih i hi =>
      let V := matrixValue r n m p
      law.trans (matrixValue_add law n m (smul r.toCommSemiringOps a q)
          (List.cons r.zero ((polyRing r).mul p q)) i j)
        (law.trans (law.add_congr (matrixValue_smul law n m a q i j)
            (law.trans (law.add_congr (law.zero_mul _)
                (law.trans (product_congr_of_lt law n (fun _ _ => law.refl _) ih)
                  (law.symm (product_assoc r law n m V Q i j))))
              (law.zero_add _)))
          (law.symm (law.trans (add_product law n (fun i j => r.mul a (identity r i j))
              (product r n m V) Q i j)
            (law.add_congr (law.trans (smul_product law n a (identity r) Q i j)
              (law.mul_congr (law.refl a) (Determinant.identity_product law n Q hi j)))
              (law.refl _)))))) p i hi

/-- Two values of polynomials at the same matrix commute. -/
theorem matrixValue_comm (n : Nat) (m : Nat → Nat → A) (p q : List A) {i : Nat}
    (hi : Nat.lt i n) (j : Nat) :
    r.eqv (product r n (matrixValue r n m p) (matrixValue r n m q) i j)
      (product r n (matrixValue r n m q) (matrixValue r n m p) i j) :=
  law.trans (law.symm (matrixValue_mul law n m p q hi j))
    (law.trans (matrixValue_congr law n (fun _ _ _ _ => law.refl _)
        ((polyRingLaws law).mul_comm p q) hi j)
      (matrixValue_mul law n m q p hi j))

/-- A matrix commutes with the values of polynomials at it. -/
theorem product_matrixValue_comm (n : Nat) (m : Nat → Nat → A) (p : List A) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv (product r n m (matrixValue r n m p) i j)
      (product r n (matrixValue r n m p) m i j) :=
  law.trans (product_congr_of_lt law n
      (fun _ hk => law.symm (matrixValue_X law n m i hk)) (fun _ _ => law.refl _))
    (law.trans (matrixValue_comm law n m (X r.toCommSemiringOps) p hi j)
      (product_congr_of_lt law n (fun _ _ => law.refl _)
        (fun k _ => matrixValue_X law n m k hj)))

end Omega.RangeMatrix
