/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.ListSum
public import OmegaMath.Algebra.Determinant.Eigenvector
public import OmegaMath.Algebra.Matrix.Annihilator
public import OmegaMath.Algebra.Semiring.Polynomial.RootFactorization
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

Interpolation at the eigenvalues of a matrix over a commutative ring. A polynomial in a matrix acts
on an eigenvector as multiplication by the value of the polynomial at the eigenvalue. Let the
product of the factors `X - c` over a list `K` of numbers with invertible differences vanish at the
matrix. Then the value of a polynomial `f` at the matrix depends only on the values `f (c)`, and it
is the sum of the matrices `f (c) (g c) (m)`, where `g c` is a polynomial that is one at `c` and
zero at the other members of `K`.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList
open Polynomial (prove e0 e1 e2 e3)
open Determinant (ScalesBy)

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (law : r.Laws)
include law

/-! ### Polynomials in a matrix and eigenvectors -/

/-- If the matrix multiplies a vector by `y`, then the value of a polynomial at the matrix
multiplies it by the value of the polynomial at `y`. -/
theorem scalesBy_matrixValue {n : Nat} {m : Nat → Nat → A} {y : A} {v : Nat → A}
    (h : ScalesBy r n m y v) (p : List A) :
    ScalesBy r n (matrixValue r n m p) (eval r.toCommSemiringOps p y) v :=
  let N : Nat → Nat → A := fun k _ => v k
  List.rec (motive := fun p => ScalesBy r n (matrixValue r n m p) (eval r.toCommSemiringOps p y) v)
    (fun i _ => law.trans (law.toCommSemiringLaws.sum_eq_zero n (fun _ _ => law.zero_mul _))
      (law.symm (law.zero_mul (v i))))
    (fun a p ih i hi =>
      let V := matrixValue r n m p
      let c := eval r.toCommSemiringOps p y
      have first : r.eqv (product r n (fun i j => r.mul a (identity r i j)) N i Nat.zero)
          (r.mul a (v i)) :=
        law.trans (smul_product law n a (identity r) N i Nat.zero)
          (law.mul_congr (law.refl a) (Determinant.identity_product law n N hi Nat.zero))
      have second : r.eqv (product r n (product r n m V) N i Nat.zero)
          (r.mul c (r.mul y (v i))) :=
        law.trans (product_assoc r law n m V N i Nat.zero)
          (law.trans (product_congr_of_lt law n (N' := fun i j => r.mul c (N i j))
              (fun _ _ => law.refl _) (fun k hk => ih k hk))
            (law.trans (product_smul law n c m N i Nat.zero)
              (law.mul_congr (law.refl c) (h i hi))))
      law.trans (add_product law n (fun i j => r.mul a (identity r i j)) (product r n m V) N i
          Nat.zero)
        (law.trans (law.add_congr first second)
          (prove r law (.cons a (.cons c (.cons y (.cons (v i) (.nil r)))))
            ((e0.mul e3).add (e1.mul (e2.mul e3))) ((e0.add (e2.mul e1)).mul e3) rfl))) p

/-! ### Interpolation -/

section

variable {n : Nat} {m : Nat → Nat → A} {K : List A}
variable (apart : List.Pairwise (fun c d => r.Divides (r.sub c d) r.one) K)
variable (zero : ∀ i j, Nat.lt i n → Nat.lt j n →
  r.eqv (matrixValue r n m (rootProduct r K) i j) r.zero)
include apart zero

/-- If the product of the factors `X - c` over a list of numbers with invertible differences
vanishes at a matrix, then two polynomials that agree at these numbers have the same value at the
matrix. -/
theorem matrixValue_eq_of_agree {p q : List A} (agree : ∀ c, List.Mem c K →
      r.eqv (eval r.toCommSemiringOps p c) (eval r.toCommSemiringOps q c)) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) :
    r.eqv (matrixValue r n m p i j) (matrixValue r n m q i j) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have divides : P.Divides (rootProduct r K) (P.sub p q) :=
    rootProduct_divides_of_roots law apart (fun c hc =>
      law.trans ((eval_isRingHom law c).map_sub lawP law p q)
        (law.sub_eq_zero_iff.mpr (agree c hc)))
  have same : r.eqv (matrixValue r n m p i j)
      (matrixValue r n m (P.add (P.sub p q) q) i j) :=
    matrixValue_congr law n (fun _ _ _ _ => law.refl _)
      (prove P lawP (.cons p (.cons q (.nil P))) e0 ((e0.sub e1).add e1) rfl) hi j
  law.trans same (law.trans (matrixValue_add law n m (P.sub p q) q i j)
    (law.trans (law.add_congr (matrixValue_eq_zero_of_divides law n m divides zero hi hj)
      (law.refl _)) (law.zero_add _)))

/-- **Interpolation at the eigenvalues.** Let `g c` be a polynomial that is one at the member `c` of
the list and zero at the other members. Then for every polynomial `f` the matrix `f (m)` is the sum
of the matrices `f (c) (g c) (m)`. -/
theorem matrixValue_eq_sumOver {g : A → List A}
    (one : ∀ c, List.Mem c K → r.eqv (eval r.toCommSemiringOps (g c) c) r.one)
    (other : List.Pairwise (fun c d => And (r.eqv (eval r.toCommSemiringOps (g c) d) r.zero)
      (r.eqv (eval r.toCommSemiringOps (g d) c) r.zero)) K) (f : List A) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv (matrixValue r n m f i j)
      (sumOver r K (fun c => r.mul (eval r.toCommSemiringOps f c) (matrixValue r n m (g c) i j))) :=
  let R := r.toCommSemiringOps
  let l := law.toCommSemiringLaws
  let P := polyRing r
  let term : A → List A := fun c => smul R (eval R f c) (g c)
  have values : ∀ d, r.eqv (eval R (sumOver P K term) d)
      (sumOver r K (fun c => r.mul (eval R f c) (eval R (g c) d))) := fun d =>
    law.trans (map_sumOver (r := P) law (eval_isRingHom law d) K term)
      (sumOver_congr law (fun c _ => aeval_smul l (R.isHom_id l) (eval R f c) (g c) d))
  have pairs : List.Pairwise (fun c d =>
      And (r.eqv (r.mul (eval R f c) (eval R (g c) d)) r.zero)
        (r.eqv (r.mul (eval R f d) (eval R (g d) c)) r.zero)) K :=
    List.Pairwise.imp (fun h => ⟨l.mul_of_right_zero _ h.left, l.mul_of_right_zero _ h.right⟩) other
  have agree : ∀ d, List.Mem d K → r.eqv (eval R f d) (eval R (sumOver P K term) d) := fun d hd =>
    law.symm (law.trans (values d) (law.trans
      (sumOver_single law (g := fun c d => r.mul (eval R f c) (eval R (g c) d)) pairs hd)
      (law.trans (law.mul_congr (law.refl _) (one d hd)) (law.mul_one _))))
  have entries : ∀ L : List A, r.eqv (matrixValue r n m (sumOver P L term) i j)
      (sumOver r L (fun c => r.mul (eval R f c) (matrixValue r n m (g c) i j))) := fun L =>
    List.rec (motive := fun L => r.eqv (matrixValue r n m (sumOver P L term) i j)
        (sumOver r L (fun c => r.mul (eval R f c) (matrixValue r n m (g c) i j))))
      (law.trans (matrixValue_C law n m r.zero i j) (law.zero_mul _))
      (fun c L ih => law.trans (matrixValue_add law n m (term c) (sumOver P L term) i j)
        (law.add_congr (matrixValue_smul law n m (eval R f c) (g c) i j) ih)) L
  law.trans (matrixValue_eq_of_agree law apart zero agree hi hj) (entries K)

end

end Omega.RangeMatrix
