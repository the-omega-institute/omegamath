/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.Polynomial

/-!
Omega original.

Polynomials that vanish at a square matrix over a commutative ring. The characteristic polynomial of
the matrix is one of them, and it divides the `n`-th power of every other one when the matrix has
size `n`: the matrix `p (X) 1` is a multiple of `X 1 - m` when `p (m) = 0`, and the determinant of
`p (X) 1` is `p ^ n`.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open CoeffList
open Determinant (charpoly matrixPower det shifted)
open Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5)

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (law : r.Laws)
include law

/-- The product of a matrix with a linear combination of matrices. -/
theorem product_sum (n : Nat) (L : Nat → Nat → A) (c : Nat → A) (M : Nat → Nat → Nat → A)
    (N i j : Nat) : r.eqv
      (product r n L (fun i j => r.toCommSemiringOps.sum (fun k => r.mul (c k) (M k i j)) N) i j)
      (r.toCommSemiringOps.sum (fun k => r.mul (c k) (product r n L (M k) i j)) N) :=
  Nat.rec (motive := fun N => r.eqv
      (product r n L (fun i j => r.toCommSemiringOps.sum (fun k => r.mul (c k) (M k i j)) N) i j)
      (r.toCommSemiringOps.sum (fun k => r.mul (c k) (product r n L (M k) i j)) N))
    (product_eq_zero law n (fun _ _ => law.refl r.zero))
    (fun N ih => law.trans (product_add law n L
        (fun i j => r.toCommSemiringOps.sum (fun k => r.mul (c k) (M k i j)) N)
        (fun i j => r.mul (c N) (M N i j)) i j)
      (law.add_congr ih (product_smul law n (c N) L (M N) i j))) N

/-- A matrix commutes with its powers. -/
theorem product_matrixPower_comm (n : Nat) (m : Nat → Nat → A) (k : Nat) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) :
    r.eqv (product r n m (matrixPower r n m k) i j) (matrixPower r n m k.succ i j) :=
  Nat.rec (motive := fun k => ∀ i j, Nat.lt i n → Nat.lt j n →
      r.eqv (product r n m (matrixPower r n m k) i j) (matrixPower r n m k.succ i j))
    (fun i j hi hj => law.trans (Determinant.product_identity law n m i hj)
      (law.symm (Determinant.identity_product law n m hi j)))
    (fun k ih i j hi _ => law.trans (law.symm (product_assoc r law n m (matrixPower r n m k) m i j))
      (product_congr_of_lt law n (fun l hl => ih i l hi hl) (fun _ _ => law.refl _))) k i j hi hj

/-- The value of the polynomial `X ^ k` at a matrix is the power of the matrix. -/
theorem matrixValue_pow_X (n : Nat) (m : Nat → Nat → A) (k : Nat) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) :
    r.eqv (matrixValue r n m
      ((polyRing r).toCommSemiringOps.pow (X r.toCommSemiringOps) k) i j)
      (matrixPower r n m k i j) :=
  Nat.rec (motive := fun k => ∀ i, Nat.lt i n → r.eqv (matrixValue r n m
      ((polyRing r).toCommSemiringOps.pow (X r.toCommSemiringOps) k) i j)
      (matrixPower r n m k i j))
    (fun i _ => law.trans (matrixValue_C law n m r.one i j) (law.one_mul _))
    (fun k ih i hi => law.trans (matrixValue_mul law n m (X r.toCommSemiringOps)
        ((polyRing r).toCommSemiringOps.pow (X r.toCommSemiringOps) k) hi j)
      (law.trans (product_congr_of_lt law n (fun _ hl => matrixValue_X law n m i hl)
          (fun l hl => ih l hl))
        (product_matrixPower_comm law n m k hi hj))) k i hi

/-- The value of a polynomial at a matrix is the sum of the powers of the matrix with the
coefficients of the polynomial, up to any bound from which on all coefficients are zero. -/
theorem matrixValue_eq_sum (n : Nat) (m : Nat → Nat → A) (p : List A) (N : Nat)
    (h : ∀ k, Nat.le N k → r.eqv (coeff r.toCommSemiringOps p k) r.zero) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv (matrixValue r n m p i j)
      (r.toCommSemiringOps.sum (fun k => r.mul (coeff r.toCommSemiringOps p k)
        (matrixPower r n m k i j)) N) :=
  let R := r.toCommSemiringOps
  have lawR : R.Laws := law.toCommSemiringLaws
  List.rec (motive := fun p => ∀ N,
      (∀ k, Nat.le N k → r.eqv (coeff R p k) r.zero) → ∀ i, Nat.lt i n →
        r.eqv (matrixValue r n m p i j)
          (R.sum (fun k => r.mul (coeff R p k) (matrixPower r n m k i j)) N))
    (fun N _ _ _ => law.symm (lawR.sum_eq_zero N (fun _ _ => law.zero_mul _)))
    (fun a p ih N => Nat.casesOn (motive := fun N =>
        (∀ k, Nat.le N k → r.eqv (coeff R (List.cons a p) k) r.zero) → ∀ i, Nat.lt i n →
          r.eqv (matrixValue r n m (List.cons a p) i j)
            (R.sum (fun k => r.mul (coeff R (List.cons a p) k) (matrixPower r n m k i j)) N)) N
      (fun h i _ => matrixValue_eq_zero law n m (fun k => h k (Nat.zero_le k)) i j)
      (fun N h i hi => law.trans (law.add_congr (law.refl _)
          (law.trans (product_congr_of_lt law n
              (N' := fun i j => R.sum (fun k => r.mul (coeff R p k) (matrixPower r n m k i j)) N)
              (fun _ _ => law.refl _)
              (fun k hk => ih N (fun k g => h k.succ (Nat.succ_le_succ g)) k hk))
            (law.trans (product_sum law n m (coeff R p) (matrixPower r n m) N i j)
              (lawR.sum_congr N (fun k _ => law.mul_congr (law.refl _)
                (product_matrixPower_comm law n m k hi hj))))))
        (law.symm (lawR.sum_succ_head (fun k => r.mul (coeff R (List.cons a p) k)
          (matrixPower r n m k i j)) N)))) p N h i hi

/-- **The theorem of Cayley and Hamilton** for the value computed by Horner's rule: the
characteristic polynomial of a matrix has the value zero at the matrix. -/
theorem matrixValue_charpoly (n : Nat) (m : Nat → Nat → A) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) : r.eqv (matrixValue r n m (charpoly r n m) i j) r.zero :=
  law.trans (matrixValue_eq_sum law n m (charpoly r n m) n.succ
      (fun _ hk => Determinant.coeff_charpoly_of_lt law hk m) hi hj)
    (Determinant.cayley_hamilton law n m hi hj)

/-- A multiple of a polynomial that vanishes at a matrix vanishes there. -/
theorem matrixValue_eq_zero_of_divides (n : Nat) (m : Nat → Nat → A) {p q : List A}
    (h : (polyRing r).Divides p q)
    (hp : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (matrixValue r n m p i j) r.zero) {i j : Nat}
    (hi : Nat.lt i n) (hj : Nat.lt j n) : r.eqv (matrixValue r n m q i j) r.zero :=
  h.elim (fun c hc => law.trans
    (matrixValue_congr law n (fun _ _ _ _ => law.refl _)
      ((polyRingLaws law).trans hc ((polyRingLaws law).mul_comm p c)) hi j)
    (law.trans (matrixValue_mul law n m c p hi j)
      (product_eq_zero law n (fun k hk => hp k j hk hj))))

/-! ### The characteristic polynomial divides powers of annihilating polynomials -/

/-- The product of `X 1 - m` with the quotient matrix of `p` is `p (X) 1 - p (m)`. -/
theorem shifted_product_quotientMatrix (n : Nat) (m : Nat → Nat → A) (p : List A) {i : Nat}
    (hi : Nat.lt i n) {j : Nat} (hj : Nat.lt j n) : (polyRing r).eqv
      (product (polyRing r) n
        (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j)))
        (quotientMatrix r n m p) i j)
      ((polyRing r).sub ((polyRing r).mul p (identity (polyRing r) i j))
        (C (matrixValue r n m p i j))) :=
  let P := polyRing r
  let Y := X r.toCommSemiringOps
  let M := fun i j => C (m i j)
  have lawP : P.Laws := polyRingLaws law
  have hC := C_isRingHom law
  have zero : P.eqv P.zero (C r.zero) := lawP.refl _
  List.rec (motive := fun p => ∀ i, Nat.lt i n → P.eqv
      (product P n (shifted P Y M) (quotientMatrix r n m p) i j)
      (P.sub (P.mul p (identity P i j)) (C (matrixValue r n m p i j))))
    (fun _ _ => lawP.trans (product_eq_zero lawP n (fun _ _ => lawP.refl P.zero))
      (lawP.symm (lawP.trans (lawP.sub_congr (b := P.zero)
          (lawP.trans (lawP.mul_congr (lawP.symm (C_zero law.toCommSemiringLaws))
            (lawP.refl _)) (lawP.zero_mul _)) zero) (lawP.add_neg P.zero))))
    (fun a p ih i hi =>
      let Q := quotientMatrix r n m p
      let MQ := product P n M Q
      let V := matrixValue r n m p
      let one := identity P i j
      let U := product r n m V i j
      let scaled := fun i j => P.mul p (identity P i j)
      have unit : P.eqv (C (identity r i j)) one := Determinant.rel_of_eq lawP
        (Determinant.pick_map (C : A → List A) r.one r.zero i j).symm
      have first : ∀ k, P.eqv (product P n M scaled k j) (P.mul p (M k j)) := fun k =>
        lawP.trans (product_smul lawP n p M (identity P) k j)
          (lawP.mul_congr (lawP.refl p) (Determinant.product_identity lawP n M k hj))
      have inner : P.eqv (P.sub (P.mul Y (MQ i j)) (product P n M MQ i j))
          (P.sub (P.mul p (M i j)) (C U)) :=
        lawP.trans (lawP.symm (lawP.trans
            (product_sub lawP n M (fun i j => P.mul Y (Q i j)) MQ i j)
            (lawP.sub_congr (product_smul lawP n Y M Q i j) (lawP.refl _))))
          (lawP.trans (product_congr_of_lt lawP n
              (N' := fun i j => P.sub (scaled i j) (C (V i j))) (fun _ _ => lawP.refl _)
              (fun k hk => lawP.trans
                (lawP.symm (Determinant.shifted_product lawP n Y M Q hk j)) (ih k hk)))
            (lawP.trans (product_sub lawP n M scaled (fun i j => C (V i j)) i j)
              (lawP.sub_congr (first i)
                (lawP.symm (Determinant.map_product (s := P) hC lawP n m V i j)))))
      lawP.trans (Determinant.shifted_product lawP n Y M
          (fun i j => P.add (scaled i j) (MQ i j)) hi j)
        (lawP.trans (lawP.sub_congr (lawP.refl _)
            (lawP.trans (product_add lawP n M scaled MQ i j)
              (lawP.add_congr (first i) (lawP.refl _))))
          (lawP.trans (prove P lawP (.cons Y (.cons p (.cons one (.cons (MQ i j)
                (.cons (M i j) (.cons (product P n M MQ i j) (.nil P)))))))
              ((e0.mul ((e1.mul e2).add e3)).sub ((e1.mul e4).add e5))
              ((((e0.mul e1).mul e2).sub (e1.mul e4)).add ((e0.mul e3).sub e5)) rfl)
            (lawP.trans (lawP.add_congr (lawP.refl _) inner)
              (lawP.trans (prove P lawP (.cons Y (.cons p (.cons one (.cons (M i j)
                    (.cons (C a) (.cons (C U) (.nil P)))))))
                  ((((e0.mul e1).mul e2).sub (e1.mul e3)).add ((e1.mul e3).sub e5))
                  (((e4.add (e0.mul e1)).mul e2).sub ((e4.mul e2).add e5)) rfl)
                (lawP.sub_congr
                  (lawP.mul_congr (lawP.symm (cons_eqv law.toCommSemiringLaws a p))
                    (lawP.refl one))
                  (lawP.symm (lawP.trans (hC.map_add (r.mul a (identity r i j)) U)
                    (lawP.add_congr (lawP.trans (hC.map_mul a (identity r i j))
                      (lawP.mul_congr (lawP.refl (C a)) unit)) (lawP.refl (C U))))))))))) p i hi

/-- The determinant of a multiple of the identity matrix is a power of the factor. -/
theorem det_smul_identity (n : Nat) (c : A) :
    r.eqv (det r n (fun i j => r.mul c (identity r i j))) (r.toCommSemiringOps.pow c n) :=
  have power : ∀ a, r.eqv (Determinant.productFrom r n a (fun _ => c))
      (r.toCommSemiringOps.pow c n) := fun a =>
    Nat.rec (motive := fun n => ∀ a, r.eqv (Determinant.productFrom r n a (fun _ => c))
        (r.toCommSemiringOps.pow c n)) (fun _ => law.refl _)
      (fun _ ih a => law.mul_congr (law.refl c) (ih a.succ)) n a
  law.trans ((Determinant.minor_form r law n Nat.zero).scale_rows r law n Nat.zero (fun _ => c)
      (identity r))
    (law.trans (law.mul_congr (power Nat.zero) (Determinant.det_identity law n)) (law.mul_one _))

/-- **Annihilating polynomials.** If a polynomial `p` has the value zero at a matrix of size `n`,
then the characteristic polynomial of the matrix divides the `n`-th power of `p`. -/
theorem charpoly_divides_pow (n : Nat) (m : Nat → Nat → A) (p : List A)
    (h : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (matrixValue r n m p i j) r.zero) :
    (polyRing r).Divides (charpoly r n m) ((polyRing r).toCommSemiringOps.pow p n) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  let M := shifted P (X r.toCommSemiringOps) (fun i j => C (m i j))
  ⟨det P n (quotientMatrix r n m p), lawP.symm (lawP.trans
    (lawP.symm (Determinant.det_product lawP n M (quotientMatrix r n m p)))
    (lawP.trans (Determinant.det_congr lawP n (fun i j hi hj => lawP.trans
        (shifted_product_quotientMatrix law n m p hi hj)
        (lawP.trans (lawP.sub_congr (b := P.mul p (identity P i j)) (d := P.zero) (lawP.refl _)
            ((C_isRingHom law).congr (h i j hi hj)))
          (prove P lawP (.cons (P.mul p (identity P i j)) (.nil P)) (e0.sub .zero) e0 rfl))))
      (det_smul_identity lawP n p)))⟩

end Omega.RangeMatrix
