/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.CharacteristicPolynomial
public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.Semiring.Polynomial.Degree

/-!
Omega original.

For square matrices `a` and `b` of the same size over any commutative ring the matrices `y 1 - a b`
and `y 1 - b a` have the same determinant, so `a b` and `b a` have the same characteristic
polynomial. The proof replaces `a` by `T 1 + a` with a new variable `T`. The determinant of this
matrix is a monic polynomial in `T` and can be cancelled. Similar matrices therefore have the same
characteristic polynomial. An inverse on one side is an inverse on both sides.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)
open CoeffList (C X Same eval polyRing polyRingLaws coeff C_isRingHom eval_isRingHom)

private def x (i : Nat) : Expr := .var i

section Maps

variable {A B : Type} {relation : A → A → Prop} {relation' : B → B → Prop}
variable {r : CommRingOps A relation} {s : CommRingOps B relation'} {f : A → B}
variable (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) (lawS : s.Laws)
include hf lawS

/-- A homomorphism maps a product of matrices to the product of the mapped matrices. -/
theorem map_product (n : Nat) (a b : Nat → Nat → A) (i j : Nat) :
    s.eqv (f (RangeMatrix.product r n a b i j))
      (RangeMatrix.product s n (fun i j => f (a i j)) (fun i j => f (b i j)) i j) :=
  Nat.rec (motive := fun n => s.eqv (f (RangeMatrix.product r n a b i j))
      (RangeMatrix.product s n (fun i j => f (a i j)) (fun i j => f (b i j)) i j)) hf.map_zero
    (fun n ih => lawS.trans (hf.map_add _ _)
      (lawS.add_congr ih (hf.map_mul (a i n) (b n j)))) n

/-- A homomorphism maps the entries of `y 1 - m` to those of `f y 1 - f m`. -/
theorem map_shifted (law : r.Laws) (y : A) (m : Nat → Nat → A) (i j : Nat) :
    s.eqv (f (shifted r y m i j)) (shifted s (f y) (fun i j => f (m i j)) i j) :=
  lawS.trans (hf.map_sub law lawS _ _) (lawS.sub_congr
    (lawS.trans (rel_of_eq lawS (pick_map f y r.zero i j).symm)
      (pick_congr (lawS.refl _) hf.map_zero i j)) (lawS.refl _))

end Maps

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (law : r.Laws)
include law

/-- The matrices `y 1 - m` depend only on the values of their entries. -/
theorem shifted_congr {y y' : A} {m m' : Nat → Nat → A} (h : r.eqv y y') {i j : Nat}
    (same : r.eqv (m i j) (m' i j)) : r.eqv (shifted r y m i j) (shifted r y' m' i j) :=
  law.sub_congr (pick_congr h (law.refl _) i j) same

/-- The determinant of the product of two matrices is the product of the determinants. -/
theorem det_product (n : Nat) (a b : Nat → Nat → A) :
    r.eqv (det r n (RangeMatrix.product r n a b)) (r.mul (det r n a) (det r n b)) :=
  law.trans (det_congr law n (fun i j _ _ =>
    law.symm (sumFrom_eq_sumRange law n (fun k => r.mul (a i k) (b k j))))) (det_mul r law n a b)

/-- The identity matrix is neutral on the left. -/
theorem identity_product (n : Nat) (a : Nat → Nat → A) {i : Nat} (hi : Nat.lt i n) (j : Nat) :
    r.eqv (RangeMatrix.product r n (identity r) a i j) (a i j) :=
  law.trans (law.symm (sumFrom_eq_sumRange law n (fun k => r.mul (identity r i k) (a k j))))
    (law.trans (sumFrom_single law n Nat.zero i _ (Nat.zero_le i)
      (Nat.lt_of_lt_of_eq hi (Nat.zero_add _).symm) (fun _ h =>
        law.trans (law.mul_congr (identity_ne law (fun e => h e.symm)) (law.refl _))
          (law.zero_mul _)))
      (law.trans (law.mul_congr (identity_self law i) (law.refl _)) (law.one_mul _)))

/-- The identity matrix is neutral on the right. -/
theorem product_identity (n : Nat) (a : Nat → Nat → A) (i : Nat) {j : Nat} (hj : Nat.lt j n) :
    r.eqv (RangeMatrix.product r n a (identity r) i j) (a i j) :=
  law.trans (law.symm (sumFrom_eq_sumRange law n (fun k => r.mul (a i k) (identity r k j))))
    (combine_identity law n Nat.zero j (a i) (Nat.zero_le j)
      (Nat.lt_of_lt_of_eq hj (Nat.zero_add _).symm))

/-- The product of `y 1 - m` and `a` is `y a - m a`. -/
theorem shifted_product (n : Nat) (y : A) (m a : Nat → Nat → A) {i : Nat} (hi : Nat.lt i n)
    (j : Nat) : r.eqv (RangeMatrix.product r n (shifted r y m) a i j)
      (r.sub (r.mul y (a i j)) (RangeMatrix.product r n m a i j)) :=
  law.trans (RangeRing.sum_congr r law _
      (fun k => r.sub (r.mul y (r.mul (identity r i k) (a k j))) (r.mul (m i k) (a k j)))
      (fun k => law.trans (law.mul_congr (law.sub_congr (pick_eq_mul law y i k) (law.refl _))
          (law.refl _))
        (Polynomial.prove r law (.cons y (.cons (identity r i k) (.cons (m i k) (.cons (a k j)
            (.nil r)))))
          ((((x 0).mul (x 1)).sub (x 2)).mul (x 3))
          (((x 0).mul ((x 1).mul (x 3))).sub ((x 2).mul (x 3))) rfl)) n)
    (law.trans (RangeRing.sum_sub r law _ _ n) (law.sub_congr
      (law.trans (RangeBilinear.sum_mul_left r law y _ n)
        (law.mul_congr (law.refl y) (identity_product law n a hi j))) (law.refl _)))

/-- The product of `a` and `y 1 - m` is `y a - a m`. -/
theorem product_shifted (n : Nat) (y : A) (m a : Nat → Nat → A) (i : Nat) {j : Nat}
    (hj : Nat.lt j n) : r.eqv (RangeMatrix.product r n a (shifted r y m) i j)
      (r.sub (r.mul y (a i j)) (RangeMatrix.product r n a m i j)) :=
  law.trans (RangeRing.sum_congr r law _
      (fun k => r.sub (r.mul y (r.mul (a i k) (identity r k j))) (r.mul (a i k) (m k j)))
      (fun k => law.trans (law.mul_congr (law.refl _)
          (law.sub_congr (pick_eq_mul law y k j) (law.refl _)))
        (Polynomial.prove r law (.cons y (.cons (identity r k j) (.cons (m k j) (.cons (a i k)
            (.nil r)))))
          ((x 3).mul (((x 0).mul (x 1)).sub (x 2)))
          (((x 0).mul ((x 3).mul (x 1))).sub ((x 3).mul (x 2))) rfl)) n)
    (law.trans (RangeRing.sum_sub r law _ _ n) (law.sub_congr
      (law.trans (RangeBilinear.sum_mul_left r law y _ n)
        (law.mul_congr (law.refl y) (product_identity law n a i hj))) (law.refl _)))

/-- For square matrices `a` and `b` the determinants of `y 1 - a b` and `y 1 - b a`, multiplied by
the determinant of `a`, agree. -/
private theorem det_shifted_mul (n : Nat) (y : A) (a b : Nat → Nat → A) :
    r.eqv (r.mul (det r n a) (det r n (shifted r y (RangeMatrix.product r n a b))))
      (r.mul (det r n a) (det r n (shifted r y (RangeMatrix.product r n b a)))) :=
  law.trans (law.mul_comm _ _) (law.trans (law.symm (det_product law n _ _))
    (law.trans (det_congr law n (fun i j hi hj =>
        law.trans (shifted_product law n y (RangeMatrix.product r n a b) a hi j)
          (law.trans (law.sub_congr (law.refl _) (RangeMatrix.product_assoc r law n a b a i j))
            (law.symm (product_shifted law n y (RangeMatrix.product r n b a) a i hj)))))
      (det_product law n _ _)))

/-- For square matrices `a` and `b` of the same size the determinants of `y 1 - a b` and of
`y 1 - b a` agree, over every commutative ring. -/
theorem det_shifted_product_comm (n : Nat) (y : A) (a b : Nat → Nat → A) :
    r.eqv (det r n (shifted r y (RangeMatrix.product r n a b)))
      (det r n (shifted r y (RangeMatrix.product r n b a))) :=
  let R := r.toCommSemiringOps
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  let a' := shifted P (X R) (fun i j => C (r.neg (a i j)))
  let b' := fun i j => C (b i j)
  let D := det P n (shifted P (C y) (RangeMatrix.product P n a' b'))
  let D' := det P n (shifted P (C y) (RangeMatrix.product P n b' a'))
  have cancel : P.eqv D D' := lawP.sub_eq_zero_iff.mp (fun k =>
    law.trans (CoeffList.eq_zero_of_monic_mul law.toCommSemiringLaws (p := det P n a')
        (coeff_charpoly_size law n (fun i j => r.neg (a i j)))
        (fun _ h => coeff_charpoly_of_lt law h (fun i j => r.neg (a i j)))
        (fun k => law.trans (lawP.trans (Polynomial.prove P lawP (.cons (det P n a') (.cons D
              (.cons D' (.nil P)))) ((x 0).mul ((x 1).sub (x 2)))
              (((x 0).mul (x 1)).sub ((x 0).mul (x 2))) rfl)
            (lawP.sub_eq_zero_iff.mpr (det_shifted_mul lawP n (C y) a' b')) k) (constant_zero k)) k)
      (law.symm (constant_zero k)))
  let e := fun p => eval R p r.zero
  have he := eval_isRingHom law r.zero
  have ha : ∀ i j, r.eqv (e (a' i j)) (a i j) := fun i j =>
    law.trans (map_shifted (r := P) he law lawP (X R) _ i j)
      (law.trans (law.sub_congr (law.trans (pick_eq_mul law _ i j)
          (law.trans (law.mul_congr (CoeffList.aeval_X law.toCommSemiringLaws
            (R.isHom_id law.toCommSemiringLaws) r.zero) (law.refl _)) (law.zero_mul _)))
          (CoeffList.aeval_C law.toCommSemiringLaws (r.neg (a i j)) r.zero))
        (Polynomial.prove r law (.cons (a i j) (.nil r)) (Expr.zero.sub (x 0).neg) (x 0) rfl))
  have hb : ∀ i j, r.eqv (e (b' i j)) (b i j) := fun i j =>
    CoeffList.aeval_C law.toCommSemiringLaws (b i j) r.zero
  have hy : r.eqv (e (C y)) y := CoeffList.aeval_C law.toCommSemiringLaws y r.zero
  have read : ∀ (u v : Nat → Nat → List A) (u' v' : Nat → Nat → A),
      (∀ i j, r.eqv (e (u i j)) (u' i j)) → (∀ i j, r.eqv (e (v i j)) (v' i j)) →
        r.eqv (e (det P n (shifted P (C y) (RangeMatrix.product P n u v))))
          (det r n (shifted r y (RangeMatrix.product r n u' v'))) := fun u v _ _ hu hv =>
    law.trans (map_det (r := P) he lawP law n _) (det_congr law n (fun i j _ _ =>
      law.trans (map_shifted (r := P) he law lawP (C y) _ i j)
        (shifted_congr law hy (law.trans (map_product (r := P) he law n u v i j)
          (RangeMatrix.product_congr r law n hu hv i j)))))
  law.trans (law.symm (read a' b' a b ha hb))
    (law.trans (he.congr cancel) (read b' a' b a hb ha))
where
  constant_zero (k : Nat) : r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero :=
    Nat.casesOn (motive := fun k => r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero) k
      (law.refl _) (fun _ => law.refl _)

/-- The products `a b` and `b a` of two square matrices of the same size have the same
characteristic polynomial, over every commutative ring. -/
theorem charpoly_product_comm (n : Nat) (a b : Nat → Nat → A) :
    Same r.toCommSemiringOps (charpoly r n (RangeMatrix.product r n a b))
      (charpoly r n (RangeMatrix.product r n b a)) :=
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  let Y := X r.toCommSemiringOps
  let c := fun (m : Nat → Nat → A) i j => C (m i j)
  have read : ∀ a b : Nat → Nat → A, P.eqv (charpoly r n (RangeMatrix.product r n a b))
      (det P n (shifted P Y (RangeMatrix.product P n (c a) (c b)))) := fun a b =>
    det_congr lawP n (fun i j _ _ => shifted_congr lawP (lawP.refl Y)
      (map_product (s := P) (C_isRingHom law) lawP n a b i j))
  lawP.trans (read a b) (lawP.trans (det_shifted_product_comm lawP n Y (c a) (c b))
    (lawP.symm (read b a)))

/-- An inverse of a square matrix on one side is an inverse on both sides, over every commutative
ring. -/
theorem inverse_comm (n : Nat) (p q : Nat → Nat → A)
    (h : ∀ i j, Nat.lt i n → Nat.lt j n →
      r.eqv (RangeMatrix.product r n p q i j) (identity r i j)) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) : r.eqv (RangeMatrix.product r n q p i j) (identity r i j) :=
  let M := RangeMatrix.product r n
  let d := det r n p
  let adj := adjugate r n p
  have lawR := law.toCommSemiringLaws
  have unit : r.eqv (r.mul (det r n q) d) r.one :=
    law.trans (law.mul_comm _ _) (law.trans (law.symm (det_product law n p q))
      (law.trans (det_congr law n h) (det_identity law n)))
  have scaled : ∀ (i j : Nat), Nat.lt i n → Nat.lt j n → r.eqv (r.mul d (q i j)) (adj i j) :=
    fun i j hi hj =>
      law.trans (law.mul_congr (law.refl d) (law.symm (identity_product law n q hi j)))
        (law.trans (law.symm (RangeBilinear.sum_mul_left r law d _ n))
          (law.trans (lawR.sum_congr n (fun k hk => law.trans (law.symm (law.mul_assoc _ _ _))
              (law.mul_congr (law.symm (adjugate_product law n p i hk)) (law.refl (q k j)))))
            (law.trans (RangeMatrix.product_assoc r law n adj p q i j)
              (law.trans (lawR.sum_congr n (fun k hk => law.mul_congr (law.refl (adj i k))
                (h k j hk hj))) (product_identity law n adj i hj)))))
  have both : r.eqv (r.mul d (M q p i j)) (r.mul d (identity r i j)) :=
    law.trans (law.symm (RangeBilinear.sum_mul_left r law d _ n))
      (law.trans (lawR.sum_congr n (fun k hk => law.trans (law.symm (law.mul_assoc _ _ _))
          (law.mul_congr (scaled i k hi hk) (law.refl (p k j)))))
        (adjugate_product law n p i hj))
  have undo : ∀ c : A, r.eqv (r.mul (det r n q) (r.mul d c)) c := fun c =>
    law.trans (law.symm (law.mul_assoc _ _ _))
      (law.trans (law.mul_congr unit (law.refl c)) (law.one_mul c))
  law.trans (law.symm (undo _)) (law.trans (law.mul_congr (law.refl _) both) (undo _))

/-- Similar matrices have the same characteristic polynomial: if `p q` is the identity matrix, then
`p m q` has the characteristic polynomial of `m`. -/
theorem charpoly_similar (n : Nat) (m p q : Nat → Nat → A)
    (h : ∀ i j, Nat.lt i n → Nat.lt j n →
      r.eqv (RangeMatrix.product r n p q i j) (identity r i j)) :
    Same r.toCommSemiringOps
      (charpoly r n (RangeMatrix.product r n (RangeMatrix.product r n p m) q)) (charpoly r n m) :=
  let lawP := polyRingLaws law
  let M := RangeMatrix.product r n
  have lawR := law.toCommSemiringLaws
  lawP.trans (charpoly_product_comm law n (M p m) q) (charpoly_congr law n (fun i j hi _ =>
    law.trans (law.symm (RangeMatrix.product_assoc r law n q p m i j))
      (law.trans (lawR.sum_congr n (fun k hk => law.mul_congr
          (inverse_comm law n p q h hi hk) (law.refl (m k j)))) (identity_product law n m hi j))))

end Omega.Determinant
