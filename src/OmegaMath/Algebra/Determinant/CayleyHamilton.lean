/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.MinMax
public import OmegaMath.Algebra.Determinant.Similarity
public import OmegaMath.Algebra.Semiring.Polynomial.Division

/-!
Omega original.

The theorem of Cayley and Hamilton over every commutative ring: a square matrix is a root of its
characteristic polynomial. The proof compares coefficients in the identity of `X 1 - m` with its
adjugate. The powers of `m` turn these equations into a telescoping sum.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)
open CoeffList (C X polyRing polyRingLaws coeff coeff_add coeff_smul coeff_sub smul_eqv)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The power of a matrix of size `n` with the given exponent. -/
def matrixPower (n : Nat) (m : Nat → Nat → A) (k : Nat) : Nat → Nat → A :=
  Nat.rec (motive := fun _ => Nat → Nat → A) (identity r) (fun _ p => RangeMatrix.product r n p m) k

variable {r} (law : r.Laws)
include law

/-- The coefficients of the product of a constant matrix and a matrix of polynomials. -/
theorem coeff_product_C (n : Nat) (m : Nat → Nat → A) (b : Nat → Nat → List A) (i j k : Nat) :
    r.eqv (coeff r.toCommSemiringOps
        (RangeMatrix.product (polyRing r) n (fun i j => C (m i j)) b i j) k)
      (RangeMatrix.product r n m (fun i j => coeff r.toCommSemiringOps (b i j) k) i j) :=
  let R := r.toCommSemiringOps
  have lawR := law.toCommSemiringLaws
  Nat.rec (motive := fun n => r.eqv (coeff R
        (RangeMatrix.product (polyRing r) n (fun i j => C (m i j)) b i j) k)
      (RangeMatrix.product r n m (fun i j => coeff R (b i j) k) i j))
    (Nat.casesOn (motive := fun k => r.eqv (coeff R (polyRing r).zero k) r.zero) k (law.refl _)
      (fun _ => law.refl _))
    (fun n ih => law.trans (coeff_add lawR _ _ k) (law.add_congr ih
      (law.trans (law.symm (smul_eqv lawR (m i n) (b n j) k))
        (coeff_smul lawR (m i n) (b n j) k)))) n

/-- The coefficients of a multiple of the identity matrix over the polynomials. -/
private theorem coeff_mul_identity (p : List A) (i j k : Nat) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul p (identity (polyRing r) i j)) k)
      (r.mul (coeff r.toCommSemiringOps p k) (identity r i j)) :=
  let lawP := polyRingLaws law
  have zero : r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero :=
    Nat.casesOn (motive := fun k => r.eqv (coeff r.toCommSemiringOps (polyRing r).zero k) r.zero) k
      (law.refl _) (fun _ => law.refl _)
  law.trans (lawP.symm (pick_eq_mul lawP p i j) k)
    (law.trans (law.symm (rel_of_eq law
        (pick_map (fun q => coeff r.toCommSemiringOps q k) p (polyRing r).zero i j)))
      (law.trans (pick_congr (law.refl _) zero i j)
        (pick_eq_mul law (coeff r.toCommSemiringOps p k) i j)))

/-- Finitely many polynomials have only zero coefficients from some degree on. -/
private theorem exists_degree_bound (n : Nat) (b : Nat → List A) :
    Exists fun N => ∀ i, Nat.lt i n → ∀ k, Nat.le N k →
      r.eqv (coeff r.toCommSemiringOps (b i) k) r.zero :=
  Nat.rec (motive := fun n => Exists fun N => ∀ i, Nat.lt i n → ∀ k, Nat.le N k →
      r.eqv (coeff r.toCommSemiringOps (b i) k) r.zero)
    ⟨Nat.zero, fun _ hi => False.elim (Nat.not_succ_le_zero _ hi)⟩
    (fun n ⟨N, h⟩ => ⟨Nat.max N (b n).length, fun i hi k hk =>
      (Nat.lt_or_ge i n).elim (fun l => h i l k (Nat.le_trans (Nat.le_max_left _ _) hk))
        (fun g => Eq.subst (motive := fun t => r.eqv (coeff r.toCommSemiringOps (b t) k) r.zero)
          (Nat.le_antisymm g (Nat.le_of_lt_succ hi))
          (CoeffList.coeff_eq_zero_of_length_le law.toCommSemiringLaws (b n) k
            (Nat.le_trans (Nat.le_max_right _ _) hk)))⟩) n

/-- **The theorem of Cayley and Hamilton.** Over every commutative ring a square matrix is a root of
its characteristic polynomial: with the coefficients `c 0, …, c n` of the characteristic polynomial
of a matrix `m` of size `n`, the matrix `c 0 * 1 + c 1 * m + … + c n * m ^ n` is zero. -/
theorem cayley_hamilton (n : Nat) (m : Nat → Nat → A) {i l : Nat} (hi : Nat.lt i n)
    (hl : Nat.lt l n) :
    r.eqv (r.toCommSemiringOps.sum (fun k => r.mul
      (coeff r.toCommSemiringOps (charpoly r n m) k) (matrixPower r n m k i l)) n.succ) r.zero :=
  let R := r.toCommSemiringOps
  have lawR : R.Laws := law.toCommSemiringLaws
  let P := polyRing r
  let lawP : P.Laws := polyRingLaws law
  let c := fun i j => C (m i j)
  let M := shifted P (X R) c
  let adj := adjugate P n M
  let b := fun k j l => coeff R (adj j l) k
  let p := fun k => coeff R (charpoly r n m) k
  let power := matrixPower r n m
  let times := RangeMatrix.product r n
  let term := fun k => r.mul (p k) (power k i l)
  have entries : ∀ j, Nat.lt j n → P.eqv
      (P.sub (P.mul (X R) (adj j l)) (RangeMatrix.product P n c adj j l))
      (P.mul (charpoly r n m) (identity P j l)) := fun _ hj =>
    lawP.trans (lawP.symm (shifted_product lawP n (X R) c adj hj l))
      (product_adjugate lawP n M hj hl)
  have at_zero : ∀ j, Nat.lt j n → r.eqv (r.mul (p Nat.zero) (identity r j l))
      (r.neg (times m (b Nat.zero) j l)) := fun j hj =>
    law.trans (law.symm (coeff_mul_identity law (charpoly r n m) j l Nat.zero))
      (law.trans (law.symm (entries j hj Nat.zero))
        (law.trans (coeff_sub law (P.mul (X R) (adj j l)) _ Nat.zero)
          (law.trans (law.sub_congr (coeff_X_mul_zero law (adj j l))
              (coeff_product_C law n m adj j l Nat.zero)) (law.zero_add _))))
  have at_succ : ∀ k j, Nat.lt j n → r.eqv (r.mul (p k.succ) (identity r j l))
      (r.sub (b k j l) (times m (b k.succ) j l)) := fun k j hj =>
    law.trans (law.symm (coeff_mul_identity law (charpoly r n m) j l k.succ))
      (law.trans (law.symm (entries j hj k.succ))
        (law.trans (coeff_sub law (P.mul (X R) (adj j l)) _ k.succ)
          (law.sub_congr (coeff_X_mul_succ law (adj j l) k)
            (coeff_product_C law n m adj j l k.succ))))
  have spread : ∀ k,
      r.eqv (term k) (times (power k) (fun j l => r.mul (p k) (identity r j l)) i l) :=
    fun k => law.symm (law.trans (RangeRing.sum_congr r law _
        (fun j => r.mul (p k) (r.mul (power k i j) (identity r j l))) (fun j =>
          Polynomial.prove r law
            (.cons (p k) (.cons (power k i j) (.cons (identity r j l) (.nil r))))
            ((x 1).mul ((x 0).mul (x 2))) ((x 0).mul ((x 1).mul (x 2))) rfl) n)
      (law.trans (RangeBilinear.sum_mul_left r law (p k) _ n)
        (law.mul_congr (law.refl (p k)) (product_identity law n (power k) i hl))))
  have partials : ∀ N, r.eqv (R.sum term N.succ)
      (r.neg (times (power N.succ) (b N) i l)) := fun N =>
    Nat.rec (motive := fun N => r.eqv (R.sum term N.succ)
        (r.neg (times (power N.succ) (b N) i l)))
      (law.trans (law.zero_add _) (law.trans (at_zero i hi) (law.neg_congr (law.symm
        (lawR.sum_congr n (fun j _ => law.mul_congr (identity_product law n m hi j)
          (law.refl (b Nat.zero j l))))))))
      (fun N ih =>
        let T := times (power N.succ) (b N) i l
        let S := times (power N.succ.succ) (b N.succ) i l
        have next : r.eqv (term N.succ) (r.sub T S) :=
          law.trans (spread N.succ) (law.trans (lawR.sum_congr n (fun j hj =>
              law.trans (law.mul_congr (law.refl (power N.succ i j)) (at_succ N j hj))
                (Polynomial.prove r law (.cons (power N.succ i j) (.cons (b N j l)
                    (.cons (times m (b N.succ) j l) (.nil r)))) ((x 0).mul ((x 1).sub (x 2)))
                  (((x 0).mul (x 1)).sub ((x 0).mul (x 2))) rfl)))
            (law.trans (RangeRing.sum_sub r law _ _ n) (law.sub_congr (law.refl T)
              (law.symm (RangeMatrix.product_assoc r law n (power N.succ) m (b N.succ) i l)))))
        law.trans (law.add_congr ih next)
          (Polynomial.prove r law (.cons T (.cons S (.nil r)))
            ((x 0).neg.add ((x 0).sub (x 1))) (x 1).neg rfl)) N
  (exists_degree_bound law n (fun j => adj j l)).elim (fun N h =>
    have vanish : r.eqv (R.sum term (n.succ.add N)) r.zero :=
      law.trans (Eq.subst (motive := fun t => r.eqv (R.sum term t)
          (r.neg (times (power (n.add N).succ) (b (n.add N)) i l))) (Nat.succ_add n N).symm
          (partials (n.add N)))
        (law.trans (law.neg_congr (lawR.sum_eq_zero n (fun j hj => law.trans
          (law.mul_congr (law.refl _) (h j hj (n.add N) (Nat.le_add_left N n)))
          (law.mul_zero _)))) law.neg_zero)
    law.trans (law.symm (lawR.sum_add_of_zero n.succ (fun _ hk =>
      law.trans (law.mul_congr (coeff_charpoly_of_lt law hk m) (law.refl _))
        (law.zero_mul _)) N)) vanish)

end Omega.Determinant
