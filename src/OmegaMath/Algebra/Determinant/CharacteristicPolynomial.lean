/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Derivative
public import OmegaMath.Algebra.Determinant.Homomorphism
public import OmegaMath.Algebra.Determinant.Transpose
public import OmegaMath.Algebra.Determinant.UnitRows

/-!
Omega original.

The characteristic polynomial of a square matrix of any size over any commutative ring: the
determinant of `X 1 - m` over the ring of polynomials. Its value at a point is the determinant of
`x 1 - m`. The coefficient of degree `k` is, up to the sign `(-1) ^ (n - k)`, the sum of the
principal minors of size `n - k`, written as determinants of size `n` with `k` rows of the identity
matrix. So the polynomial has the leading coefficient one in degree `n`, the coefficient of degree
`n - 1` is minus the trace, and the constant coefficient is the determinant with the sign
`(-1) ^ n`.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Polynomial (Expr Variables)
open CoeffList (C X Same aeval eval polyRing polyRingLaws coeff C_isRingHom aeval_isRingHom
  aeval_C aeval_X)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The matrix `y 1 - m`. -/
def shifted (y : A) (m : Nat → Nat → A) (i j : Nat) : A := r.sub (pick y r.zero i j) (m i j)

/-- The characteristic polynomial of the matrix `m` of size `n`, constant coefficient first: the
determinant of `X 1 - m` over the ring of polynomials. -/
def charpoly (n : Nat) (m : Nat → Nat → A) : List A :=
  det (polyRing r) n (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j)))

/-- The sum over all choices of `k` of the `n` indices of the determinant of size `n` of the matrix
`m` with the chosen rows replaced by the rows of the identity matrix with the same indices. These
determinants are the principal minors of size `n - k`, written as determinants with identity rows.
`principalMinorSum_eq_removedSum` in `PrincipalMinor` identifies them with the determinants of the
matrices that remain when the chosen rows and columns are removed. -/
def principalMinorSum (n k : Nat) (m : Nat → Nat → A) : A :=
  unitRowSum r n Nat.zero k m (minor r n Nat.zero)

variable {r} (law : r.Laws)
include law

/-- The characteristic polynomial depends only on the entries with both indices below the size. -/
theorem charpoly_congr (n : Nat) {m m' : Nat → Nat → A}
    (same : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (m i j) (m' i j)) :
    Same r.toCommSemiringOps (charpoly r n m) (charpoly r n m') :=
  let lawP := polyRingLaws law
  det_congr lawP n (fun i j hi hj => lawP.sub_congr (lawP.refl _)
    ((C_isRingHom law).congr (same i j hi hj)))

/-! ### Values -/

/-- Let a homomorphism map the entries of `m` into another commutative ring. The value of the
characteristic polynomial of `m` at an element `y` of this ring is the determinant of `y 1 - m`. -/
theorem aeval_charpoly {B : Type} {relation' : B → B → Prop} {s : CommRingOps B relation'}
    {f : A → B} (lawS : s.Laws) (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) (n : Nat)
    (m : Nat → Nat → A) (y : B) :
    s.eqv (aeval s.toCommSemiringOps f (charpoly r n m) y)
      (det s n (shifted s y (fun i j => f (m i j)))) :=
  let semiS := lawS.toCommSemiringLaws
  let e := fun p => aeval s.toCommSemiringOps f p y
  have he := aeval_isRingHom law lawS hf y
  lawS.trans (map_det (r := polyRing r) he (polyRingLaws law) lawS n _)
    (det_congr lawS n (fun i j _ _ => lawS.trans
      (he.map_sub (r := polyRing r) (polyRingLaws law) lawS _ _)
      (lawS.sub_congr
        (lawS.trans (rel_of_eq lawS (pick_map e (X r.toCommSemiringOps) (polyRing r).zero i j).symm)
          (pick_congr (aeval_X semiS hf y) (lawS.trans (aeval_C semiS r.zero y) hf.map_zero) i j))
        (aeval_C semiS (m i j) y))))

/-- The value of the characteristic polynomial at `y` is the determinant of `y 1 - m`. -/
theorem eval_charpoly (n : Nat) (m : Nat → Nat → A) (y : A) :
    r.eqv (eval r.toCommSemiringOps (charpoly r n m) y) (det r n (shifted r y m)) :=
  aeval_charpoly law law (r.toCommSemiringOps.isHom_id law.toCommSemiringLaws) n m y

/-! ### Coefficients -/

/-- The coefficient of degree `k` of the characteristic polynomial of a matrix of size `l + k` is
the sum of the principal minors of size `l` with the sign `(-1) ^ l`. -/
theorem coeff_charpoly (l k : Nat) (m : Nat → Nat → A) :
    r.eqv (coeff r.toCommSemiringOps (charpoly r (l.add k) m) k)
      (r.mul (r.toCommSemiringOps.pow (r.neg r.one) l) (principalMinorSum r (l.add k) k m)) :=
  let n := l.add k
  let lawP := polyRingLaws law
  let m' := fun i j => r.mul (r.neg r.one) (m i j)
  have negative : ∀ i j, r.eqv (r.neg (m i j)) (m' i j) := fun i j =>
    Polynomial.prove r law (.cons (m i j) (.nil r)) (x 0).neg (Expr.one.neg.mul (x 0)) rfl
  law.trans (det_congr lawP n (m' := fun i j => (polyRing r).add
      (pick (X r.toCommSemiringOps) (polyRing r).zero i j) (C (m' i j))) (fun i j _ _ =>
        lawP.add_congr (lawP.refl _) ((C_isRingHom law).congr (negative i j))) k)
    (law.trans (coeff_form_X_add law m' n Nat.zero k (minor_form (polyRing r) lawP n Nat.zero)
        (fun q => lawP.symm (map_minor (s := polyRing r) (C_isRingHom law) law lawP n Nat.zero q)))
      (unitRowSum_mul law l k Nat.zero (r.neg r.one) m (minor_form r law n Nat.zero)))

/-- Above the size of the matrix the characteristic polynomial has only zero coefficients. -/
theorem coeff_charpoly_of_lt {n k : Nat} (h : Nat.lt n k) (m : Nat → Nat → A) :
    r.eqv (coeff r.toCommSemiringOps (charpoly r n m) k) r.zero :=
  let lawP := polyRingLaws law
  law.trans (coeff_form_X_add law (fun i j => r.neg (m i j)) n Nat.zero k
      (minor_form (polyRing r) lawP n Nat.zero)
      (fun q => lawP.symm (map_minor (s := polyRing r) (C_isRingHom law) law lawP n Nat.zero q)))
    (unitRowSum_of_lt law n Nat.zero k h _ _)

/-- The characteristic polynomial of a matrix of size `n` is monic of degree `n`: its coefficient of
degree `n` is one. -/
theorem coeff_charpoly_size (n : Nat) (m : Nat → Nat → A) :
    r.eqv (coeff r.toCommSemiringOps (charpoly r n m) n) r.one :=
  let lawP := polyRingLaws law
  law.trans (coeff_form_X_add law (fun i j => r.neg (m i j)) n Nat.zero n
      (minor_form (polyRing r) lawP n Nat.zero)
      (fun q => lawP.symm (map_minor (s := polyRing r) (C_isRingHom law) law lawP n Nat.zero q)))
    (law.trans (unitRowSum_all law n Nat.zero _ _) (det_identity law n))

/-- The coefficient below the leading one is minus the trace. -/
theorem coeff_charpoly_trace (n : Nat) (m : Nat → Nat → A) :
    r.eqv (coeff r.toCommSemiringOps (charpoly r n.succ m) n)
      (r.neg (RangeMatrix.trace r n.succ m)) :=
  let size := Nat.zero.succ.add n
  have e : Eq size n.succ := (Nat.succ_add Nat.zero n).trans (congrArg Nat.succ (Nat.zero_add n))
  have sum : r.eqv (principalMinorSum r n.succ n m) (RangeMatrix.trace r n.succ m) :=
    law.trans (unitRowSum_all_but_one law n Nat.zero m (minor r n.succ Nat.zero))
      (law.trans (sumFrom_congr law n.succ Nat.zero _ (fun i => m i i) (fun i _ hi =>
          det_replaceRow_identity law n.succ i (Nat.lt_of_lt_of_eq hi (Nat.zero_add _)) (m i)))
        (sumFrom_eq_sumRange law n.succ (fun i => m i i)))
  law.trans (Eq.subst (motive := fun t => r.eqv (coeff r.toCommSemiringOps (charpoly r t m) n)
      (r.mul (r.toCommSemiringOps.pow (r.neg r.one) Nat.zero.succ) (principalMinorSum r t n m))) e
      (coeff_charpoly law Nat.zero.succ n m))
    (law.trans (law.mul_congr (law.refl _) sum)
      (Polynomial.prove r law (.cons (RangeMatrix.trace r n.succ m) (.nil r))
        ((Expr.one.neg.mul .one).mul (x 0)) (x 0).neg rfl))

/-- The constant coefficient is the determinant with the sign `(-1) ^ n`. -/
theorem coeff_charpoly_zero (n : Nat) (m : Nat → Nat → A) :
    r.eqv (coeff r.toCommSemiringOps (charpoly r n m) Nat.zero)
      (r.mul (r.toCommSemiringOps.pow (r.neg r.one) n) (det r n m)) :=
  law.trans (coeff_charpoly law n Nat.zero m) (law.mul_congr (law.refl _)
    (unitRowSum_zero law n Nat.zero m (minor r n Nat.zero)))

/-! ### The transpose -/

/-- A matrix and its transpose have the same characteristic polynomial. -/
theorem charpoly_transpose (n : Nat) (m : Nat → Nat → A) :
    Same r.toCommSemiringOps (charpoly r n (fun i j => m j i)) (charpoly r n m) :=
  let lawP := polyRingLaws law
  lawP.trans (det_congr lawP n (fun i j _ _ => lawP.sub_congr
      (rel_of_eq lawP (pick_comm _ _ i j)) (lawP.refl (C (m j i)))))
    (det_transpose lawP n
      (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j))))

end Omega.Determinant
