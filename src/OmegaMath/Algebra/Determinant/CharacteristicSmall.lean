/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.CharacteristicPolynomial
public import OmegaMath.Algebra.Determinant.SmallSizes
public import OmegaMath.Matrix.RationalMat2
public import OmegaMath.Matrix.RationalMat3

/-!
Omega original.

The characteristic polynomials of matrices of the sizes two and three by explicit formulas over
every commutative ring, and their agreement with the definitions for rational matrices of these
sizes.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Polynomial (Expr Variables exprRing)
open CoeffList (Same coeff)

section Ring

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- The sum of the three principal minors of size two of a matrix of size three. -/
def minorsThree (r : CommRingOps A relation) (m : Nat → Nat → A) : A :=
  r.add (r.add (formulaTwo r (m 0 0) (m 0 1) (m 1 0) (m 1 1))
    (formulaTwo r (m 0 0) (m 0 2) (m 2 0) (m 2 2))) (formulaTwo r (m 1 1) (m 1 2) (m 2 1) (m 2 2))

variable (law : r.Laws)
include law

/-- The characteristic polynomial of a matrix of size two is `X² - t X + d` with the trace `t` and
the determinant `d`. -/
theorem charpoly_two (m : Nat → Nat → A) :
    Same r.toCommSemiringOps (charpoly r 2 m) (.cons (formulaTwo r (m 0 0) (m 0 1) (m 1 0) (m 1 1))
      (.cons (r.neg (r.add (m 0 0) (m 1 1))) (.cons r.one .nil))) := fun k =>
  let v := fun i j : Nat => Expr.var (Nat.add (Nat.mul 2 i) j)
  let vars : Variables A :=
    .cons (m 0 0) (.cons (m 0 1) (.cons (m 1 0) (.cons (m 1 1) (.nil r))))
  let p := charpoly exprRing 2 v
  let E := fun k => coeff exprRing.toCommSemiringOps p k
  Nat.casesOn (motive := fun k => r.eqv (coeff r.toCommSemiringOps (charpoly r 2 m) k)
      (coeff r.toCommSemiringOps _ k)) k
    (Polynomial.prove r law vars (E 0) (formulaTwo exprRing (v 0 0) (v 0 1) (v 1 0) (v 1 1)) rfl)
    (fun k => Nat.casesOn (motive := fun k =>
        r.eqv (coeff r.toCommSemiringOps (charpoly r 2 m) k.succ)
          (coeff r.toCommSemiringOps _ k.succ)) k
      (Polynomial.prove r law vars (E 1) ((v 0 0).add (v 1 1)).neg rfl)
      (fun k => Nat.casesOn (motive := fun k =>
          r.eqv (coeff r.toCommSemiringOps (charpoly r 2 m) k.succ.succ)
            (coeff r.toCommSemiringOps _ k.succ.succ)) k
        (coeff_charpoly_size law 2 m)
        (fun k => coeff_charpoly_of_lt law
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))) m)))

/-- The characteristic polynomial of a matrix of size three is `X³ - t X² + e X - d` with the trace
`t`, the sum `e` of the principal minors of size two and the determinant `d`. -/
theorem charpoly_three (m : Nat → Nat → A) :
    Same r.toCommSemiringOps (charpoly r 3 m)
      (.cons (r.neg (formulaThree r (m 0 0) (m 0 1) (m 0 2) (m 1 0) (m 1 1) (m 1 2) (m 2 0)
          (m 2 1) (m 2 2)))
        (.cons (minorsThree r m)
          (.cons (r.neg (r.add (r.add (m 0 0) (m 1 1)) (m 2 2))) (.cons r.one .nil)))) := fun k =>
  let v := fun i j : Nat => Expr.var (Nat.add (Nat.mul 3 i) j)
  let vars : Variables A := .cons (m 0 0) (.cons (m 0 1) (.cons (m 0 2) (.cons (m 1 0)
    (.cons (m 1 1) (.cons (m 1 2) (.cons (m 2 0) (.cons (m 2 1) (.cons (m 2 2) (.nil r)))))))))
  let p := charpoly exprRing 3 v
  let E := fun k => coeff exprRing.toCommSemiringOps p k
  Nat.casesOn (motive := fun k => r.eqv (coeff r.toCommSemiringOps (charpoly r 3 m) k)
      (coeff r.toCommSemiringOps _ k)) k
    (Polynomial.prove r law vars (E 0) (formulaThree exprRing (v 0 0) (v 0 1) (v 0 2) (v 1 0)
      (v 1 1) (v 1 2) (v 2 0) (v 2 1) (v 2 2)).neg rfl)
    (fun k => Nat.casesOn (motive := fun k =>
        r.eqv (coeff r.toCommSemiringOps (charpoly r 3 m) k.succ)
          (coeff r.toCommSemiringOps _ k.succ)) k
      (Polynomial.prove r law vars (E 1) (minorsThree exprRing v) rfl)
      (fun k => Nat.casesOn (motive := fun k =>
          r.eqv (coeff r.toCommSemiringOps (charpoly r 3 m) k.succ.succ)
            (coeff r.toCommSemiringOps _ k.succ.succ)) k
        (Polynomial.prove r law vars (E 2) (((v 0 0).add (v 1 1)).add (v 2 2)).neg rfl)
        (fun k => Nat.casesOn (motive := fun k =>
            r.eqv (coeff r.toCommSemiringOps (charpoly r 3 m) k.succ.succ.succ)
              (coeff r.toCommSemiringOps _ k.succ.succ.succ)) k
          (coeff_charpoly_size law 3 m)
          (fun k => coeff_charpoly_of_lt law (Nat.succ_le_succ (Nat.succ_le_succ
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))) m))))

end Ring

/-- The entries of a rational matrix of size two by row and column. -/
def rationalMat2Entries (M : RationalMat2) : Nat → Nat → FiniteRatio :=
  ofRows FiniteRatio.zero (.cons (.cons M.a (.cons M.b .nil)) (.cons (.cons M.c (.cons M.d .nil))
    .nil))

/-- The entries of a rational matrix of size three by row and column. -/
def rationalMat3Entries (M : RationalMat3) : Nat → Nat → FiniteRatio :=
  ofRows FiniteRatio.zero (.cons (.cons M.a (.cons M.b (.cons M.c .nil)))
    (.cons (.cons M.d (.cons M.e (.cons M.f .nil))) (.cons (.cons M.g (.cons M.h (.cons M.i .nil)))
      .nil)))

/-- For a rational matrix of size two the characteristic polynomial of general size has the
coefficients of the quadratic polynomial defined from the trace and the determinant. -/
theorem charpoly_rationalMat2 (M : RationalMat2) :
    Same rationalRing.toCommSemiringOps (charpoly rationalRing 2 (rationalMat2Entries M))
      M.characteristic :=
  charpoly_two rationalRingLaws (rationalMat2Entries M)

/-- For a rational matrix of size three the characteristic polynomial of general size has the
coefficients of the cubic polynomial defined from the trace, the principal minors and the
determinant. -/
theorem charpoly_rationalMat3 (M : RationalMat3) :
    Same rationalRing.toCommSemiringOps (charpoly rationalRing 3 (rationalMat3Entries M))
      M.characteristic :=
  charpoly_three rationalRingLaws (rationalMat3Entries M)

end Omega.Determinant
