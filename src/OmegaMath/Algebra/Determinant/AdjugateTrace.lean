/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.CharacteristicPolynomial

/-!
Omega original.

The sum of the diagonal entries of the adjugate of `X 1 - m`. It is the coefficient of `Y` in the
value of the characteristic polynomial of `m` at `Y + X`. So it depends only on the characteristic
polynomial.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables prove e0 e1 e2)
open CoeffList (C X Same aeval polyRing polyRingLaws coeff C_isRingHom aeval_isRingHom)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The value of a polynomial `p (X)` at the sum of `X` and a second variable `Y`, a polynomial in
`Y` with polynomials in `X` as coefficients. -/
def shiftedArgument (p : List A) : List (List A) :=
  let P := polyRing r
  aeval (polyRing P).toCommSemiringOps (fun a => C (C a)) p
    ((polyRing P).add (X P.toCommSemiringOps) (C (X r.toCommSemiringOps)))

variable {r} (law : r.Laws)
include law

/-- With exactly one unit row, the sum runs over the place of this row. -/
theorem unitRowSum_one (n a : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A) :
    r.eqv (unitRowSum r n a Nat.zero.succ m g) (sumFrom r n a
      (fun i => g (rowsFrom n a (replaceRow i (identity r i) m)))) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A),
      r.eqv (unitRowSum r n a Nat.zero.succ m g) (sumFrom r n a
        (fun i => g (rowsFrom n a (replaceRow i (identity r i) m)))))
    (fun _ _ => law.refl _)
    (fun n ih a g => law.add_congr
      (law.trans (unitRowSum_zero law n a.succ m (fun l => g (.cons (identity r a) l)))
        (rel_of_eq law (congrArg g (rowsFrom_replace_head n a (identity r a) m).symm)))
      (law.trans (ih a.succ (fun l => g (.cons (m a) l)))
        (sumFrom_congr law n a.succ _ _ (fun i hi _ => rel_of_eq law (congrArg g
          (rowsFrom_replace_tail n a i hi (identity r i) m).symm))))) n a g

/-- Equal polynomials have equal values at the sum of two variables. -/
theorem shiftedArgument_congr {p q : List A} (h : Same r.toCommSemiringOps p q) :
    (polyRing (polyRing r)).eqv (shiftedArgument r p) (shiftedArgument r q) :=
  let lawP := polyRingLaws law
  let lawQ := polyRingLaws lawP
  have hom := (C_isRingHom law).comp (C_isRingHom lawP) lawQ.toCommSemiringLaws
  (aeval_isRingHom law lawQ hom _).congr h

/-- The sum of the diagonal entries of the adjugate of `X 1 - m` is the coefficient of `Y` in the
value of the characteristic polynomial of `m` at `Y + X`. -/
theorem sum_adjugate_shifted (n : Nat) (m : Nat → Nat → A) :
    (polyRing r).eqv
      (sumFrom (polyRing r) n Nat.zero (fun i => adjugate (polyRing r) n
        (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j))) i i))
      (coeff (polyRing r).toCommSemiringOps (shiftedArgument r (charpoly r n m)) Nat.zero.succ) :=
  let P := polyRing r
  let Q := polyRing P
  let lawP : P.Laws := polyRingLaws law
  let lawQ : Q.Laws := polyRingLaws lawP
  let x : List A := X r.toCommSemiringOps
  let y : List (List A) := X P.toCommSemiringOps
  let M := shifted P x (fun i j => C (m i j))
  have hC : P.toCommSemiringOps.IsHom Q.toCommSemiringOps C := C_isRingHom lawP
  have hom := (C_isRingHom law).comp hC lawQ.toCommSemiringLaws
  have entry : ∀ i j, Q.eqv (shifted Q (Q.add y (C x)) (fun i j => C (C (m i j))) i j)
      (Q.add (pick y Q.zero i j) (C (M i j))) := fun i j =>
    let I := identity Q i j
    have moved : Q.eqv (C (pick x P.zero i j)) (Q.mul (C x) I) :=
      lawQ.trans (rel_of_eq lawQ (pick_map C x P.zero i j).symm)
        (lawQ.trans (pick_congr (lawQ.refl _) hC.map_zero i j) (pick_eq_mul lawQ (C x) i j))
    have left : Q.eqv (C (M i j)) (Q.sub (Q.mul (C x) I) (C (C (m i j)))) :=
      lawQ.trans (hC.map_sub lawP lawQ (pick x P.zero i j) (C (m i j)))
        (lawQ.sub_congr moved (lawQ.refl _))
    lawQ.trans (lawQ.sub_congr (pick_eq_mul lawQ (Q.add y (C x)) i j) (lawQ.refl _))
      (lawQ.trans (prove Q lawQ (.cons y (.cons (C x) (.cons I (.cons (C (C (m i j))) (.nil Q)))))
          (((e0.add e1).mul e2).sub Polynomial.e3)
          ((e0.mul e2).add ((e1.mul e2).sub Polynomial.e3)) rfl)
        (lawQ.symm (lawQ.add_congr (pick_eq_mul lawQ y i j) left)))
  have value : Q.eqv (shiftedArgument r (charpoly r n m))
      (det Q n (fun i j => Q.add (pick y Q.zero i j) (C (M i j)))) :=
    lawQ.trans (aeval_charpoly law lawQ hom n m (Q.add y (C x)))
      (det_congr lawQ n (fun i j _ _ => entry i j))
  lawP.symm (lawP.trans (value Nat.zero.succ)
    (lawP.trans (coeff_form_X_add lawP M n Nat.zero Nat.zero.succ (minor_form Q lawQ n Nat.zero)
        (fun q => lawQ.symm (map_minor (s := Q) hC lawP lawQ n Nat.zero q)))
      (unitRowSum_one lawP n Nat.zero M (minor P n Nat.zero))))

/-- If two matrices of the same size have the same characteristic polynomial, then the adjugates of
`X 1 - m` have the same sum of the diagonal entries. -/
theorem sum_adjugate_shifted_congr (n : Nat) {m m' : Nat → Nat → A}
    (h : Same r.toCommSemiringOps (charpoly r n m) (charpoly r n m')) : (polyRing r).eqv
      (sumFrom (polyRing r) n Nat.zero (fun i => adjugate (polyRing r) n
        (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m i j))) i i))
      (sumFrom (polyRing r) n Nat.zero (fun i => adjugate (polyRing r) n
        (shifted (polyRing r) (X r.toCommSemiringOps) (fun i j => C (m' i j))) i i)) :=
  let lawP := polyRingLaws law
  lawP.trans (sum_adjugate_shifted law n m) (lawP.trans
    (shiftedArgument_congr law h Nat.zero.succ) (lawP.symm (sum_adjugate_shifted law n m')))

end Omega.Determinant
