/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Eigenvalues
public import OmegaMath.Arithmetic.RootIsolation.RealFactorization

/-!
Omega original.

Trace and determinant as sum and product of the eigenvalues. If the multiplicities of the computed
real roots of the characteristic polynomial of a rational matrix of size `n` add up to `n`, all
eigenvalues are real. Then the trace is the sum of the computed eigenvalues, each times its
multiplicity, and the determinant is their product with repetitions. Both equalities hold between
real numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open FiniteRatio (Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal)
open RatioPolynomial (ratios ratiosLaws fieldTest degree total multiplicity realRoots
  rootsWithMultiplicity repeatedRoots)
open CoeffList (coeff)
open Determinant (charpoly det)

/-- The characteristic polynomial of a matrix of size `n` has the degree `n`. -/
theorem degree_charpoly (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Eq (degree (charpoly rationalRing n m)) n :=
  congrArg Nat.pred (CoeffList.size_eq_succ ratiosLaws fieldTest
    (fun h => rationalFieldLaws.one_ne_zero (equivalent_trans (equivalent_symm
      (Determinant.coeff_charpoly_size rationalRingLaws n m)) h))
    (fun _ l => Determinant.coeff_charpoly_of_lt rationalRingLaws l m))

private theorem div_lead (n : Nat) (m : Nat → Nat → FiniteRatio) (x : FiniteRatio) :
    Equivalent (x.mul (coeff ratios (charpoly rationalRing n m) n).inv) x :=
  equivalent_trans (rationalRingLaws.mul_congr (equivalent_refl x) (equivalent_trans
    (FiniteRatio.inv_congr (Determinant.coeff_charpoly_size rationalRingLaws n m))
    (equivalent_refl one))) (rationalRingLaws.mul_one x)

/-- **Trace and eigenvalues.** If the multiplicities of the computed real eigenvalues of a rational
matrix add up to its size, the sum of these eigenvalues, each times its multiplicity, is the
trace. -/
theorem weightedSum_eigenvalues (n : Nat) (m : Nat → Nat → FiniteRatio)
    (all : Eq (total (multiplicity (charpoly rationalRing n.succ m))
      (realRoots (charpoly rationalRing n.succ m) (charpoly_ne_zero n.succ m))) n.succ) :
    Equal (CoeffList.weightedSum ring
        (rootsWithMultiplicity (charpoly rationalRing n.succ m) (charpoly_ne_zero n.succ m)))
      (ofRatio (RangeMatrix.trace rationalRing n.succ m)) :=
  ringLaws.trans (RatioPolynomial.weightedSum_realRoots (charpoly_ne_zero n.succ m)
      (all.trans (degree_charpoly n.succ m).symm) (degree_charpoly n.succ m))
    (ofRatio_isHom.congr (equivalent_trans (rationalRingLaws.neg_congr
      (equivalent_trans (div_lead n.succ m _)
        (Determinant.coeff_charpoly_trace rationalRingLaws n m))) (rationalRingLaws.neg_neg _)))

/-- **Determinant and eigenvalues.** If the multiplicities of the computed real eigenvalues of a
rational matrix add up to its size, the product of these eigenvalues, repeated by their
multiplicities, is the determinant. -/
theorem memberProduct_eigenvalues (n : Nat) (m : Nat → Nat → FiniteRatio)
    (all : Eq (total (multiplicity (charpoly rationalRing n m))
      (realRoots (charpoly rationalRing n m) (charpoly_ne_zero n m))) n) :
    Equal (CoeffList.memberProduct ring
        (repeatedRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)))
      (ofRatio (det rationalRing n m)) :=
  let p := charpoly rationalRing n m
  let sign := ratios.pow one.neg n
  have d := degree_charpoly n m
  ringLaws.trans (Eq.subst (motive := fun k => Equal (CoeffList.memberProduct ring
        (repeatedRoots p (charpoly_ne_zero n m)))
      (ofRatio ((ratios.pow one.neg k).mul
        ((coeff ratios p Nat.zero).mul (coeff ratios p k).inv)))) d
      (RatioPolynomial.memberProduct_repeatedRoots (charpoly_ne_zero n m) (all.trans d.symm)))
    (ofRatio_isHom.congr (equivalent_trans (rationalRingLaws.mul_congr (equivalent_refl sign)
        (equivalent_trans (div_lead n m _) (Determinant.coeff_charpoly_zero rationalRingLaws n m)))
      (equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc sign sign _))
        (equivalent_trans (rationalRingLaws.mul_congr
          (CoeffList.sign_mul_sign rationalRingLaws n) (equivalent_refl _))
          (rationalRingLaws.one_mul _)))))

end Omega.RationalMatrix
