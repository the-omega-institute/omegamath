/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Matrix.Diagonal
public import OmegaMath.Arithmetic.RootIsolation.EigenvalueSum
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.MinimalPolynomial
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Splitting

/-!
Omega original.

All eigenvalues of a symmetric rational matrix of any size are real. The computed multiplicities of
the real roots of its characteristic polynomial add up to the size, and the characteristic
polynomial is the product of the linear factors of these roots. For every polynomial `p` the sum of
the values `p (c)` over the eigenvalues `c` is the trace of `p (m)`. In particular the sum of the
eigenvalues is the trace and the sum of their squares is the sum of the squares of the entries.

Instead of symmetry it is enough that the matrix becomes symmetric after its rows are multiplied by
positive numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (coeff memberSum memberProduct rootProduct X)
open FiniteRatio (Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws ofRatio_isHom Equal)
open RatioPolynomial (ratios polynomials degree total multiplicity realRoots repeatedRoots
  length_repeatedRoots toReal realValue realPolynomials realPolynomialsLaws)
open RangeMatrix (trace product matrixValue IsSymmetric SymmetricFor
  isSymmetric_iff_symmetricFor_one)
open Determinant (charpoly det matrixPower)

/-- The computed real eigenvalues of a rational matrix, in increasing order and each repeated by its
multiplicity as a root of the characteristic polynomial. -/
def eigenvalueList (n : Nat) (m : Nat → Nat → FiniteRatio) : List RealNumber :=
  repeatedRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)

/-- The length of the list is the sum of the multiplicities. -/
theorem length_eigenvalueList_eq_total (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Eq (eigenvalueList n m).length
      (total (multiplicity (charpoly rationalRing n m)) (eigenvalueIntervals n m)) :=
  length_repeatedRoots (charpoly_ne_zero n m)

/-! ### Matrices with real eigenvalues only -/

section

variable {n : Nat} {m : Nat → Nat → FiniteRatio} (all : Eq (eigenvalueList n m).length n)
include all

private theorem total_eq_degree : Eq (total (multiplicity (charpoly rationalRing n m))
    (realRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)))
      (degree (charpoly rationalRing n m)) :=
  (length_eigenvalueList_eq_total n m).symm.trans (all.trans (degree_charpoly n m).symm)

/-- If the list of the real eigenvalues is as long as the size of the matrix, then the
characteristic polynomial is the product of the factors `X - c` for the members `c` of the list. -/
theorem charpoly_eqv_rootProduct : realPolynomials.eqv (toReal (charpoly rationalRing n m))
    (rootProduct ring (eigenvalueList n m)) :=
  let χ := charpoly rationalRing n m
  let P := realPolynomialsLaws
  have lead : Equal (ofRatio (coeff ratios χ (degree χ))) ring.one :=
    Eq.subst (motive := fun d => Equal (ofRatio (coeff ratios χ d)) ring.one)
      (degree_charpoly n m).symm (ringLaws.trans
        (ofRatio_isHom.congr (Determinant.coeff_charpoly_size rationalRingLaws n m))
        ofRatio_isHom.map_one)
  P.trans (RatioPolynomial.eqv_rootProduct_repeatedRoots (charpoly_ne_zero n m)
      (total_eq_degree all))
    (P.trans (P.mul_congr ((CoeffList.C_isRingHom ringLaws).congr lead) (P.refl _))
      (P.one_mul _))

/-- **Polynomials of the eigenvalues.** If the list of the real eigenvalues is as long as the size
of the matrix, then for every polynomial `p` the sum of the values of `p` at the eigenvalues is the
trace of `p (m)`. -/
theorem memberSum_realValue_eigenvalueList (p : List FiniteRatio) :
    Equal (memberSum ring (List.map (realValue p) (eigenvalueList n m)))
      (ofRatio (traceValue n m p)) :=
  RangeMatrix.memberSum_values_eqv_trace rationalRingLaws ringLaws ofRatio_isHom m all
    (charpoly_eqv_rootProduct all) p

omit all in
private theorem memberSum_map_congr {f g : RealNumber → RealNumber}
    (h : ∀ x, Equal (f x) (g x)) (L : List RealNumber) :
    Equal (memberSum ring (List.map f L)) (memberSum ring (List.map g L)) :=
  List.rec (motive := fun L => Equal (memberSum ring (List.map f L))
      (memberSum ring (List.map g L))) (ringLaws.refl _)
    (fun x _ ih => ringLaws.add_congr (h x) ih) L

omit all in
private theorem realValue_X (x : RealNumber) :
    Equal (realValue (X ratios) x) x :=
  CoeffList.aeval_X ringLaws.toCommSemiringLaws ofRatio_isHom x

/-- **Power sums of the eigenvalues.** The sum of the powers with exponent `k` of the eigenvalues is
the trace of the power of the matrix. -/
theorem memberSum_pow_eigenvalueList (k : Nat) :
    Equal (memberSum ring (List.map (fun x => ring.toCommSemiringOps.pow x k) (eigenvalueList n m)))
      (ofRatio (trace rationalRing n (matrixPower rationalRing n m k))) :=
  let p := polynomials.toCommSemiringOps.pow (X ratios) k
  have value : ∀ x, Equal (ring.toCommSemiringOps.pow x k) (realValue p x) := fun x =>
    have hom := CoeffList.aeval_isRingHom rationalRingLaws ringLaws ofRatio_isHom x
    Nat.rec (motive := fun k => Equal (ring.toCommSemiringOps.pow x k)
        (realValue (polynomials.toCommSemiringOps.pow (X ratios) k) x))
      (ringLaws.symm hom.map_one)
      (fun k ih => ringLaws.symm (ringLaws.trans
        (hom.map_mul (X ratios) (polynomials.toCommSemiringOps.pow (X ratios) k))
        (ringLaws.mul_congr (realValue_X x) (ringLaws.symm ih)))) k
  ringLaws.trans (memberSum_map_congr value (eigenvalueList n m))
    (ringLaws.trans (memberSum_realValue_eigenvalueList all p)
      (ofRatio_isHom.congr (RangeMatrix.trace_congr_of_lt rationalRingLaws n
        (fun _ hi => RangeMatrix.matrixValue_pow_X rationalRingLaws n m k hi hi))))

/-- The sum of the eigenvalues is the trace. -/
theorem memberSum_eigenvalueList :
    Equal (memberSum ring (eigenvalueList n m)) (ofRatio (trace rationalRing n m)) :=
  have same : ∀ L : List RealNumber,
      Equal (memberSum ring L) (memberSum ring (List.map (realValue (X ratios)) L)) := fun L =>
    List.rec (motive := fun L => Equal (memberSum ring L)
        (memberSum ring (List.map (realValue (X ratios)) L))) (ringLaws.refl _)
      (fun x _ ih => ringLaws.add_congr (ringLaws.symm (realValue_X x)) ih) L
  ringLaws.trans (same (eigenvalueList n m))
    (ringLaws.trans (memberSum_realValue_eigenvalueList all (X ratios))
      (ofRatio_isHom.congr (RangeMatrix.trace_congr_of_lt rationalRingLaws n
        (fun i hi => RangeMatrix.matrixValue_X rationalRingLaws n m i hi))))

/-- The sum of the squares of the eigenvalues is the trace of the square of the matrix. -/
theorem memberSum_square_eigenvalueList :
    Equal (memberSum ring (List.map (fun x => ring.mul x x) (eigenvalueList n m)))
      (ofRatio (trace rationalRing n (product rationalRing n m m))) :=
  let p := polynomials.mul (X ratios) (X ratios)
  have value : ∀ x, Equal (ring.mul x x) (realValue p x) := fun x =>
    ringLaws.symm (ringLaws.trans
      ((CoeffList.aeval_isRingHom rationalRingLaws ringLaws ofRatio_isHom x).map_mul
        (X ratios) (X ratios)) (ringLaws.mul_congr (realValue_X x) (realValue_X x)))
  have entry := fun i {j} (hj : Nat.lt j n) =>
    RangeMatrix.matrixValue_X rationalRingLaws n m i hj
  ringLaws.trans (memberSum_map_congr value (eigenvalueList n m))
    (ringLaws.trans (memberSum_realValue_eigenvalueList all p)
      (ofRatio_isHom.congr (equivalent_trans (traceValue_mul n m (X ratios) (X ratios))
        (RangeMatrix.trace_congr_of_lt rationalRingLaws n (fun i hi =>
          RangeMatrix.product_congr_of_lt rationalRingLaws n (fun _ hk => entry i hk)
            (fun k _ => entry k hi))))))

/-- The product of the eigenvalues is the determinant. -/
theorem memberProduct_eigenvalueList :
    Equal (memberProduct ring (eigenvalueList n m)) (ofRatio (det rationalRing n m)) :=
  memberProduct_eigenvalues n m ((length_eigenvalueList_eq_total n m).symm.trans all)

end

/-! ### Symmetric matrices -/

/-- **Symmetric matrices have only real eigenvalues.** For a rational matrix of size `n` that is
symmetric for positive weights, the computed multiplicities of the real eigenvalues add up to
`n`. -/
theorem total_multiplicity_of_symmetricFor {n : Nat} {w : Nat → FiniteRatio}
    {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n w)
    (h : SymmetricFor rationalRing n w m) :
    Eq (total (multiplicity (charpoly rationalRing n m)) (eigenvalueIntervals n m)) n :=
  (RatioPolynomial.total_multiplicity_eq_degree_of_divides_pow (minimalPolynomial_ne_zero n m)
      (length_realRoots_minimalPolynomial pos h) (charpoly_ne_zero n m)
      (RangeMatrix.charpoly_divides_pow rationalRingLaws n m _
        (annihilates_minimalPolynomial pos h))).trans (degree_charpoly n m)

/-- A rational matrix of size `n` that is symmetric for positive weights has `n` real eigenvalues,
counted with multiplicity. -/
theorem length_eigenvalueList_of_symmetricFor {n : Nat} {w : Nat → FiniteRatio}
    {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n w)
    (h : SymmetricFor rationalRing n w m) : Eq (eigenvalueList n m).length n :=
  (length_eigenvalueList_eq_total n m).trans (total_multiplicity_of_symmetricFor pos h)

section

variable {n : Nat} {m : Nat → Nat → FiniteRatio} (h : IsSymmetric rationalRing n m)
include h

/-- **All eigenvalues of a symmetric rational matrix are real.** For a symmetric rational matrix of
any size `n` the computed multiplicities of the real eigenvalues add up to `n`. -/
theorem total_multiplicity_of_isSymmetric :
    Eq (total (multiplicity (charpoly rationalRing n m)) (eigenvalueIntervals n m)) n :=
  total_multiplicity_of_symmetricFor (positiveWeights_one n)
    ((isSymmetric_iff_symmetricFor_one rationalRingLaws n m).mp h)

/-- A symmetric rational matrix of size `n` has `n` real eigenvalues, counted with multiplicity. -/
theorem length_eigenvalueList_of_isSymmetric : Eq (eigenvalueList n m).length n :=
  (length_eigenvalueList_eq_total n m).trans (total_multiplicity_of_isSymmetric h)

/-- **Eigenvalues of a symmetric rational matrix.** The computed list has as many members as the
size. The characteristic polynomial is the product of the real linear factors of the members. The
sum of the members is the trace, the sum of their squares is the sum of the squares of the entries,
and their product is the determinant. -/
theorem eigenvalueList_spec_of_isSymmetric :
    let L := eigenvalueList n m
    And (Eq L.length n)
      (And (realPolynomials.eqv (toReal (charpoly rationalRing n m)) (rootProduct ring L))
        (And (Equal (memberSum ring L) (ofRatio (trace rationalRing n m)))
          (And (Equal (memberSum ring (List.map (fun x => ring.mul x x) L))
              (ofRatio (sumRange zero FiniteRatio.add
                (fun i => sumRange zero FiniteRatio.add (fun j => (m i j).square) n) n)))
            (Equal (memberProduct ring L) (ofRatio (det rationalRing n m)))))) :=
  have all := length_eigenvalueList_of_isSymmetric h
  ⟨all, charpoly_eqv_rootProduct all, memberSum_eigenvalueList all,
    ringLaws.trans (memberSum_square_eigenvalueList all)
      (ofRatio_isHom.congr (IsSymmetric.trace_product_self rationalRingLaws h)),
    memberProduct_eigenvalueList all⟩

end

end Omega.RationalMatrix
