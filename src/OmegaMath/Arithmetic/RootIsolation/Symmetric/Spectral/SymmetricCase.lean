/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Extremes
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

Symmetric rational matrices and the usual inner product. This is the case in which all weights are
one. A symmetric rational matrix of size `n` has `n` computed real eigenvectors that are pairwise
orthogonal and not zero, and every real vector is a combination of them. The quadratic form at a
real vector `v` lies between the smallest and the largest eigenvalue times the inner product of `v`
with itself, and both bounds are attained. The matrix is positive definite if and only if all its
eigenvalues are positive, and positive semidefinite if and only if none of them is negative.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (sumOver sumOver_congr)
open FiniteRatio (Le Lt)
open RatioInterval.Sequence (RealNumber Precedes)
open RatioInterval.Sequence.RealNumber (ring ringLaws Equal AtMost atMost_congr
  precedes_of_precedes_of_atMost equal_iff_atMost)
open RangeMatrix (SymmetricFor IsSymmetric ScaledVector weightedDot apply dot
  isSymmetric_iff_symmetricFor_one)
open Determinant (ScalesBy NonzeroBelow)

/-- The weights that are all one. -/
def unitWeights (_ : Nat) : FiniteRatio := FiniteRatio.one

/-- For the weights one the inner product of two real vectors is the usual one. -/
theorem weightedDot_unitWeights (n : Nat) (u v : Nat → RealNumber) :
    Equal (weightedDot ring n (realWeights unitWeights) u v) (dot ring n u v) :=
  RangeMatrix.weightedDot_one ringLaws n u v

section

variable {n : Nat} {m : Nat → Nat → FiniteRatio} (h : IsSymmetric rationalRing n m)
include h

private theorem symmetricFor_unitWeights : SymmetricFor rationalRing n unitWeights m :=
  (isSymmetric_iff_symmetricFor_one rationalRingLaws n m).mp h

/-- **Orthogonal eigenvectors of a symmetric matrix.** A symmetric rational matrix of size `n` has a
computed list of `n` real vectors `v`, each with a real number `x`. The numbers are the members of
the list of eigenvalues, and the matrix multiplies `v` by `x`. Each vector has an entry that is
smaller or greater than zero, and it comes with the inverse of its inner product with itself. Two
different members of the list are orthogonal, and every real vector `u` is the sum of the vectors
`v` times `⟨v, u⟩ / ⟨v, v⟩`. -/
theorem eigenbasis_spec_of_isSymmetric :
    let B := eigenbasis n unitWeights m
    And (And (Eq (List.map Prod.fst B) (eigenvalueList n m)) (Eq B.length n))
      (And (∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b B →
          And (ScalesBy ring n (realMatrix m) b.fst b.snd.vector)
            (And (HasNonzeroEntry n b.snd.vector)
              (Equal (ring.mul b.snd.scale (dot ring n b.snd.vector b.snd.vector)) ring.one)))
        (And (List.Pairwise (fun b d : Prod RealNumber (ScaledVector RealNumber) =>
            Equal (dot ring n b.snd.vector d.snd.vector) ring.zero) B)
          (∀ (u : Nat → RealNumber) (i : Nat), Nat.lt i n → Equal (u i)
            (sumOver ring B (fun b => ring.mul (ring.mul b.snd.scale
              (dot ring n b.snd.vector u)) (b.snd.vector i)))))) :=
  have pos := positiveWeights_one n
  have basis := isEigenbasis_eigenbasis pos (symmetricFor_unitWeights h)
  ⟨⟨basis.values, basis.length_eq⟩, fun b hb => ⟨basis.scales b hb, basis.hasNonzeroEntry pos hb,
      ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _)
        (ringLaws.symm (weightedDot_unitWeights n _ _))) (basis.scale_mul_self hb)⟩,
    List.Pairwise.imp (fun e => ringLaws.trans (ringLaws.symm (weightedDot_unitWeights n _ _)) e)
      basis.orthogonal,
    fun u _ hi => ringLaws.trans (basis.combination u hi) (sumOver_congr ringLaws (fun _ _ =>
      ringLaws.mul_congr (ringLaws.mul_congr (ringLaws.refl _) (weightedDot_unitWeights n _ _))
        (ringLaws.refl _)))⟩

/-- **Bounds for the quadratic form.** For a symmetric rational matrix `m` and every real vector `v`
the number `⟨v, m v⟩` lies between the smallest and the largest eigenvalue times `⟨v, v⟩`. -/
theorem dot_apply_between_of_isSymmetric (v : Nat → RealNumber) :
    And (AtMost (ring.mul (smallestEigenvalue n m) (dot ring n v v))
        (dot ring n v (apply ring n (realMatrix m) v)))
      (AtMost (dot ring n v (apply ring n (realMatrix m) v))
        (ring.mul (largestEigenvalue n m) (dot ring n v v))) :=
  have bounds := quadraticForm_between (positiveWeights_one n) (symmetricFor_unitWeights h) v
  have norm := weightedDot_unitWeights n v v
  have form := weightedDot_unitWeights n v (apply ring n (realMatrix m) v)
  ⟨atMost_congr (ringLaws.mul_congr (ringLaws.refl _) norm) form bounds.left,
    atMost_congr form (ringLaws.mul_congr (ringLaws.refl _) norm) bounds.right⟩

/-- **Both bounds are attained.** A symmetric rational matrix with at least one row has an
eigenvector for the smallest and one for the largest eigenvalue, each with an entry that is smaller
or greater than zero. At these vectors the form is equal to the bound. -/
theorem exists_extreme_vectors_of_isSymmetric (some : Nat.lt Nat.zero n) :
    And (Exists fun u : Nat → RealNumber => And (HasNonzeroEntry n u)
        (And (ScalesBy ring n (realMatrix m) (smallestEigenvalue n m) u)
          (Equal (dot ring n u (apply ring n (realMatrix m) u))
            (ring.mul (smallestEigenvalue n m) (dot ring n u u)))))
      (Exists fun v : Nat → RealNumber => And (HasNonzeroEntry n v)
        (And (ScalesBy ring n (realMatrix m) (largestEigenvalue n m) v)
          (Equal (dot ring n v (apply ring n (realMatrix m) v))
            (ring.mul (largestEigenvalue n m) (dot ring n v v))))) :=
  have pos := positiveWeights_one n
  have sym := symmetricFor_unitWeights h
  have eigen := isEigenvalue_extremes pos sym some
  have plain : ∀ {x : RealNumber} {v : Nat → RealNumber},
      Equal (quadraticForm n unitWeights m v) (ring.mul x (squaredNorm n unitWeights v)) →
        Equal (dot ring n v (apply ring n (realMatrix m) v)) (ring.mul x (dot ring n v v)) :=
    fun e => ringLaws.trans (ringLaws.symm (weightedDot_unitWeights n _ _))
      (ringLaws.trans e (ringLaws.mul_congr (ringLaws.refl _) (weightedDot_unitWeights n _ _)))
  ⟨(exists_eigenvector pos sym eigen.left).elim (fun u hu =>
      ⟨u, hu.left, hu.right.left, plain hu.right.right⟩),
    (exists_eigenvector pos sym eigen.right).elim (fun v hv =>
      ⟨v, hv.left, hv.right.left, plain hv.right.right⟩)⟩

/-- **Positive definite matrices.** For a symmetric rational matrix the following three statements
are equivalent: all eigenvalues are positive, `⟨v, m v⟩` is positive for every real vector `v` with
an entry that is smaller or greater than zero, and `⟨v, m v⟩` is positive for every rational vector
`v` that is not zero. -/
theorem eigenvalues_positive_iff_of_isSymmetric :
    And (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → Precedes ring.zero.val x.val)
        (∀ v : Nat → RealNumber, HasNonzeroEntry n v →
          Precedes ring.zero.val (dot ring n v (apply ring n (realMatrix m) v)).val))
      (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → Precedes ring.zero.val x.val)
        (∀ v : Nat → FiniteRatio, NonzeroBelow rationalRing n v →
          Lt FiniteRatio.zero (dot rationalRing n v (apply rationalRing n m v)))) :=
  have main := eigenvalues_positive_iff (positiveWeights_one n) (symmetricFor_unitWeights h)
  have real := fun v : Nat → RealNumber => equal_iff_atMost.mp
    (weightedDot_unitWeights n v (apply ring n (realMatrix m) v))
  have rational := fun v : Nat → FiniteRatio => RangeMatrix.weightedDot_one rationalRingLaws n v
    (apply rationalRing n m v)
  ⟨main.left.trans ⟨fun k v hv =>
        precedes_of_precedes_of_atMost (k v hv) (real v).left,
      fun k v hv => precedes_of_precedes_of_atMost (k v hv) (real v).right⟩,
    main.right.trans ⟨fun k v hv => FiniteRatio.lt_congr (FiniteRatio.equivalent_refl _)
        (rational v) (k v hv),
      fun k v hv => FiniteRatio.lt_congr (FiniteRatio.equivalent_refl _)
        (FiniteRatio.equivalent_symm (rational v)) (k v hv)⟩⟩

/-- **Positive semidefinite matrices.** For a symmetric rational matrix the following three
statements are equivalent: all eigenvalues are at least zero, `⟨v, m v⟩` is at least zero for every
real vector `v`, and the same for every rational vector `v`. -/
theorem eigenvalues_nonneg_iff_of_isSymmetric :
    And (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost ring.zero x)
        (∀ v : Nat → RealNumber, AtMost ring.zero (dot ring n v (apply ring n (realMatrix m) v))))
      (Iff (∀ x : RealNumber, IsEigenvalue n m x.val → AtMost ring.zero x)
        (∀ v : Nat → FiniteRatio,
          Le FiniteRatio.zero (dot rationalRing n v (apply rationalRing n m v)))) :=
  have main := eigenvalues_nonneg_iff (positiveWeights_one n) (symmetricFor_unitWeights h)
  have real := fun v : Nat → RealNumber =>
    weightedDot_unitWeights n v (apply ring n (realMatrix m) v)
  have rational := fun v : Nat → FiniteRatio => RangeMatrix.weightedDot_one rationalRingLaws n v
    (apply rationalRing n m v)
  ⟨main.left.trans ⟨fun k v => atMost_congr (ringLaws.refl _) (real v) (k v),
      fun k v => atMost_congr (ringLaws.refl _) (ringLaws.symm (real v)) (k v)⟩,
    main.right.trans ⟨fun k v => FiniteRatio.le_trans (k v)
        (FiniteRatio.le_of_equivalent (rational v)),
      fun k v => FiniteRatio.le_trans (k v) (FiniteRatio.ge_of_equivalent (rational v))⟩⟩

end

end Omega.RationalMatrix
