/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.CharacteristicSmall
public import OmegaMath.Arithmetic.RootIsolation.Eigenvalues
public import OmegaMath.Arithmetic.RootIsolation.RootField

/-!
Omega original.

Real eigenvalues of rational matrices of the sizes two and three without supplied intervals. The
real roots of the quadratic or cubic polynomial defined from the entries are the real eigenvalues in
the sense of matrices of any size. Hence the computed list contains all of them, each once, and a
rational number is a root if and only if the matrix has a rational eigenvector for it.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteRatio (Equivalent zero)
open RatioPolynomial (ratios IsRoot IsRootList value value_same)
open RationalMatrix (IsEigenvalue realEigenvalues isRootList_realEigenvalues)
open Determinant (charpoly IsEigenvector rationalMat2Entries rationalMat3Entries
  charpoly_rationalMat2 charpoly_rationalMat3)

private theorem rational_iff {p : List FiniteRatio} {n : Nat} {m : Nat → Nat → FiniteRatio}
    (h : CoeffList.Same ratios (charpoly rationalRing n m) p) (y : FiniteRatio) :
    Iff (Equivalent (value p y) zero) (Exists (IsEigenvector rationalRing n m y)) :=
  Iff.trans (Iff.intro (FiniteRatio.equivalent_trans (value_same h y))
      (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm (value_same h y))))
    (RationalMatrix.value_charpoly_eq_zero_iff n m y)

private theorem list_congr {p : List FiniteRatio} {n : Nat} {m : Nat → Nat → FiniteRatio}
    (h : CoeffList.Same ratios (charpoly rationalRing n m) p) :
    And (IsRootList p (realEigenvalues n m)) (Nat.le (realEigenvalues n m).length n) :=
  have all := isRootList_realEigenvalues n m
  have same := RatioPolynomial.isRoot_congr h
  ⟨⟨fun x hx => (same x).mp (all.root x hx), all.distinct,
      fun x hx => all.complete x ((same x).mpr hx)⟩,
    RationalMatrix.length_le_of_distinct n m _ all.root all.distinct⟩

/-! ### Size two -/

/-- The real roots of the quadratic characteristic polynomial are the real eigenvalues. -/
theorem RationalMat2.isRoot_characteristic_iff (A : RationalMat2) (x : Nat → RatioInterval) :
    Iff (IsRoot A.characteristic x) (IsEigenvalue 2 (rationalMat2Entries A) x) :=
  (RatioPolynomial.isRoot_congr (charpoly_rationalMat2 A) x).symm

/-- The computed list contains every real root of the quadratic characteristic polynomial once and
has at most two members. -/
theorem RationalMat2.isRootList_realEigenvalues (A : RationalMat2) :
    And (IsRootList A.characteristic (realEigenvalues 2 (rationalMat2Entries A)))
      (Nat.le (realEigenvalues 2 (rationalMat2Entries A)).length 2) :=
  list_congr (charpoly_rationalMat2 A)

/-! ### Size three -/

/-- The real roots of the cubic characteristic polynomial are the real eigenvalues. -/
theorem RationalMat3.isRoot_characteristic_iff (A : RationalMat3) (x : Nat → RatioInterval) :
    Iff (IsRoot A.characteristic x) (IsEigenvalue 3 (rationalMat3Entries A) x) :=
  (RatioPolynomial.isRoot_congr (charpoly_rationalMat3 A) x).symm

/-- The computed list contains every real root of the cubic characteristic polynomial once and has
at most three members. No intervals are supplied, and repeated roots are allowed. -/
theorem RationalMat3.isRootList_realEigenvalues (A : RationalMat3) :
    And (IsRootList A.characteristic (realEigenvalues 3 (rationalMat3Entries A)))
      (Nat.le (realEigenvalues 3 (rationalMat3Entries A)).length 3) :=
  list_congr (charpoly_rationalMat3 A)

/-- A rational number is a root of the cubic characteristic polynomial if and only if the matrix has
a nonzero eigenvector with rational entries for it. -/
theorem RationalMat3.value_characteristic_eq_zero_iff (A : RationalMat3) (y : FiniteRatio) :
    Iff (Equivalent (value A.characteristic y) zero)
      (Exists (IsEigenvector rationalRing 3 (rationalMat3Entries A) y)) :=
  rational_iff (charpoly_rationalMat3 A) y

end Omega
