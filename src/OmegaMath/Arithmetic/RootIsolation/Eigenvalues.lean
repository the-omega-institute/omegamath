/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Eigenvector
public import OmegaMath.Arithmetic.RootIsolation.IntervalDeterminant
public import OmegaMath.Arithmetic.RootIsolation.RealRoots

/-!
Omega original.

All real eigenvalues of a rational matrix of any size. From the characteristic polynomial one
computes a list of at most `n` rational intervals, each strictly to the left of the next. Every
interval contains exactly one real eigenvalue, found by bisection, and every real eigenvalue belongs
to exactly one interval. Repeated eigenvalues are allowed. A rational number is an eigenvalue in
this sense if and only if the matrix has an eigenvector with rational entries for it.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open FiniteRatio (Le Lt Equivalent zero equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside point)
open RatioInterval.Sequence (IsDyadic Overlap)
open RatioPolynomial (ratios IsRootList Ascending StrictSignChange value separablePart realRoots
  realRoot)
open Determinant (charpoly IsEigenvector)

/-- The characteristic polynomial of a rational matrix is not zero. -/
theorem charpoly_ne_zero (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Not (CoeffList.Same ratios (charpoly rationalRing n m) List.nil) := fun h =>
  rationalFieldLaws.one_ne_zero (equivalent_trans (equivalent_symm
    (Determinant.coeff_charpoly_size rationalRingLaws n m)) (h n))

/-! ### The list of intervals -/

/-- The computed intervals that isolate the real eigenvalues of the rational matrix `m` of size `n`:
those of the real roots of the characteristic polynomial. -/
def eigenvalueIntervals (n : Nat) (m : Nat → Nat → FiniteRatio) : List RatioInterval :=
  realRoots (charpoly rationalRing n m) (charpoly_ne_zero n m)

/-- The real eigenvalue in one of these intervals, found by bisection. -/
def eigenvalueIn (n : Nat) (m : Nat → Nat → FiniteRatio) (I : RatioInterval) :
    Nat → RatioInterval :=
  realRoot (charpoly rationalRing n m) I

/-- A matrix of size `n` has at most `n` computed intervals. -/
theorem length_eigenvalueIntervals_le (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Nat.le (eigenvalueIntervals n m).length n :=
  Nat.le_of_succ_le_succ (Nat.le_trans
    (RatioPolynomial.length_realRoots_lt_size (charpoly_ne_zero n m)).right
    (CoeffList.size_le RatioPolynomial.fieldTest
      (fun _ h => Determinant.coeff_charpoly_of_lt rationalRingLaws h m)))

/-- **All real eigenvalues of a rational matrix.** The computed list has at most `n` intervals, each
strictly to the left of all later ones, and the separable part of the characteristic polynomial
changes its sign strictly across each of them. Every interval contains a real eigenvalue, found by
bisection, and no other one meets it at all levels. Every real eigenvalue equals the one of exactly
one interval. -/
theorem eigenvalueIntervals_spec (n : Nat) (m : Nat → Nat → FiniteRatio) :
    And (Nat.le (eigenvalueIntervals n m).length n)
      (And (Ascending (eigenvalueIntervals n m))
        (And
          (∀ I, List.Mem I (eigenvalueIntervals n m) →
            And (And (Lt I.lower I.upper)
                (StrictSignChange (value (separablePart (charpoly rationalRing n m))) I))
              (And (And (IsEigenvalue n m (eigenvalueIn n m I))
                  (∀ k, Inside (eigenvalueIn n m I k) I))
                (∀ x, IsEigenvalue n m x → (∀ k, RatioInterval.Overlap (x k) I) →
                  Overlap x (eigenvalueIn n m I))))
          (∀ x, IsEigenvalue n m x → Exists (fun I => And (List.Mem I (eigenvalueIntervals n m))
            (And (Overlap x (eigenvalueIn n m I)) (∀ J, List.Mem J (eigenvalueIntervals n m) →
              Overlap x (eigenvalueIn n m J) → Eq J I)))))) :=
  have hp := charpoly_ne_zero n m
  ⟨length_eigenvalueIntervals_le n m, RatioPolynomial.realRoots_ascending hp,
    fun _ h => ⟨(RatioPolynomial.realRoots_change hp h).right,
      RatioPolynomial.realRoots_root_unique hp h⟩,
    fun _ hx =>
      let ⟨I, hI, _, same, unique⟩ := RatioPolynomial.IsRoot.exists_unique_realRoots hp hx
      ⟨I, hI, same, unique⟩⟩

/-- The real eigenvalues of the computed intervals, in increasing order. -/
def realEigenvalues (n : Nat) (m : Nat → Nat → FiniteRatio) : List (Nat → RatioInterval) :=
  List.map (eigenvalueIn n m) (eigenvalueIntervals n m)

/-- The computed real eigenvalues are eigenvalues, no two of them are equal, and every real
eigenvalue equals one of them. -/
theorem isRootList_realEigenvalues (n : Nat) (m : Nat → Nat → FiniteRatio) :
    IsRootList (charpoly rationalRing n m) (realEigenvalues n m) :=
  RatioPolynomial.isRootList_realRoots (charpoly_ne_zero n m)

/-- A rational matrix of size `n` has at most `n` real eigenvalues, no two of them equal. -/
theorem length_le_of_distinct (n : Nat) (m : Nat → Nat → FiniteRatio)
    (X : List (Nat → RatioInterval)) (eigen : ∀ x, List.Mem x X → IsEigenvalue n m x)
    (distinct : List.Pairwise (fun x y => Not (Overlap x y)) X) : Nat.le X.length n :=
  Nat.le_trans (RatioPolynomial.length_le_realRoots (charpoly_ne_zero n m) eigen distinct)
    (length_eigenvalueIntervals_le n m)

/-! ### Rational eigenvalues -/

/-- A rational number is a root of the characteristic polynomial of a rational matrix if and only if
the matrix has an eigenvector with rational entries for this number. -/
theorem value_charpoly_eq_zero_iff (n : Nat) (m : Nat → Nat → FiniteRatio) (y : FiniteRatio) :
    Iff (Equivalent (value (charpoly rationalRing n m) y) zero)
      (Exists (IsEigenvector rationalRing n m y)) :=
  Determinant.eval_charpoly_eq_zero_iff (f := rationalField) FiniteRatio.zeroTest rationalFieldLaws
    n m y

/-- A rational number, read as a constant sequence of intervals, is a real eigenvalue if and only if
the matrix has an eigenvector with rational entries for it. -/
theorem isEigenvalue_const_iff (n : Nat) (m : Nat → Nat → FiniteRatio) (y : FiniteRatio) :
    Iff (IsEigenvalue n m (fun _ => point y)) (Exists (IsEigenvector rationalRing n m y)) :=
  RatioPolynomial.isRoot_point_iff.trans (value_charpoly_eq_zero_iff n m y)

/-- A real number that equals the rational number `y`, given by any sequence of intervals at the
dyadic rate, is an eigenvalue if and only if the matrix has an eigenvector with rational entries for
`y`. -/
theorem isEigenvalue_iff_of_overlap (n : Nat) (m : Nat → Nat → FiniteRatio)
    {x : Nat → RatioInterval} {y : FiniteRatio} (hx : IsDyadic x)
    (h : Overlap x (fun _ => point y)) :
    Iff (IsEigenvalue n m x) (Exists (IsEigenvector rationalRing n m y)) :=
  Iff.trans (Iff.intro (fun r => r.congr (RatioInterval.Sequence.isDyadic_const y) h)
      (fun r => r.congr hx (RatioInterval.Sequence.overlap_symm h))) (isEigenvalue_const_iff n m y)

/-! ### Transposed and similar matrices -/

/-- Matrices with the same characteristic polynomial have the same real eigenvalues. -/
theorem isEigenvalue_congr {n : Nat} {m m' : Nat → Nat → FiniteRatio}
    (h : CoeffList.Same ratios (charpoly rationalRing n m) (charpoly rationalRing n m'))
    (x : Nat → RatioInterval) : Iff (IsEigenvalue n m x) (IsEigenvalue n m' x) :=
  let l := RatioPolynomial.polynomialsLaws
  Iff.intro (fun r => r.of_divides (CommRingOps.Divides.of_eqv l h))
    (fun r => r.of_divides (CommRingOps.Divides.of_eqv l (l.symm h)))

/-- A rational matrix and its transpose have the same real eigenvalues. -/
theorem isEigenvalue_transpose_iff (n : Nat) (m : Nat → Nat → FiniteRatio)
    (x : Nat → RatioInterval) : Iff (IsEigenvalue n (fun i j => m j i) x) (IsEigenvalue n m x) :=
  isEigenvalue_congr (Determinant.charpoly_transpose rationalRingLaws n m) x

/-- Similar rational matrices have the same real eigenvalues. -/
theorem isEigenvalue_similar_iff (n : Nat) (m p q : Nat → Nat → FiniteRatio)
    (h : ∀ i j, Nat.lt i n → Nat.lt j n →
      Equivalent (RangeMatrix.product rationalRing n p q i j)
        (RangeMatrix.identity rationalRing i j))
    (x : Nat → RatioInterval) :
    Iff (IsEigenvalue n (RangeMatrix.product rationalRing n
      (RangeMatrix.product rationalRing n p m) q) x) (IsEigenvalue n m x) :=
  isEigenvalue_congr (Determinant.charpoly_similar rationalRingLaws n m p q h) x

end Omega.RationalMatrix
