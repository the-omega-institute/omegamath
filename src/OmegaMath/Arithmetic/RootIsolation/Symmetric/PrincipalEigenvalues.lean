/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Basic
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.DiagonalEntry
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Eigenvalues
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.RootsBelow

/-!
Omega original.

Eigenvalues of a principal submatrix. When one row and the column with the same index are removed
from a symmetric rational matrix, the eigenvalues of the smaller matrix separate those of the larger
one: `z 0 ≤ x 0 ≤ z 1 ≤ x 1 ≤ ... ≤ x (n - 1) ≤ z n`. When `c` indices are removed, each eigenvalue
of the smaller matrix lies between the eigenvalue of the larger one at the same place and the one
`c` places later. It is sufficient that the matrix is symmetric for positive weights.
-/

noncomputable section

@[expose] public section

namespace Omega

/-! ### Removing several indices -/

namespace Determinant

/-- The matrix without the rows and columns of the listed indices. The indices are removed one after
the other, and each refers to the matrix that remains at that moment. -/
def removeIndices {B : Type} (ts : List Nat) : (Nat → Nat → B) → Nat → Nat → B :=
  List.rec (motive := fun _ => (Nat → Nat → B) → Nat → Nat → B) (fun m => m)
    (fun t _ rest m => rest (removeIndex t m)) ts

/-- The listed indices can be removed one after the other from a matrix, and a matrix of size `n`
remains: each index is smaller than the size at that moment. -/
def Removable (n : Nat) (ts : List Nat) : Prop :=
  List.rec (motive := fun _ => Prop) True
    (fun t ts rest => And (Nat.lt t (n.add ts.length).succ) rest) ts

end Determinant

namespace RationalMatrix

open CoeffList (Counts)
open CommRingOps (Divides)
open Determinant (charpoly removeIndex removeIndices Removable skip skip_lt)
open RangeMatrix (SymmetricFor IsSymmetric isSymmetric_iff_symmetricFor_one)
open RatioPolynomial (Below InterlacesWeakly SplitsOverReals polynomials polynomialsLaws
  pairwise_repeatedRoots)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (AtMost)

/-- A principal submatrix of a matrix that is symmetric for weights is symmetric for the remaining
weights. -/
theorem SymmetricFor.removeIndex {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (t : Nat) (h : SymmetricFor rationalRing n.succ w m) :
    SymmetricFor rationalRing n (fun i => w (skip t i)) (removeIndex t m) :=
  fun _ _ hi hj => h _ _ (skip_lt hi) (skip_lt hj)

/-- The remaining weights are positive. -/
theorem PositiveWeights.skip {n : Nat} {w : Nat → FiniteRatio} (t : Nat)
    (pos : PositiveWeights n.succ w) : PositiveWeights n (fun i => w (skip t i)) :=
  fun _ hi => pos _ (skip_lt hi)

/-- The computed eigenvalues of a rational matrix below a ratio can be counted. -/
theorem exists_counts_eigenvalueList (n : Nat) (m : Nat → Nat → FiniteRatio) (ρ : FiniteRatio) :
    Exists (Counts (Below ρ) (eigenvalueList n m)) :=
  RatioPolynomial.exists_counts_below (charpoly_ne_zero n m) ρ

private theorem of_sum {P : Nat → Prop} {t n : Nat} (ht : Nat.lt t n.succ)
    (h : ∀ s, P (t.add s)) : P n :=
  (Nat.le.dest (Nat.le_of_lt_succ ht)).elim (fun s e => Eq.subst (motive := P) e (h s))

private theorem counts_of_sum {t s : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (pos : PositiveWeights (t.add s).succ w) (h : SymmetricFor rationalRing (t.add s).succ w m)
    (ρ : FiniteRatio) {i j : Nat}
    (hi : Counts (Below ρ) (eigenvalueList (t.add s).succ m) i)
    (hj : Counts (Below ρ) (eigenvalueList (t.add s) (removeIndex t m)) j) :
    And (Nat.le j i) (Nat.le i j.succ) :=
  let P := polynomialsLaws
  have nonzero := charpoly_ne_zero (t.add s).succ m
  have splits : ∀ p g, CoeffList.Same RatioPolynomial.ratios
      (charpoly rationalRing (t.add s).succ m) (polynomials.mul p g) → SplitsOverReals g :=
    fun p g e =>
      have divides := Divides.trans P ⟨p, P.trans e (P.mul_comm p g)⟩
        (RangeMatrix.charpoly_divides_pow rationalRingLaws (t.add s).succ m _
          (annihilates_minimalPolynomial pos h))
      have hg : Not (CoeffList.Same RatioPolynomial.ratios g List.nil) := fun z =>
        have empty : CoeffList.Same RatioPolynomial.ratios polynomials.zero List.nil :=
          CoeffList.C_zero RatioPolynomial.ratiosLaws
        nonzero (P.trans e (P.trans (P.mul_congr (P.refl p) (P.trans z (P.symm empty)))
          (P.trans (P.mul_zero p) empty)))
      (RatioPolynomial.splitsOverReals_iff hg).mpr
        (RatioPolynomial.total_multiplicity_eq_degree_of_divides_pow
          (minimalPolynomial_ne_zero (t.add s).succ m) (length_realRoots_minimalPolynomial pos h)
          hg divides)
  (exists_common_factor pos h).elim (fun p r => r.elim (fun _ r => r.elim (fun g r =>
    r.elim (fun hp r => r.elim (fun hq r =>
      RatioPolynomial.counts_below_of_interlaces hp hq nonzero
        (charpoly_ne_zero (t.add s) (removeIndex t m)) r.left.left r.left.right r.right.left
        (splits p g r.right.right.left) r.right.right.left r.right.right.right ρ hi hj)))))

/-- **Eigenvalues below a ratio.** Let a rational matrix of size `n + 1` be symmetric for positive
weights. Then it has as many eigenvalues below a ratio as the matrix without the row and the column
`t`, or one more. -/
theorem counts_eigenvalueList_removeIndex {n t : Nat} (ht : Nat.lt t n.succ)
    {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n.succ w)
    (h : SymmetricFor rationalRing n.succ w m) (ρ : FiniteRatio) {i j : Nat}
    (hi : Counts (Below ρ) (eigenvalueList n.succ m) i)
    (hj : Counts (Below ρ) (eigenvalueList n (removeIndex t m)) j) :
    And (Nat.le j i) (Nat.le i j.succ) :=
  of_sum (P := fun n => PositiveWeights n.succ w → SymmetricFor rationalRing n.succ w m →
      Counts (Below ρ) (eigenvalueList n.succ m) i →
        Counts (Below ρ) (eigenvalueList n (removeIndex t m)) j →
          And (Nat.le j i) (Nat.le i j.succ))
    ht (fun _ pos h hi hj => counts_of_sum pos h ρ hi hj) pos h hi hj

/-- **Interlacing of eigenvalues.** Let a rational matrix of size `n + 1` be symmetric for positive
weights. Then its eigenvalues `z 0, ..., z n` and the eigenvalues `x 0, ..., x (n - 1)` of the
matrix without the row and the column `t` satisfy
`z 0 ≤ x 0 ≤ z 1 ≤ x 1 ≤ ... ≤ x (n - 1) ≤ z n`. -/
theorem interlacesWeakly_of_symmetricFor {n t : Nat} (ht : Nat.lt t n.succ)
    {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n.succ w)
    (h : SymmetricFor rationalRing n.succ w m) :
    InterlacesWeakly (eigenvalueList n.succ m) (eigenvalueList n (removeIndex t m)) :=
  RatioPolynomial.interlacesWeakly_of_counts (pairwise_repeatedRoots (charpoly_ne_zero n.succ m))
    (pairwise_repeatedRoots (charpoly_ne_zero n (removeIndex t m)))
    ((length_eigenvalueList_of_symmetricFor pos h).trans (congrArg Nat.succ
      (length_eigenvalueList_of_symmetricFor (PositiveWeights.skip t pos)
        (SymmetricFor.removeIndex t h)).symm))
    (fun ρ => (exists_counts_eigenvalueList n.succ m ρ).elim (fun i hi =>
      (exists_counts_eigenvalueList n (removeIndex t m) ρ).elim (fun j hj =>
        ⟨i, j, hi, hj, counts_eigenvalueList_removeIndex ht pos h ρ hi hj⟩)))

/-- **Interlacing of eigenvalues of a symmetric matrix.** The eigenvalues of a symmetric rational
matrix and those of the matrix without the row and the column `t` interlace weakly. -/
theorem interlacesWeakly_of_isSymmetric {n t : Nat} (ht : Nat.lt t n.succ)
    {m : Nat → Nat → FiniteRatio} (h : IsSymmetric rationalRing n.succ m) :
    InterlacesWeakly (eigenvalueList n.succ m) (eigenvalueList n (removeIndex t m)) :=
  interlacesWeakly_of_symmetricFor ht (positiveWeights_one n.succ)
    ((isSymmetric_iff_symmetricFor_one rationalRingLaws n.succ m).mp h)

/-- Let a rational matrix be symmetric for positive weights, and let the listed indices be removed.
Then the larger matrix has at least as many eigenvalues below a ratio as the smaller one, and the
difference is at most the number of the removed indices. -/
theorem counts_eigenvalueList_removeIndices {n : Nat} (ts : List Nat) (ρ : FiniteRatio) :
    ∀ {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}, Removable n ts →
      PositiveWeights (n.add ts.length) w → SymmetricFor rationalRing (n.add ts.length) w m →
        Exists fun i => Exists fun j =>
          And (Counts (Below ρ) (eigenvalueList (n.add ts.length) m) i)
            (And (Counts (Below ρ) (eigenvalueList n (removeIndices ts m)) j)
              (And (Nat.le j i) (Nat.le i (j.add ts.length)))) :=
  List.rec (motive := fun ts => ∀ {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio},
      Removable n ts → PositiveWeights (n.add ts.length) w →
        SymmetricFor rationalRing (n.add ts.length) w m →
          Exists fun i => Exists fun j =>
            And (Counts (Below ρ) (eigenvalueList (n.add ts.length) m) i)
              (And (Counts (Below ρ) (eigenvalueList n (removeIndices ts m)) j)
                (And (Nat.le j i) (Nat.le i (j.add ts.length)))))
    (fun {_ m} _ _ _ => (exists_counts_eigenvalueList n m ρ).elim (fun i hi =>
      ⟨i, i, hi, hi, Nat.le_refl i, Nat.le_refl i⟩))
    (fun t ts ih {_ m} ok pos h =>
      (exists_counts_eigenvalueList (n.add ts.length).succ m ρ).elim (fun k hk =>
        (ih ok.right (PositiveWeights.skip t pos) (SymmetricFor.removeIndex t h)).elim
          (fun _ r => r.elim (fun j r =>
            have step := counts_eigenvalueList_removeIndex ok.left pos h ρ hk r.left
            ⟨k, j, hk, r.right.left, Nat.le_trans r.right.right.left step.left,
              Nat.le_trans step.right (Nat.succ_le_succ r.right.right.right)⟩)))) ts

/-- **Eigenvalues of a principal submatrix.** Let a rational matrix be symmetric for positive
weights, and let `c` indices be removed. Then the eigenvalue of the larger matrix at each place is
at most the eigenvalue of the smaller one at the same place, and the eigenvalue of the smaller
matrix at each place is at most the eigenvalue of the larger one that comes `c` places later. -/
theorem atMost_eigenvalueList_removeIndices {n : Nat} {ts : List Nat} (ok : Removable n ts)
    {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    (pos : PositiveWeights (n.add ts.length) w)
    (h : SymmetricFor rationalRing (n.add ts.length) w m) (Z₁ : List RealNumber) (z : RealNumber)
    (Z₂ X₁ : List RealNumber) (x : RealNumber) (X₂ : List RealNumber)
    (eZ : Eq (eigenvalueList (n.add ts.length) m) (List.append Z₁ (List.cons z Z₂)))
    (eX : Eq (eigenvalueList n (removeIndices ts m)) (List.append X₁ (List.cons x X₂))) :
    And (Eq Z₁.length X₁.length → AtMost z x)
      (Eq Z₁.length (X₁.length.add ts.length) → AtMost x z) :=
  RatioPolynomial.atMost_of_counts ts.length
    (pairwise_repeatedRoots (charpoly_ne_zero (n.add ts.length) m))
    (pairwise_repeatedRoots (charpoly_ne_zero n (removeIndices ts m)))
    (fun ρ => counts_eigenvalueList_removeIndices ts ρ ok pos h) Z₁ z Z₂ X₁ x X₂ eZ eX

/-- Of two eigenvalues of rational matrices, one is at most the other exactly when they are equal or
the first is smaller. The sizes and the matrices may be different. So every relation `≤` in the
interlacing theorems is a proved alternative. -/
theorem atMost_iff_of_mem_eigenvalueList {n k : Nat} {m m' : Nat → Nat → FiniteRatio}
    {x y : RealNumber} (hx : List.Mem x (eigenvalueList n m))
    (hy : List.Mem y (eigenvalueList k m')) :
    Iff (AtMost x y) (Or (RealNumber.Equal x y) (RatioInterval.Sequence.Precedes x.val y.val)) :=
  RatioPolynomial.IsRoot.atMost_iff (charpoly_ne_zero n m) (charpoly_ne_zero k m')
    (RatioPolynomial.isRoot_of_mem_repeatedRoots _ hx)
    (RatioPolynomial.isRoot_of_mem_repeatedRoots _ hy)

end RationalMatrix

end Omega
