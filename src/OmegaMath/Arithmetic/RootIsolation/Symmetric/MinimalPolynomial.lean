/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Interlacing
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.OrthogonalKernel
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.TraceForm

/-!
Omega original.

The minimal polynomial of a symmetric rational matrix `m` of any size. The function that maps a
polynomial `f` to the trace of `f (m)` is linear, and for symmetric `m` its value at a square
`f f` is positive unless `f (m) = 0`. Its orthogonal chain stops at the first member that vanishes
at `m`. This member is found by at most `n` tests whether a ratio is zero. It is the minimal
polynomial of `m`, and all its roots are real and different.

Instead of symmetry it is enough that the matrix becomes symmetric after its rows are multiplied by
positive numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (Same coeff IsMonic)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RangeMatrix (trace product matrixValue IsSymmetric SymmetricFor)
open RatioPolynomial (polynomials polynomialsLaws ratios ratiosLaws IsLinear DegreeBelow
  orthogonal orthogonalNorm orthogonalPair orthogonalA orthogonalB degree realRoots realRoot
  orthogonalDegree orthogonalNorm_orthogonalDegree eq_zero_of_null null_iff_divides
  firstZero_spec Null)

/-- The trace of the value at a matrix is a linear function of the polynomial. -/
theorem isLinear_traceValue (n : Nat) (m : Nat → Nat → FiniteRatio) :
    IsLinear (traceValue n m) :=
  let l := rationalRingLaws
  let s := l.toCommSemiringLaws
  have same : ∀ i j, Nat.lt i n → Nat.lt j n → Equivalent (m i j) (m i j) := fun _ _ _ _ => l.refl _
  IsLinear.mk
    (fun h => s.sum_congr n (fun i hi => RangeMatrix.matrixValue_congr l n same h hi i))
    (fun p q => l.trans (s.sum_congr n (fun i _ => RangeMatrix.matrixValue_add l n m p q i i))
      (RangeRing.sum_add rationalRing l _ _ n))
    (fun c p => l.trans (s.sum_congr n (fun i hi => l.trans
        (RangeMatrix.matrixValue_congr l n same (polynomialsLaws.symm
          (CoeffList.smul_eqv ratiosLaws c p)) hi i)
        (RangeMatrix.matrixValue_smul l n m c p i i)))
      (RangeBilinear.sum_mul_left rationalRing l c _ n))

/-! ### The minimal polynomial -/

/-- The degree of the minimal polynomial of a symmetric matrix of size `n`: the first index at which
the orthogonal chain of the trace has a member with norm zero. For a matrix that is not symmetric
for positive weights this need not be the degree of the minimal polynomial. -/
def minimalDegree (n : Nat) (m : Nat → Nat → FiniteRatio) : Nat :=
  orthogonalDegree (traceValue n m) n

/-- The minimal polynomial of a symmetric matrix of size `n`, computed from the traces of the values
of polynomials at the matrix. For a matrix that is not symmetric for positive weights this need not
be the minimal polynomial: for the matrix with the rows `(0, 1)` and `(0, 0)` it is `X`, and the
minimal polynomial is `X * X`. -/
def minimalPolynomial (n : Nat) (m : Nat → Nat → FiniteRatio) : List FiniteRatio :=
  orthogonal (traceValue n m) (minimalDegree n m)

/-- The polynomial `minimalPolynomial n m` is monic of degree `minimalDegree n m`. -/
theorem isMonic_minimalPolynomial (n : Nat) (m : Nat → Nat → FiniteRatio) :
    IsMonic rationalRing (minimalPolynomial n m) (minimalDegree n m) :=
  (RatioPolynomial.isMonic_orthogonalPair (traceValue n m) (minimalDegree n m)).left

/-- The polynomial `minimalPolynomial n m` is not zero. -/
theorem minimalPolynomial_ne_zero (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Not (Same ratios (minimalPolynomial n m) List.nil) :=
  (RatioPolynomial.degree_of_isMonic (isMonic_minimalPolynomial n m)).left

/-- The value of a polynomial at a matrix of size `n` is zero. -/
def Annihilates (n : Nat) (m : Nat → Nat → FiniteRatio) (f : List FiniteRatio) : Prop :=
  ∀ i j, Nat.lt i n → Nat.lt j n → Equivalent (matrixValue rationalRing n m f i j) zero

/-- A multiple of a polynomial that vanishes at a matrix vanishes there, too. -/
theorem Annihilates.of_divides {n : Nat} {m : Nat → Nat → FiniteRatio} {f g : List FiniteRatio}
    (h : Annihilates n m f) (d : polynomials.Divides f g) : Annihilates n m g :=
  fun _ _ hi hj => RangeMatrix.matrixValue_eq_zero_of_divides rationalRingLaws n m d h hi hj

/-- If `f (m) = 0`, then the trace of `(f g) (m)` is zero for all `g`. -/
theorem Annihilates.null {n : Nat} {m : Nat → Nat → FiniteRatio} {f : List FiniteRatio}
    (h : Annihilates n m f) : Null (traceValue n m) f := fun g =>
  rationalRingLaws.toCommSemiringLaws.sum_eq_zero n (fun i hi =>
    h.of_divides (CommRingOps.Divides.mul_right polynomialsLaws f g) i i hi hi)

/-- The characteristic polynomial vanishes at the matrix. -/
theorem annihilates_charpoly (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Annihilates n m (Determinant.charpoly rationalRing n m) :=
  fun _ _ hi hj => RangeMatrix.matrixValue_charpoly rationalRingLaws n m hi hj

/-- The norms before the index `minimalDegree n m` are not zero, and the norm at this index is
zero. This holds for every matrix. -/
theorem orthogonalNorm_minimalDegree (n : Nat) (m : Nat → Nat → FiniteRatio) :
    And (∀ k, Nat.lt k (minimalDegree n m) →
        Not (Equivalent (orthogonalNorm (traceValue n m) k) zero))
      (Equivalent (orthogonalNorm (traceValue n m) (minimalDegree n m)) zero) :=
  orthogonalNorm_orthogonalDegree (isLinear_traceValue n m)
    ⟨Determinant.coeff_charpoly_size rationalRingLaws n m,
      fun _ hj => Determinant.coeff_charpoly_of_lt rationalRingLaws hj m⟩
    (annihilates_charpoly n m).null

/-- A polynomial of degree smaller than `minimalDegree n m` that vanishes at the matrix is zero.
This holds for every matrix. -/
theorem eq_zero_of_annihilates {n : Nat} {m : Nat → Nat → FiniteRatio} {f : List FiniteRatio}
    (d : DegreeBelow f (minimalDegree n m)) (h : Annihilates n m f) : Same ratios f List.nil :=
  eq_zero_of_null (isLinear_traceValue n m) (orthogonalNorm_minimalDegree n m).left d h.null

/-- The minimal degree is at most the size. -/
theorem minimalDegree_le (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Nat.le (minimalDegree n m) n := (firstZero_spec (orthogonalNorm (traceValue n m)) n).left

/-! ### Symmetric matrices -/

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
variable (pos : PositiveWeights n w) (h : SymmetricFor rationalRing n w m)
include pos h

/-- The minimal polynomial of a matrix that is symmetric for positive weights vanishes at the
matrix. -/
theorem annihilates_minimalPolynomial : Annihilates n m (minimalPolynomial n m) :=
  (traceValue_square_eq_zero_iff pos h _).mp (orthogonalNorm_minimalDegree n m).right

/-- **The minimal polynomial.** A polynomial vanishes at a matrix that is symmetric for positive
weights exactly when it is a multiple of `minimalPolynomial n m`. -/
theorem annihilates_iff_divides {f : List FiniteRatio} :
    Iff (Annihilates n m f) (polynomials.Divides (minimalPolynomial n m) f) :=
  have hp := annihilates_minimalPolynomial pos h
  ⟨fun hf => (null_iff_divides (isLinear_traceValue n m) (orthogonalNorm_minimalDegree n m).left
      hp.null).mp hf.null, fun d => hp.of_divides d⟩

/-- **All roots of the minimal polynomial are real and different.** The computed list of real roots
of the minimal polynomial of a matrix that is symmetric for positive weights is as long as its
degree. -/
theorem length_realRoots_minimalPolynomial :
    Eq (realRoots (minimalPolynomial n m) (minimalPolynomial_ne_zero n m)).length
      (degree (minimalPolynomial n m)) :=
  let φ := traceValue n m
  let d := minimalDegree n m
  have positive := RatioPolynomial.orthogonalB_pos (traceValue_square_nonneg pos h)
    (orthogonalNorm_minimalDegree n m).left
  have main := RatioPolynomial.length_realRoots_chain
    (a := fun k => orthogonalA φ (orthogonalPair φ k)) positive (minimalPolynomial_ne_zero n m)
    (polynomialsLaws.toCommSemiringLaws.of_eq (congrArg Prod.snd
      (RatioPolynomial.orthogonalPair_eq_chainPair φ d)))
  main.right.trans main.left.symm

end Omega.RationalMatrix
