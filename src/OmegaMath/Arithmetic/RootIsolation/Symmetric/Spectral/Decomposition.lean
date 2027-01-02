/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Coordinates
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

The spectral decomposition of a rational matrix. For each of the different eigenvalues `x` there is
a matrix `E x`. The matrices are projections, `E x E x = E x`, the product of two different ones is
zero, their sum is the identity, and the sum of the matrices `x E x` is the matrix itself. A simply
split matrix has exactly one such decomposition. Every rational matrix that is symmetric for
positive weights is simply split, and its matrices `E x` are symmetric for the same weights.

A rational matrix is symmetric for given positive weights if and only if it has an orthogonal basis
of eigenvectors for these weights.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (eval sumOver sumOver_congr)
open RatioInterval.Sequence (RealNumber Precedes)
open RatioInterval.Sequence.RealNumber (ring ringLaws ofRatio_isHom Equal)
open RangeMatrix (SymmetricFor IsSymmetric ScaledVector IsOrthogonalResolution product identity
  apply isSymmetric_iff_symmetricFor_one)
open Determinant (ScalesBy charpoly)
open Polynomial (prove e0 e1 e2 e3 e4 e5)

/-! ### The decomposition and its uniqueness -/

/-- The matrices `E x` for the different eigenvalues `x` of a rational matrix decompose the matrix.
They are projections with products zero, their sum is the identity, and the sum of the matrices
`x E x` is the matrix. -/
structure IsSpectralDecomposition (n : Nat) (m : Nat → Nat → FiniteRatio)
    (E : RealNumber → Nat → Nat → RealNumber) : Prop where
  idempotent : ∀ x : RealNumber, List.Mem x (distinctEigenvalues n m) → ∀ i j,
    Nat.lt i n → Nat.lt j n → Equal (product ring n (E x) (E x) i j) (E x i j)
  orthogonal : ∀ x y : RealNumber, List.Mem x (distinctEigenvalues n m) →
    List.Mem y (distinctEigenvalues n m) → Not (Equal x y) → ∀ i j, Nat.lt i n → Nat.lt j n →
      Equal (product ring n (E x) (E y) i j) ring.zero
  complete : ∀ i j, Nat.lt i n → Nat.lt j n →
    Equal (sumOver ring (distinctEigenvalues n m) (fun x => E x i j)) (identity ring i j)
  resolves : ∀ i j, Nat.lt i n → Nat.lt j n → Equal (realMatrix m i j)
    (sumOver ring (distinctEigenvalues n m) (fun x => ring.mul x (E x i j)))

/-- The members of the list of the different eigenvalues are in strictly increasing order, each
member is an eigenvalue, and every eigenvalue is equal to a member. -/
theorem distinctEigenvalues_spec (n : Nat) (m : Nat → Nat → FiniteRatio) :
    And (List.Pairwise (fun x y : RealNumber => Precedes x.val y.val) (distinctEigenvalues n m))
      (∀ x : RealNumber, Iff (IsEigenvalue n m x.val)
        (Exists fun y : RealNumber => And (List.Mem y (distinctEigenvalues n m)) (Equal x y))) :=
  have hc := charpoly_ne_zero n m
  ⟨RatioPolynomial.precedes_distinctRoots hc, fun x =>
    ⟨fun h => RatioPolynomial.exists_mem_distinctRoots hc h, fun h => h.elim (fun y hy =>
      (RatioPolynomial.isRoot_iff_realValue _ x).mpr (ringLaws.trans (realValue_congr _ hy.right)
        ((RatioPolynomial.isRoot_iff_realValue _ y).mp
          (RatioPolynomial.isRoot_of_mem_distinctRoots hc hy.left))))⟩⟩

section Split

variable {n : Nat} {m : Nat → Nat → FiniteRatio}

private theorem isEigenvalue_of_mem {x : RealNumber}
    (h : List.Mem x (distinctEigenvalues n m)) : IsEigenvalue n m x.val :=
  RatioPolynomial.isRoot_of_mem_distinctRoots (charpoly_ne_zero n m) h

/-- **Spectral decomposition.** The computed projections decompose every simply split matrix. -/
theorem isSpectralDecomposition (split : IsSimplySplit n m) :
    IsSpectralDecomposition n m (projector n m) :=
  ⟨fun _ hx _ _ hi hj => projector_mul_self split (isEigenvalue_of_mem hx) hi hj,
    fun _ _ hx hy ne _ _ hi hj => projector_mul_eq_zero split (isEigenvalue_of_mem hx)
      (isEigenvalue_of_mem hy) ne hi hj,
    fun _ _ hi hj => sum_projector split hi hj,
    fun _ _ hi hj => realMatrix_eq_sum_projector split hi hj⟩

/-- **Only one decomposition.** If the matrices `E x`, one for each member `x` of the list of the
different eigenvalues, decompose a rational matrix, then each of them is the computed
projection. -/
theorem IsSpectralDecomposition.eq_projector {E : RealNumber → Nat → Nat → RealNumber}
    (h : IsSpectralDecomposition n m E) {x : RealNumber}
    (hx : List.Mem x (distinctEigenvalues n m)) {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (E x i j) (projector n m x i j) :=
  let K := distinctEigenvalues n m
  let M := realMatrix m
  let P := projector n m x
  let l := ringLaws.toCommSemiringLaws
  have order := (distinctEigenvalues_spec n m).left
  have column : ∀ y : RealNumber, List.Mem y K → ∀ a, Nat.lt a n →
      Equal (product ring n M (E y) a j) (ring.mul y (E y a j)) := fun y hy a ha =>
    let g : RealNumber → RealNumber → RealNumber := fun z y =>
      ring.mul z (product ring n (E z) (E y) a j)
    have pairs : List.Pairwise (fun z y : RealNumber => And (Equal (g z y) ring.zero)
        (Equal (g y z) ring.zero)) K :=
      List.Pairwise.imp_of_mem (fun hz hy p => ⟨l.mul_of_right_zero _
          (h.orthogonal _ _ hz hy p.not_overlap a j ha hj),
        l.mul_of_right_zero _ (h.orthogonal _ _ hy hz
          (fun e => p.not_overlap (ringLaws.symm e)) a j ha hj)⟩) order
    have expand : Equal (product ring n M (E y) a j) (sumOver ring K (fun z => g z y)) :=
      ringLaws.trans (l.sum_congr n (fun k hk => ringLaws.trans
          (ringLaws.mul_congr (h.resolves a k ha hk) (ringLaws.refl _))
          (ringLaws.symm (CoeffList.sumOver_mul_right ringLaws K _ _))))
        (ringLaws.trans (ringLaws.symm (CoeffList.sumOver_sum ringLaws K (fun z k =>
            ring.mul (ring.mul z (E z a k)) (E y k j)) n))
          (sumOver_congr ringLaws (fun z _ => ringLaws.trans
            (RangeRing.sum_congr ring ringLaws _ _ (fun _ => ringLaws.mul_assoc _ _ _) n)
            (RangeBilinear.sum_mul_left ring ringLaws z _ n))))
    ringLaws.trans expand (ringLaws.trans (CoeffList.sumOver_single ringLaws (g := g) pairs hy)
      (ringLaws.mul_congr (ringLaws.refl y) (h.idempotent y hy a j ha hj)))
  have moved : ∀ y : RealNumber, List.Mem y K → Equal (product ring n P (E y) i j)
      (ring.mul (eval ring.toCommSemiringOps (interpolant n m x) y) (E y i j)) := fun y hy =>
    ringLaws.trans (RangeRing.sum_congr ring ringLaws _ _ (fun k =>
        ringLaws.mul_congr (projector_eq n m x i k) (ringLaws.refl (E y k j))) n)
      (RangeMatrix.scalesBy_matrixValue ringLaws (v := fun k => E y k j)
        (fun a ha => column y hy a ha) (interpolant n m x) i hi)
  let f : RealNumber → RealNumber → RealNumber := fun y x =>
    ring.mul (eval ring.toCommSemiringOps (interpolant n m x) y) (E y i j)
  have zeros : List.Pairwise (fun y x : RealNumber => And (Equal (f y x) ring.zero)
      (Equal (f x y) ring.zero)) K :=
    List.Pairwise.imp_of_mem (fun hy hx u => ⟨l.mul_of_left_zero (eval_interpolant_other
        (isEigenvalue_of_mem hx) (isEigenvalue_of_mem hy) u) _,
      l.mul_of_left_zero (eval_interpolant_other (isEigenvalue_of_mem hy) (isEigenvalue_of_mem hx)
        (CommRingOps.Divides.sub_comm ringLaws u)) _⟩)
      (RatioPolynomial.unit_distinctRoots (charpoly_ne_zero n m))
  have whole : Equal (P i j) (sumOver ring K (fun y => f y x)) :=
    ringLaws.trans (ringLaws.symm (Determinant.product_identity ringLaws n P i hj))
      (ringLaws.trans (l.sum_congr n (fun k hk => ringLaws.trans
          (ringLaws.mul_congr (ringLaws.refl _) (ringLaws.symm (h.complete k j hk hj)))
          (ringLaws.symm (CoeffList.sumOver_mul_left ringLaws K _ _))))
        (ringLaws.trans (ringLaws.symm (CoeffList.sumOver_sum ringLaws K (fun y k =>
            ring.mul (P i k) (E y k j)) n))
          (sumOver_congr ringLaws (fun y hy => moved y hy))))
  ringLaws.symm (ringLaws.trans whole (ringLaws.trans
    (CoeffList.sumOver_single ringLaws (g := f) zeros hx)
    (ringLaws.trans (ringLaws.mul_congr (eval_interpolant_self (isEigenvalue_of_mem hx))
      (ringLaws.refl _)) (ringLaws.one_mul _))))

end Split

/-! ### Symmetric matrices -/

/-- **Spectral decomposition of a symmetric matrix.** For a symmetric rational matrix the computed
matrices `E x` are symmetric, `E x E x = E x`, two different ones have the product zero, their sum
is the identity, and the sum of the matrices `x E x` is the matrix. -/
theorem spectral_decomposition_of_isSymmetric {n : Nat} {m : Nat → Nat → FiniteRatio}
    (h : IsSymmetric rationalRing n m) :
    And (∀ x : RealNumber, IsSymmetric ring n (projector n m x))
      (IsSpectralDecomposition n m (projector n m)) :=
  have sym := (isSymmetric_iff_symmetricFor_one rationalRingLaws n m).mp h
  ⟨fun x => (isSymmetric_iff_symmetricFor_one ringLaws n _).mpr (symmetricFor_projector sym x),
    isSpectralDecomposition (isSimplySplit_of_symmetricFor (positiveWeights_one n) sym)⟩

/-- **The projection for one eigenvalue.** For an eigenvalue `x` of a symmetric rational matrix the
trace of `E x` is the multiplicity of `x`, and the matrix multiplies a real vector `v` by `x` if and
only if `E x` keeps `v`. That each eigenvalue has a multiplicity is the theorem
`RatioPolynomial.exists_multiplicity_of_mem`. -/
theorem projector_spec_of_isSymmetric {n : Nat} {m : Nat → Nat → FiniteRatio}
    (h : IsSymmetric rationalRing n m) {x : RealNumber} (hx : IsEigenvalue n m x.val) :
    And (∀ k, RatioPolynomial.HasMultiplicity (charpoly rationalRing n m) x.val k →
        Equal (RangeMatrix.trace ring n (projector n m x))
          (ring.toCommSemiringOps.nsmul k ring.one))
      (∀ v : Nat → RealNumber, Iff (ScalesBy ring n (realMatrix m) x v)
        (∀ i, Nat.lt i n → Equal (apply ring n (projector n m x) v i) (v i))) :=
  have split := isSimplySplit_of_symmetricFor (positiveWeights_one n)
    ((isSymmetric_iff_symmetricFor_one rationalRingLaws n m).mp h)
  ⟨fun _ hk => trace_projector split hx hk, scalesBy_iff_projector_apply split hx⟩

/-! ### Symmetric matrices are the ones with an orthogonal basis -/

/-- A rational matrix is symmetric for the weights `w` if there is a list of eigenvectors that are
orthogonal for `w` and whose projections add up to the identity. -/
theorem symmetricFor_of_resolution {n : Nat} {w : Nat → FiniteRatio}
    {m : Nat → Nat → FiniteRatio} {L : List (Prod RealNumber (ScaledVector RealNumber))}
    (scales : ∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b L →
      ScalesBy ring n (realMatrix m) b.fst b.snd.vector)
    (h : IsOrthogonalResolution ring n (realWeights w) (identity ring) (List.map Prod.snd L)) :
    SymmetricFor rationalRing n w m :=
  let W := realWeights w
  have entry := fun i j (hi : Nat.lt i n) (hj : Nat.lt j n) =>
    realMatrix_eq_sumOver scales h hi hj
  fun i j hi hj => RatioInterval.Sequence.RealNumber.ofRatio_injective
    (ringLaws.trans (ofRatio_isHom.map_mul (w i) (m i j))
      (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (W i)) (entry i j hi hj))
        (ringLaws.trans (ringLaws.symm (CoeffList.sumOver_mul_left ringLaws L (W i) _))
          (ringLaws.trans (sumOver_congr ringLaws (fun b _ => prove ring ringLaws
              (.cons (W i) (.cons (W j) (.cons b.fst (.cons b.snd.scale (.cons (b.snd.vector i)
                (.cons (b.snd.vector j) (.nil ring)))))))
              (e0.mul (e2.mul (e3.mul (e4.mul (e1.mul e5)))))
              (e1.mul (e2.mul (e3.mul (e5.mul (e0.mul e4))))) rfl))
            (ringLaws.trans (CoeffList.sumOver_mul_left ringLaws L (W j) _)
              (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl (W j))
                  (ringLaws.symm (entry j i hj hi)))
                (ringLaws.symm (ofRatio_isHom.map_mul (w j) (m j i)))))))))

/-- **Symmetric matrices and orthogonal eigenvectors.** For positive weights a rational matrix is
symmetric if and only if it has a basis of real eigenvectors that is orthogonal for these weights.
The basis is any list of vectors, each with its eigenvalue, in any order. -/
theorem symmetricFor_iff_exists_eigenbasis {n : Nat} {w : Nat → FiniteRatio}
    (pos : PositiveWeights n w) (m : Nat → Nat → FiniteRatio) :
    Iff (SymmetricFor rationalRing n w m)
      (Exists fun L : List (Prod RealNumber (ScaledVector RealNumber)) =>
        And (∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b L →
            ScalesBy ring n (realMatrix m) b.fst b.snd.vector)
          (IsOrthogonalResolution ring n (realWeights w) (identity ring)
            (List.map Prod.snd L))) :=
  Iff.intro
    (fun sym =>
      have b := isEigenbasis_eigenbasis pos sym
      ⟨eigenbasis n w m, b.scales, b.resolution⟩)
    (fun h => h.elim (fun _ b => symmetricFor_of_resolution b.left b.right))

end Omega.RationalMatrix
