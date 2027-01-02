/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.ListMember
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.SymmetricCase
public import OmegaMath.Calculus.Functions.RealSquareRoot
import OmegaInit.Data.Nat.Basic

/-!
Omega original.

An orthogonal matrix that makes a symmetric rational matrix diagonal. The columns of the matrix `Q`
are the eigenvectors of the computed orthogonal basis, each one divided by the square root of its
inner product with itself. The matrix `D` has the eigenvalues on its diagonal. With the transposed
matrix `Qᵀ` the products `Qᵀ Q` and `Q Qᵀ` are the identity matrix, and the symmetric matrix is
`Q D Qᵀ`.

For a matrix that is symmetric for the positive weights `w` the matrix `Qᵀ` is replaced by `Qᵀ W`,
where `W` is the diagonal matrix of the weights.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (sumOver sumOver_congr coeff memberAt mem_memberAt pairwise_memberAt sum_memberAt)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (ring ringLaws Equal squareRoot squareRoot_mul_self
  atMost_of_precedes)
open RangeMatrix (SymmetricFor IsSymmetric ScaledVector weightedDot product identity diagonal
  isSymmetric_iff_symmetricFor_one)
open Polynomial (prove e0 e1 e2 e3 e4)

/-- The vector zero with the number zero. It stands at the places behind a list. -/
def zeroMember : Prod RealNumber (ScaledVector RealNumber) :=
  Prod.mk ring.zero ⟨fun _ => ring.zero, ring.zero⟩

/-- A vector divided by the square root of its inner product with itself. -/
def unitVector (v : ScaledVector RealNumber) (i : Nat) : RealNumber :=
  ring.mul (squareRoot v.scale) (v.vector i)

/-- The matrix whose column `j` is the vector at the place `j` of the list, divided by the square
root of its inner product with itself. -/
def eigenvectorMatrix (L : List (Prod RealNumber (ScaledVector RealNumber))) (i j : Nat) :
    RealNumber :=
  unitVector (memberAt zeroMember L j).snd i

/-- The transposed matrix, with each column `j` multiplied by the weight `w j`. -/
def weightedTranspose (w : Nat → FiniteRatio) (Q : Nat → Nat → RealNumber) (i j : Nat) :
    RealNumber :=
  ring.mul (realWeights w j) (Q j i)

/-- The diagonal matrix of the eigenvalues. -/
def eigenvalueMatrix (n : Nat) (m : Nat → Nat → FiniteRatio) : Nat → Nat → RealNumber :=
  diagonal ring (coeff ring.toCommSemiringOps (eigenvalueList n m))

namespace IsEigenbasis

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
variable {L : List (Prod RealNumber (ScaledVector RealNumber))} (h : IsEigenbasis n w m L)
variable (pos : PositiveWeights n w)
include h pos

private theorem root_square {b : Prod RealNumber (ScaledVector RealNumber)} (hb : List.Mem b L) :
    Equal (ring.mul (squareRoot b.snd.scale) (squareRoot b.snd.scale)) b.snd.scale :=
  squareRoot_mul_self (atMost_of_precedes (h.precedes_self pos hb).right)

omit h pos in
private theorem dot_scaled (n : Nat) (w u v : Nat → RealNumber) (p q : RealNumber) :
    Equal (weightedDot ring n w (fun i => ring.mul p (u i)) (fun i => ring.mul q (v i)))
      (ring.mul (ring.mul p q) (weightedDot ring n w u v)) :=
  ringLaws.trans (RangeRing.sum_congr ring ringLaws _ _ (fun i => prove ring ringLaws
      (.cons (w i) (.cons p (.cons (u i) (.cons q (.cons (v i) (.nil ring))))))
      (e0.mul ((e1.mul e2).mul (e3.mul e4))) ((e1.mul e3).mul (e0.mul (e2.mul e4))) rfl) n)
    (RangeBilinear.sum_mul_left ring ringLaws (ring.mul p q)
      (fun i => ring.mul (w i) (ring.mul (u i) (v i))) n)

/-- The columns have the inner product one with themselves and zero with each other. -/
theorem dot_columns {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (weightedDot ring n (realWeights w) (fun k => eigenvectorMatrix L k i)
      (fun k => eigenvectorMatrix L k j)) (identity ring i j) :=
  let l := ringLaws.toCommSemiringLaws
  let b := memberAt zeroMember L
  have inside : ∀ {k : Nat}, Nat.lt k n → Nat.lt k L.length := fun hk =>
    Eq.subst (motive := Nat.lt _) h.length_eq.symm hk
  have mem : ∀ i, Nat.lt i n → List.Mem (b i) L := fun i hi =>
    mem_memberAt zeroMember L i (inside hi)
  have apart : ∀ {i j : Nat}, Nat.lt i j → Nat.lt j n →
      Equal (weightedDot ring n (realWeights w) (b i).snd.vector (b j).snd.vector) ring.zero :=
    fun lt hj => pairwise_memberAt zeroMember h.orthogonal _ _ lt (inside hj)
  ringLaws.trans (dot_scaled n (realWeights w) (b i).snd.vector (b j).snd.vector
      (squareRoot (b i).snd.scale) (squareRoot (b j).snd.scale)) ((Nat.lt_trichotomy i j).elim
    (fun lt => ringLaws.trans (l.mul_of_right_zero _ (apart lt hj))
      (ringLaws.symm (Determinant.identity_ne ringLaws
        (fun e => Nat.lt_irrefl j (Eq.subst (motive := fun i => Nat.lt i j) e lt)))))
    (fun rest => rest.elim
      (fun e => Eq.subst (motive := fun j => Equal (ring.mul
            (ring.mul (squareRoot (b i).snd.scale) (squareRoot (b j).snd.scale))
            (weightedDot ring n (realWeights w) (b i).snd.vector (b j).snd.vector))
          (identity ring i j)) e
        (ringLaws.trans (ringLaws.mul_congr (h.root_square pos (mem i hi)) (ringLaws.refl _))
          (ringLaws.trans (h.scale_mul_self (mem i hi))
            (ringLaws.symm (Determinant.identity_self ringLaws i)))))
      (fun lt => ringLaws.trans (l.mul_of_right_zero _ (ringLaws.trans
          (RangeMatrix.weightedDot_comm ringLaws n _ _ _) (apart lt hi)))
        (ringLaws.symm (Determinant.identity_ne ringLaws
          (fun e => Nat.lt_irrefl j (Eq.subst (motive := fun i => Nat.lt j i) e lt)))))))

private theorem sum_columns (g : Prod RealNumber (ScaledVector RealNumber) → RealNumber)
    (i j : Nat) : Equal (ring.toCommSemiringOps.sum (fun k => ring.mul
        (ring.mul (eigenvectorMatrix L i k) (g (memberAt zeroMember L k)))
        (weightedTranspose w (eigenvectorMatrix L) k j)) n)
      (sumOver ring L (fun b => ring.mul (g b) (ring.mul b.snd.scale
        (ring.mul (b.snd.vector i) (ring.mul (realWeights w j) (b.snd.vector j)))))) :=
  let f : Prod RealNumber (ScaledVector RealNumber) → RealNumber := fun b =>
    ring.mul (ring.mul (unitVector b.snd i) (g b)) (ring.mul (realWeights w j) (unitVector b.snd j))
  have places : Equal (ring.toCommSemiringOps.sum (fun k => f (memberAt zeroMember L k)) n)
      (sumOver ring L f) :=
    Eq.subst (motive := fun n => Equal (ring.toCommSemiringOps.sum
      (fun k => f (memberAt zeroMember L k)) n) (sumOver ring L f)) h.length_eq
      (sum_memberAt ringLaws zeroMember L f)
  ringLaws.trans places (sumOver_congr ringLaws (fun b hb =>
    let q := squareRoot b.snd.scale
    ringLaws.trans (prove ring ringLaws (.cons q (.cons (b.snd.vector i) (.cons (g b)
        (.cons (realWeights w j) (.cons (b.snd.vector j) (.nil ring))))))
        (((e0.mul e1).mul e2).mul (e3.mul (e0.mul e4)))
        (e2.mul ((e0.mul e0).mul (e1.mul (e3.mul e4)))) rfl)
      (ringLaws.mul_congr (ringLaws.refl (g b)) (ringLaws.mul_congr (h.root_square pos hb)
        (ringLaws.refl _)))))

/-- The product of the matrix of the eigenvectors with its weighted transpose is the identity. -/
theorem product_weightedTranspose {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (product ring n (eigenvectorMatrix L) (weightedTranspose w (eigenvectorMatrix L)) i j)
      (identity ring i j) :=
  ringLaws.trans (RangeRing.sum_congr ring ringLaws _ _ (fun _ => ringLaws.mul_congr
      (ringLaws.symm (ringLaws.mul_one _)) (ringLaws.refl _)) n)
    (ringLaws.trans (h.sum_columns pos (fun _ => ring.one) i j)
      (ringLaws.trans (sumOver_congr ringLaws (fun _ _ => ringLaws.one_mul _))
        (ringLaws.symm (ringLaws.trans (h.resolution.resolves i j hi hj)
          (ringLaws.toCommSemiringLaws.of_eq (CoeffList.sumOver_map ring Prod.snd L
            (fun v : ScaledVector RealNumber => ring.mul v.scale
              (ring.mul (v.vector i) (ring.mul (realWeights w j) (v.vector j))))))))))

/-- The product of the weighted transpose with the matrix of the eigenvectors is the identity. -/
theorem weightedTranspose_product {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (product ring n (weightedTranspose w (eigenvectorMatrix L)) (eigenvectorMatrix L) i j)
      (identity ring i j) :=
  ringLaws.trans (RangeRing.sum_congr ring ringLaws _ _ (fun _ => ringLaws.mul_assoc _ _ _) n)
    (h.dot_columns pos hi hj)

/-- The matrix is the product of the matrix of the eigenvectors, the diagonal matrix of the
eigenvalues and the weighted transpose. -/
theorem realMatrix_eq_product {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (realMatrix m i j) (product ring n
      (product ring n (eigenvectorMatrix L) (eigenvalueMatrix n m))
      (weightedTranspose w (eigenvectorMatrix L)) i j) :=
  have entry : ∀ k, Eq (coeff ring.toCommSemiringOps (eigenvalueList n m) k)
      (memberAt zeroMember L k).fst := fun k =>
    Eq.subst (motive := fun K => Eq (coeff ring.toCommSemiringOps K k)
      (memberAt zeroMember L k).fst) h.values
      (CoeffList.coeff_map_memberAt zeroMember Prod.fst rfl L k)
  ringLaws.trans (realMatrix_eq_sumOver h.scales h.resolution hi hj)
    (ringLaws.trans (ringLaws.symm (h.sum_columns pos Prod.fst i j))
      (ringLaws.toCommSemiringLaws.sum_congr n (fun k hk => ringLaws.mul_congr
        (ringLaws.symm (ringLaws.trans (RangeMatrix.product_diagonal ringLaws n
            (eigenvectorMatrix L) (coeff ring.toCommSemiringOps (eigenvalueList n m)) i hk)
          (ringLaws.mul_congr (ringLaws.refl _) (ringLaws.toCommSemiringLaws.of_eq (entry k)))))
        (ringLaws.refl _))))

end IsEigenbasis

/-- **Diagonal form for positive weights.** Let a rational matrix of size `n` be symmetric for the
positive weights `w`. Let `Q` be the matrix of the computed eigenvectors, `D` the diagonal matrix of
the eigenvalues and `T` the transpose of `Q` with the columns multiplied by the weights. Then `T Q`
and `Q T` are the identity, and the matrix is `Q D T`. -/
theorem diagonal_form_of_symmetricFor {n : Nat} {w : Nat → FiniteRatio}
    {m : Nat → Nat → FiniteRatio} (pos : PositiveWeights n w)
    (sym : SymmetricFor rationalRing n w m) :
    let Q := eigenvectorMatrix (eigenbasis n w m)
    let D := eigenvalueMatrix n m
    let T := weightedTranspose w Q
    ∀ i j, Nat.lt i n → Nat.lt j n →
      And (Equal (product ring n T Q i j) (identity ring i j))
        (And (Equal (product ring n Q T i j) (identity ring i j))
          (Equal (realMatrix m i j) (product ring n (product ring n Q D) T i j))) :=
  fun _ _ hi hj =>
    have basis := isEigenbasis_eigenbasis pos sym
    ⟨basis.weightedTranspose_product pos hi hj, basis.product_weightedTranspose pos hi hj,
      basis.realMatrix_eq_product pos hi hj⟩

/-- **Diagonal form of a symmetric matrix.** For a symmetric rational matrix of size `n` let `Q` be
the matrix whose columns are the computed eigenvectors, divided by the square roots of their inner
products with themselves. Let `D` be the diagonal matrix of the eigenvalues and `T` the transpose of
`Q`. Then `T Q` and `Q T` are the identity, so that `Q` is orthogonal, and the matrix is
`Q D T`. -/
theorem diagonal_form_of_isSymmetric {n : Nat} {m : Nat → Nat → FiniteRatio}
    (h : IsSymmetric rationalRing n m) :
    let Q := eigenvectorMatrix (eigenbasis n unitWeights m)
    let D := eigenvalueMatrix n m
    let T := fun i j => Q j i
    ∀ i j, Nat.lt i n → Nat.lt j n →
      And (Equal (product ring n T Q i j) (identity ring i j))
        (And (Equal (product ring n Q T i j) (identity ring i j))
          (Equal (realMatrix m i j) (product ring n (product ring n Q D) T i j))) :=
  fun i j hi hj =>
    let Q := eigenvectorMatrix (eigenbasis n unitWeights m)
    have main := diagonal_form_of_symmetricFor (positiveWeights_one n)
      ((isSymmetric_iff_symmetricFor_one rationalRingLaws n m).mp h) i j hi hj
    have plain : ∀ a b, Equal (weightedTranspose unitWeights Q a b) (Q b a) := fun a b =>
      ringLaws.one_mul (Q b a)
    have left : ∀ M : Nat → Nat → RealNumber, Equal
        (product ring n M (weightedTranspose unitWeights Q) i j)
        (product ring n M (fun i j => Q j i) i j) := fun _ =>
      RangeMatrix.product_congr_of_lt ringLaws n (fun _ _ => ringLaws.refl _) (fun k _ => plain k j)
    ⟨ringLaws.trans (ringLaws.symm (RangeMatrix.product_congr_of_lt ringLaws n
        (fun k _ => plain i k) (fun _ _ => ringLaws.refl _))) main.left,
      ringLaws.trans (ringLaws.symm (left Q)) main.right.left,
      ringLaws.trans main.right.right (left _)⟩

end Omega.RationalMatrix
