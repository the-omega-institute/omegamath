/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Spectral.Eigenbasis
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Pairwise

/-!
Omega original.

Coordinates for an orthogonal basis of eigenvectors. The basis of a matrix of size `n` has `n`
members, and the inner product of each member with itself is positive. Every real vector `u` is the
combination of the members `v` with the coefficients `⟨v, u⟩ / ⟨v, v⟩`, and no other coefficients
give `u`. In these coordinates the quadratic form `⟨u, m u⟩` is the sum of the numbers
`x ⟨v, u⟩ ^ 2 / ⟨v, v⟩`, where `x` is the eigenvalue of `v`.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open CoeffList (sumOver sumOver_congr)
open RatioInterval.Sequence (RealNumber Precedes)
open RatioInterval.Sequence.RealNumber (ring ringLaws Equal precedes_zero_of_mul_eq_one)
open RangeMatrix (SymmetricFor ScaledVector IsOrthogonalResolution weightedDot apply identity
  trace)
open Determinant (ScalesBy)
open Polynomial (prove e0 e1 e2 e3)

/-- **The entries in the coordinates of the basis.** If the projections to the eigenvectors of a
list add up to the identity, then each entry of the matrix is a sum over the list. The term of the
eigenvector `v` with the eigenvalue `x` is `x v i (w j v j) / ⟨v, v⟩`. -/
theorem realMatrix_eq_sumOver {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
    {L : List (Prod RealNumber (ScaledVector RealNumber))}
    (scales : ∀ b : Prod RealNumber (ScaledVector RealNumber), List.Mem b L →
      ScalesBy ring n (realMatrix m) b.fst b.snd.vector)
    (h : IsOrthogonalResolution ring n (realWeights w) (identity ring) (List.map Prod.snd L))
    {i j : Nat} (hi : Nat.lt i n) (hj : Nat.lt j n) :
    Equal (realMatrix m i j) (sumOver ring L (fun b => ring.mul b.fst (ring.mul b.snd.scale
      (ring.mul (b.snd.vector i) (ring.mul (realWeights w j) (b.snd.vector j)))))) :=
  let Basis := Prod RealNumber (ScaledVector RealNumber)
  let l := ringLaws.toCommSemiringLaws
  let W := realWeights w
  let M := realMatrix m
  have split : ∀ k, Nat.lt k n → Equal (identity ring k j) (sumOver ring L (fun b =>
      ring.mul b.snd.scale (ring.mul (b.snd.vector k) (ring.mul (W j) (b.snd.vector j))))) :=
    fun k hk => ringLaws.trans (h.resolves k j hk hj)
      (l.of_eq (CoeffList.sumOver_map ring Prod.snd L (fun v : ScaledVector RealNumber =>
        ring.mul v.scale (ring.mul (v.vector k) (ring.mul (W j) (v.vector j))))))
  ringLaws.trans (ringLaws.symm (Determinant.product_identity ringLaws n M i hj))
    (ringLaws.trans (l.sum_congr n (fun k hk => ringLaws.trans
        (ringLaws.mul_congr (ringLaws.refl _) (split k hk))
        (ringLaws.symm (CoeffList.sumOver_mul_left ringLaws L _ _))))
      (ringLaws.trans (ringLaws.symm (CoeffList.sumOver_sum ringLaws L (fun (b : Basis) k =>
          ring.mul (M i k) (ring.mul b.snd.scale (ring.mul (b.snd.vector k)
            (ring.mul (W j) (b.snd.vector j))))) n))
        (sumOver_congr ringLaws (fun b hb =>
          let c := ring.mul (W j) (b.snd.vector j)
          ringLaws.trans (RangeRing.sum_congr ring ringLaws _ _ (fun k => prove ring ringLaws
              (.cons (M i k) (.cons b.snd.scale (.cons (b.snd.vector k) (.cons c (.nil ring)))))
              (e0.mul (e1.mul (e2.mul e3))) ((e1.mul e3).mul (e0.mul e2)) rfl) n)
            (ringLaws.trans (RangeBilinear.sum_mul_left ring ringLaws (ring.mul b.snd.scale c)
                (fun k => ring.mul (M i k) (b.snd.vector k)) n)
              (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _) (scales b hb i hi))
                (prove ring ringLaws (.cons b.snd.scale (.cons c (.cons b.fst
                    (.cons (b.snd.vector i) (.nil ring)))))
                  ((e0.mul e1).mul (e2.mul e3)) (e2.mul (e0.mul (e3.mul e1))) rfl)))))))

namespace IsEigenbasis

variable {n : Nat} {w : Nat → FiniteRatio} {m : Nat → Nat → FiniteRatio}
variable {L : List (Prod RealNumber (ScaledVector RealNumber))} (h : IsEigenbasis n w m L)
include h

/-- The basis has as many members as the size of the matrix. -/
theorem length_eq : Eq L.length n :=
  have one : Equal (trace ring n (identity ring)) (ring.toCommSemiringOps.nsmul n ring.one) :=
    Nat.rec (motive := fun n => Equal (trace ring n (identity ring))
        (ring.toCommSemiringOps.nsmul n ring.one)) (ringLaws.refl _)
      (fun n ih => ringLaws.add_congr ih (Determinant.identity_self ringLaws n)) n
  (List.length_map _).symm.trans (eq_of_real_nsmul_one
    (ringLaws.trans (ringLaws.symm (h.resolution.trace_eq ringLaws)) one))

/-- The number that comes with a member is an eigenvalue. -/
theorem isEigenvalue {b : Prod RealNumber (ScaledVector RealNumber)} (hb : List.Mem b L) :
    IsEigenvalue n m b.fst.val :=
  RatioPolynomial.isRoot_of_mem_repeatedRoots (charpoly_ne_zero n m)
    (Eq.subst (motive := List.Mem b.fst) h.values (List.mem_map.mpr ⟨b, hb, rfl⟩))

/-- The members are pairwise orthogonal. -/
theorem orthogonal : List.Pairwise (fun b d : Prod RealNumber (ScaledVector RealNumber) =>
    Equal (weightedDot ring n (realWeights w) b.snd.vector d.snd.vector) ring.zero) L :=
  List.pairwise_map.mp h.resolution.orthogonal

/-- The scale of a member is the inverse of its inner product with itself. -/
theorem scale_mul_self {b : Prod RealNumber (ScaledVector RealNumber)} (hb : List.Mem b L) :
    Equal (ring.mul b.snd.scale (weightedDot ring n (realWeights w) b.snd.vector b.snd.vector))
      ring.one :=
  h.resolution.unit b.snd (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-- The inner product of a member with itself and its inverse are positive. -/
theorem precedes_self (pos : PositiveWeights n w)
    {b : Prod RealNumber (ScaledVector RealNumber)} (hb : List.Mem b L) :
    And (Precedes ring.zero.val
        (weightedDot ring n (realWeights w) b.snd.vector b.snd.vector).val)
      (Precedes ring.zero.val b.snd.scale.val) :=
  precedes_zero_of_mul_eq_one (ringLaws.trans (ringLaws.mul_comm _ _) (h.scale_mul_self hb))
    (atMost_zero_weightedDot_self pos b.snd.vector)

/-- No member is zero: an entry is smaller or greater than zero. -/
theorem hasNonzeroEntry (pos : PositiveWeights n w)
    {b : Prod RealNumber (ScaledVector RealNumber)} (hb : List.Mem b L) :
    HasNonzeroEntry n b.snd.vector :=
  (precedes_weightedDot_self_iff pos b.snd.vector).mp (h.precedes_self pos hb).left

/-- **Combinations of eigenvectors.** Every real vector `u` is the combination of the members `v`
with the coefficients `⟨v, u⟩ / ⟨v, v⟩`. -/
theorem combination (u : Nat → RealNumber) {i : Nat} (hi : Nat.lt i n) :
    Equal (u i) (sumOver ring L (fun b => ring.mul (ring.mul b.snd.scale
      (weightedDot ring n (realWeights w) b.snd.vector u)) (b.snd.vector i))) :=
  ringLaws.trans (h.resolution.combination ringLaws u hi)
    (ringLaws.toCommSemiringLaws.of_eq (CoeffList.sumOver_map ring Prod.snd L
      (fun v : ScaledVector RealNumber => ring.mul (ring.mul v.scale
        (weightedDot ring n (realWeights w) v.vector u)) (v.vector i))))

/-- The inner product of two real vectors in the coordinates of the basis. -/
theorem weightedDot_eq (u v : Nat → RealNumber) :
    Equal (weightedDot ring n (realWeights w) u v) (sumOver ring L (fun b => ring.mul b.snd.scale
      (ring.mul (weightedDot ring n (realWeights w) b.snd.vector u)
        (weightedDot ring n (realWeights w) b.snd.vector v)))) :=
  ringLaws.trans (h.resolution.weightedDot_eq ringLaws u v)
    (ringLaws.toCommSemiringLaws.of_eq (CoeffList.sumOver_map ring Prod.snd L
      (fun d : ScaledVector RealNumber => ring.mul d.scale
        (ring.mul (weightedDot ring n (realWeights w) d.vector u)
          (weightedDot ring n (realWeights w) d.vector v)))))

/-- **Only one combination.** If a real vector `u` is the combination of the members `v` with the
coefficients `c v`, then each `c v` is `⟨v, u⟩ / ⟨v, v⟩`. -/
theorem coefficient_eq {u : Nat → RealNumber}
    {c : Prod RealNumber (ScaledVector RealNumber) → RealNumber}
    (e : ∀ i, Nat.lt i n → Equal (u i)
      (sumOver ring L (fun b => ring.mul (c b) (b.snd.vector i))))
    {b : Prod RealNumber (ScaledVector RealNumber)} (hb : List.Mem b L) :
    Equal (c b) (ring.mul b.snd.scale (weightedDot ring n (realWeights w) b.snd.vector u)) :=
  let D := weightedDot ring n (realWeights w)
  let Basis := Prod RealNumber (ScaledVector RealNumber)
  let l := ringLaws.toCommSemiringLaws
  let g : Basis → Basis → RealNumber := fun d b => ring.mul (c d) (D b.snd.vector d.snd.vector)
  have expand : Equal (D b.snd.vector u) (sumOver ring L (fun d => g d b)) :=
    ringLaws.trans (l.sum_congr n (fun i hi => ringLaws.trans
        (ringLaws.trans (ringLaws.symm (ringLaws.mul_assoc _ _ _))
          (ringLaws.mul_congr (ringLaws.refl _) (e i hi)))
        (ringLaws.symm (CoeffList.sumOver_mul_left ringLaws L _ _))))
      (ringLaws.trans (ringLaws.symm (CoeffList.sumOver_sum ringLaws L
          (fun (d : Basis) i => ring.mul (ring.mul (realWeights w i) (b.snd.vector i))
            (ring.mul (c d) (d.snd.vector i))) n))
        (sumOver_congr ringLaws (fun d _ => ringLaws.trans
          (RangeRing.sum_congr ring ringLaws _ _ (fun i => prove ring ringLaws
            (.cons (realWeights w i) (.cons (b.snd.vector i) (.cons (c d)
              (.cons (d.snd.vector i) (.nil ring)))))
            ((e0.mul e1).mul (e2.mul e3)) (e2.mul (e0.mul (e1.mul e3))) rfl) n)
          (RangeBilinear.sum_mul_left ring ringLaws (c d) _ n))))
  have pairs : List.Pairwise (fun b d : Basis => And (Equal (g b d) ring.zero)
      (Equal (g d b) ring.zero)) L :=
    List.Pairwise.imp (fun z => ⟨l.mul_of_right_zero _ (ringLaws.trans
        (RangeMatrix.weightedDot_comm ringLaws n _ _ _) z), l.mul_of_right_zero _ z⟩) h.orthogonal
  have single : Equal (D b.snd.vector u) (g b b) :=
    ringLaws.trans expand (CoeffList.sumOver_single ringLaws (g := g) pairs hb)
  ringLaws.symm (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _) single)
    (ringLaws.trans (prove ring ringLaws (.cons b.snd.scale (.cons (c b)
          (.cons (D b.snd.vector b.snd.vector) (.nil ring))))
        (e0.mul (e1.mul e2)) (e1.mul (e0.mul e2)) rfl)
      (ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _) (h.scale_mul_self hb))
        (ringLaws.mul_one _))))

/-- **The quadratic form in the coordinates of the basis.** The inner product of `u` with the
product of the matrix and `u` is the sum of the numbers `x ⟨v, u⟩ ^ 2 / ⟨v, v⟩` over the members `v`
with their eigenvalues `x`. -/
theorem weightedDot_apply_eq (sym : SymmetricFor rationalRing n w m) (u : Nat → RealNumber) :
    Equal (weightedDot ring n (realWeights w) u (apply ring n (realMatrix m) u))
      (sumOver ring L (fun b => ring.mul b.fst (ring.mul b.snd.scale
        (ring.mul (weightedDot ring n (realWeights w) b.snd.vector u)
          (weightedDot ring n (realWeights w) b.snd.vector u))))) :=
  let D := weightedDot ring n (realWeights w)
  ringLaws.trans (h.weightedDot_eq u _) (sumOver_congr ringLaws (fun b hb =>
    have moved : Equal (D b.snd.vector (apply ring n (realMatrix m) u))
        (ring.mul b.fst (D b.snd.vector u)) :=
      ringLaws.trans (SymmetricFor.weightedDot_apply ringLaws (symmetricFor_realMatrix sym) _ _)
        (ringLaws.trans (RangeMatrix.weightedDot_comm ringLaws n _ _ _)
          (ringLaws.trans (RangeMatrix.weightedDot_apply_of_scales ringLaws (h.scales b hb) _ u)
            (ringLaws.mul_congr (ringLaws.refl _)
              (RangeMatrix.weightedDot_comm ringLaws n _ _ _))))
    ringLaws.trans (ringLaws.mul_congr (ringLaws.refl _)
        (ringLaws.mul_congr (ringLaws.refl _) moved))
      (prove ring ringLaws (.cons b.snd.scale (.cons (D b.snd.vector u) (.cons b.fst (.nil ring))))
        (e0.mul (e1.mul (e2.mul e1))) (e2.mul (e0.mul (e1.mul e1))) rfl)))

end IsEigenbasis

end Omega.RationalMatrix
