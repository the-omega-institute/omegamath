/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

The public sequence Cauchy theorem applied to finite range sums of products.
The internal sequence is built by Nat.rec on the existing Sequence carrier.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RangeComplexCauchy

private def pairs (a b : Nat → RatQuadPoly Int.zero Int.one.neg) : Nat →
    Sequence (ComplexGram.ComplexPair rationalRing) :=
  Nat.rec .nil (fun j previous => Sequence.cons
    (CoordinatePair.of (QuadPoly.conj rationalRing (a j)) (b j)) previous)

private theorem norm_conj (z : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing z)).Equivalent (QuadPoly.norm rationalRing z) :=
  let vars := Polynomial.Variables.cons z.scalar (.cons z.linear (Polynomial.Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.conj rationalRing z))
    (rationalRingLaws.trans
      (Polynomial.prove rationalRing rationalRingLaws vars
        (Polynomial.Expr.add
          (Polynomial.Expr.add Polynomial.e0 (.mul .zero Polynomial.e1)).square
          (Polynomial.Expr.neg Polynomial.e1).square)
        (Polynomial.Expr.add Polynomial.e0.square Polynomial.e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)))

private theorem innerSum_pairs (a b : Nat → RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    QuadPoly.Equivalent rationalRing (ComplexGram.innerSum rationalRing (pairs a b k))
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.mul rationalRing (a j) (b j)) k) :=
  Nat.rec (motive := fun k =>
    QuadPoly.Equivalent rationalRing (ComplexGram.innerSum rationalRing (pairs a b k))
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.mul rationalRing (a j) (b j)) k))
    (QuadPoly.refl rationalRingLaws (QuadPoly.zero rationalRing))
    (fun k ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.add_congr rationalRingLaws
        (QuadPoly.mul_congr rationalRingLaws (QuadPoly.conj_conj rationalRingLaws (a k))
          (QuadPoly.refl rationalRingLaws (b k))) ih)
      (QuadPoly.add_comm rationalRingLaws (QuadPoly.mul rationalRing (a k) (b k))
        (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
          (fun j => QuadPoly.mul rationalRing (a j) (b j)) k))) k

private theorem sumNorm_u_pairs (a b : Nat → RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    (ComplexGram.sumNorm rationalRing CoordinatePair.u (pairs a b k)).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (a j)) k) :=
  Nat.rec (motive := fun k =>
    (ComplexGram.sumNorm rationalRing CoordinatePair.u (pairs a b k)).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (a j)) k))
    (rationalRingLaws.refl FiniteRatio.zero)
    (fun k ih => rationalRingLaws.trans (rationalRingLaws.add_congr (norm_conj (a k)) ih)
      (rationalRingLaws.add_comm (QuadPoly.norm rationalRing (a k))
        (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (a j)) k))) k

private theorem sumNorm_v_pairs (a b : Nat → RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    (ComplexGram.sumNorm rationalRing CoordinatePair.v (pairs a b k)).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (b j)) k) :=
  Nat.rec (motive := fun k =>
    (ComplexGram.sumNorm rationalRing CoordinatePair.v (pairs a b k)).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (b j)) k))
    (rationalRingLaws.refl FiniteRatio.zero)
    (fun k ih => rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl (QuadPoly.norm rationalRing (b k))) ih)
      (rationalRingLaws.add_comm (QuadPoly.norm rationalRing (b k))
        (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (b j)) k))) k

/-- No nonzero or unit assumptions: norm is the canonical squared modulus. -/
theorem range_cauchy_schwarz (a b : Nat → RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    (QuadPoly.norm rationalRing
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.mul rationalRing (a j) (b j)) k)).Le
      ((sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (a j)) k).mul
        (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (b j)) k)) :=
  let inner := QuadPoly.norm rationalRing (ComplexGram.innerSum rationalRing (pairs a b k))
  let product := (ComplexGram.sumNorm rationalRing CoordinatePair.u (pairs a b k)).mul
    (ComplexGram.sumNorm rationalRing CoordinatePair.v (pairs a b k))
  let target := QuadPoly.norm rationalRing
    (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
      (fun j => QuadPoly.mul rationalRing (a j) (b j)) k)
  let bound := (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (a j)) k).mul
    (sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (b j)) k)
  have normEq : inner.Equivalent target := QuadPoly.norm_congr rationalRingLaws (innerSum_pairs a b k)
  have productEq : product.Equivalent bound :=
    rationalRingLaws.mul_congr (sumNorm_u_pairs a b k) (sumNorm_v_pairs a b k)
  have nonnegative : RatioNonneg (product.sub inner) :=
    (ratio_le_iff_nonneg_sub inner product).mp
      (ComplexGram.rational_cauchy_schwarz_norm (pairs a b k))
  ratio_le_of_gap target bound (product.sub inner)
    (rationalRingLaws.sub_congr (rationalRingLaws.symm productEq) (rationalRingLaws.symm normEq)) nonnegative

end Omega.LagrangeSchur.RangeComplexCauchy
