/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram
public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

The canonical squared norm of a sum of finitely many rational unit complex numbers
is bounded by the square of the natural number of positions. Counts and totals
are existing Sequence sums; the inequality is the public complex Cauchy theorem.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.UnitSequenceNormBound

/-- The ordinary rational scalar interpreting an existing natural count. -/
def scalarCount (n : Nat) : FiniteRatio := FiniteRatio.ofInt (Int.ofNat n)

/-- The existing quadratic-algebra sum, without a new carrier or fold. -/
def total (xs : Sequence (RatQuadPoly Int.zero Int.one.neg)) : RatQuadPoly Int.zero Int.one.neg :=
  xs.sum (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) (fun z => z)

private def paired (xs : Sequence (RatQuadPoly Int.zero Int.one.neg)) :
    Sequence (ComplexGram.ComplexPair rationalRing) :=
  Sequence.map (fun z => CoordinatePair.of (QuadPoly.one rationalRing) z) xs

private theorem scalarCount_add (m n : Nat) :
    ((scalarCount m).add (scalarCount n)).Equivalent (scalarCount (m.add n)) :=
  Eq.subst (motive := fun z : Int =>
    ((scalarCount m).add (scalarCount n)).Equivalent (FiniteRatio.ofInt z))
    (Int.ofNat_add_ofNat m n)
    (IntRatio.value_add_same (Int.ofNat m) (Int.ofNat n) Nat.zero.succ)

private theorem conjugate_one :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.one rationalRing : RatQuadPoly Int.zero Int.one.neg))
      (QuadPoly.one rationalRing) :=
  And.intro
    (Polynomial.prove rationalRing rationalRingLaws (Polynomial.Variables.nil rationalRing)
      (Polynomial.Expr.add .one (.mul .zero .zero)) .one rfl)
    rationalRingLaws.neg_zero

private theorem conjugate_one_mul (z : RatQuadPoly Int.zero Int.one.neg) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing (QuadPoly.one rationalRing)) z) z :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  gl.trans (gl.mul_congr conjugate_one (gl.refl z)) (gl.one_mul z)

private theorem innerSum_paired (xs : Sequence (RatQuadPoly Int.zero Int.one.neg)) :
    QuadPoly.Equivalent rationalRing (ComplexGram.innerSum rationalRing (paired xs)) (total xs) :=
  Sequence.rec (motive := fun xs =>
    QuadPoly.Equivalent rationalRing (ComplexGram.innerSum rationalRing (paired xs)) (total xs))
    (QuadPoly.refl rationalRingLaws (QuadPoly.zero rationalRing))
    (fun zAt _ ih => QuadPoly.add_congr rationalRingLaws (conjugate_one_mul (zAt .false)) ih) xs

private theorem sumNorm_u_paired (xs : Sequence (RatQuadPoly Int.zero Int.one.neg)) :
    (ComplexGram.sumNorm rationalRing CoordinatePair.u (paired xs)).Equivalent
      (scalarCount (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) xs)) :=
  Sequence.rec (motive := fun xs =>
    (ComplexGram.sumNorm rationalRing CoordinatePair.u (paired xs)).Equivalent
      (scalarCount (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) xs)))
    (rationalRingLaws.refl FiniteRatio.zero)
    (fun _ tail ih => rationalRingLaws.trans
      (rationalRingLaws.add_congr (QuadPoly.norm_one rationalRingLaws) ih)
      (scalarCount_add Nat.zero.succ
        (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) tail))) xs

private theorem sumNorm_v_paired (xs : Sequence (RatQuadPoly Int.zero Int.one.neg))
    (h : Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) xs) :
    (ComplexGram.sumNorm rationalRing CoordinatePair.v (paired xs)).Equivalent
      (scalarCount (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) xs)) :=
  Sequence.rec (motive := fun xs =>
    Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) xs →
    (ComplexGram.sumNorm rationalRing CoordinatePair.v (paired xs)).Equivalent
      (scalarCount (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) xs)))
    (fun _ => rationalRingLaws.refl FiniteRatio.zero)
    (fun _ tail ih h => rationalRingLaws.trans
      (rationalRingLaws.add_congr h.left (ih h.right))
      (scalarCount_add Nat.zero.succ
        (Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) tail))) xs h

/-- Empty sequences and repeated values are included; norm is the canonical squared modulus. -/
theorem unit_sum_norm_bound (xs : Sequence (RatQuadPoly Int.zero Int.one.neg))
    (h : Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) xs) :
    (QuadPoly.norm rationalRing (total xs)).Le
      ((scalarCount (Sequence.sum Nat.zero Nat.add
        (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) xs)).square) :=
  let ps := paired xs
  let inner := QuadPoly.norm rationalRing (ComplexGram.innerSum rationalRing ps)
  let product := (ComplexGram.sumNorm rationalRing CoordinatePair.u ps).mul
    (ComplexGram.sumNorm rationalRing CoordinatePair.v ps)
  let count := scalarCount (Sequence.sum Nat.zero Nat.add
    (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) xs)
  let result := QuadPoly.norm rationalRing (total xs)
  have normEq : inner.Equivalent result := QuadPoly.norm_congr rationalRingLaws (innerSum_paired xs)
  have productEq : product.Equivalent count.square :=
    rationalRingLaws.mul_congr (sumNorm_u_paired xs) (sumNorm_v_paired xs h)
  have nonnegative : RatioNonneg (product.sub inner) :=
    (ratio_le_iff_nonneg_sub inner product).mp (ComplexGram.rational_cauchy_schwarz_norm ps)
  have gap : (count.square.sub result).Equivalent (product.sub inner) :=
    rationalRingLaws.sub_congr (rationalRingLaws.symm productEq) (rationalRingLaws.symm normEq)
  ratio_le_of_gap result count.square (product.sub inner) gap nonnegative

end Omega.LagrangeSchur.UnitSequenceNormBound
