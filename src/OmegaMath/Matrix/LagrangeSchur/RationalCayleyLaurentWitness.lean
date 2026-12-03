/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIntegerMoments
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentGramEnergy
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

The actual integer Cayley witness in the unnormalized Laurent Gram energy.
There are 2m+2 sample positions, with the existing weight at order 2m+1.
Both low-frequency bands, including the constant moment, vanish. The remaining
energy is minus epsilon times the two highest squared norms.
Conjugation is transported only for real rational weights. No assertion about
arbitrary complex test weights, a normalized energy, or strict negativity is made.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyLaurentWitness

open Polynomial
open RationalCayleyIdentifications

/-- The actual integer weights, embedded as real rational scalars. -/
def weights (m j : Nat) : FiniteRatio :=
  FiniteRatio.ofInt (RationalCayleyIntegerMoments.weight (m.add m).succ m j)

/-- The sample bound is exactly 2m+2, including both endpoints of the witness. -/
abbrev sampleCount (m : Nat) : Nat := (m.add m).succ.succ

/-- The Laurent positive moment is the existing actual integer-weight moment. -/
theorem positive_as_integer (m h : Nat) :
    Eq (RationalLaurentGramEnergy.positiveMoment (weights m) node (sampleCount m) h)
      (RationalCayleyIntegerMoments.moment (m.add m).succ m h) := rfl

private theorem conjugate_scalar (a : FiniteRatio) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.ofScalar rationalRing a) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing a) :=
  And.intro
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl a)
        (rationalRingLaws.zero_mul rationalRing.zero))
      (rationalRingLaws.add_zero a))
    rationalRingLaws.neg_zero

private theorem conjugate_congr {a b : RatQuadPoly Int.zero Int.one.neg}
    (h : QuadPoly.Equivalent rationalRing a b) :
    QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing a) (QuadPoly.conj rationalRing b) :=
  And.intro
    (rationalRingLaws.add_congr h.left
      (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.zero) h.right))
    (rationalRingLaws.neg_congr h.right)

private theorem conjugate_power (z : RatQuadPoly Int.zero Int.one.neg) (h : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing z h))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) h) :=
  Nat.rec (motive := fun h =>
    QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing z h))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) h))
    (conjugate_scalar FiniteRatio.one)
    (fun h ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.conj_mul rationalRingLaws z (QuadPoly.pow rationalRing z h))
      (QuadPoly.mul_congr rationalRingLaws
        (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing z)) ih)) h

private theorem conjugate_moment (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (RationalFiniteGramEnergy.moment w z n))
      (RationalFiniteGramEnergy.moment w (fun i => QuadPoly.conj rationalRing (z i)) n) :=
  Nat.rec (motive := fun n =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (RationalFiniteGramEnergy.moment w z n))
      (RationalFiniteGramEnergy.moment w (fun i => QuadPoly.conj rationalRing (z i)) n))
    (conjugate_scalar FiniteRatio.zero)
    (fun n ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.conj_add rationalRingLaws (RationalFiniteGramEnergy.moment w z n)
        (QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing (w n)) (z n)))
      (QuadPoly.add_congr rationalRingLaws ih
        (QuadPoly.trans rationalRingLaws
          (QuadPoly.conj_mul rationalRingLaws (QuadPoly.ofScalar rationalRing (w n)) (z n))
          (QuadPoly.mul_congr rationalRingLaws (conjugate_scalar (w n))
            (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing (z n))))))) n

/-- This conjugacy uses the real integer weights; it is not a complex-weight identity. -/
theorem negative_eq_conjugate_positive (m h : Nat) :
    QuadPoly.Equivalent rationalRing
      (RationalLaurentGramEnergy.negativeMoment (weights m) node (sampleCount m) h)
      (QuadPoly.conj rationalRing
        (RationalLaurentGramEnergy.positiveMoment (weights m) node (sampleCount m) h)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  gl.symm (gl.trans
    (conjugate_moment (weights m) (fun i => QuadPoly.pow rationalRing (node i) h) (sampleCount m))
    (RangeRing.sum_congr gr gl _ _
      (fun i => gl.mul_congr
        (gl.refl (QuadPoly.ofScalar rationalRing (weights m i)))
        (conjugate_power (node i) h)) (sampleCount m)))

/-- Every nonnegative low moment, encoded by h+rest, is zero for the actual weights. -/
theorem positive_low_zero (h rest : Nat) :
    QuadPoly.Equivalent rationalRing
      (RationalLaurentGramEnergy.positiveMoment (weights (h.add rest)) node
        (sampleCount (h.add rest)) h) (QuadPoly.zero rationalRing) :=
  RationalCayleyIntegerMoments.low_zero h rest

theorem negative_low_zero (h rest : Nat) :
    QuadPoly.Equivalent rationalRing
      (RationalLaurentGramEnergy.negativeMoment (weights (h.add rest)) node
        (sampleCount (h.add rest)) h) (QuadPoly.zero rationalRing) :=
  QuadPoly.trans rationalRingLaws (negative_eq_conjugate_positive (h.add rest) h)
    (QuadPoly.trans rationalRingLaws (conjugate_congr (positive_low_zero h rest))
      (conjugate_scalar FiniteRatio.zero))

/-- The positive highest moment is the actual proved nonzero integer-weight moment. -/
theorem positive_highest_ne_zero (m : Nat) :
    Not (QuadPoly.Equivalent rationalRing
      (RationalLaurentGramEnergy.positiveMoment (weights m) node (sampleCount m) m.succ)
      (QuadPoly.zero rationalRing)) :=
  RationalCayleyIntegerMoments.highest_ne_zero m

private theorem norm_zero :
    (QuadPoly.norm rationalRing (QuadPoly.zero rationalRing : RatQuadPoly Int.zero Int.one.neg)).Equivalent
      FiniteRatio.zero :=
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.zero rationalRing))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.mul_zero rationalRing.zero)
        (rationalRingLaws.mul_zero rationalRing.zero))
      (rationalRingLaws.add_zero rationalRing.zero))

private theorem norm_of_zero {z : RatQuadPoly Int.zero Int.one.neg}
    (h : QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing)) :
    (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.zero :=
  rationalRingLaws.trans (QuadPoly.norm_congr rationalRingLaws h) norm_zero

/-- A finite positive-frequency band vanishes from split-index zero certificates.
The proof carries the unused natural count; no ordering or predecessor API is needed. -/
private theorem band_zero_from_split (f : Nat → FiniteRatio) (m : Nat)
    (h : ∀ k rest : Nat, Eq (k.add rest) m → (f k).Equivalent FiniteRatio.zero) :
    (sumRange FiniteRatio.zero FiniteRatio.add (fun t => f t.succ) m).Equivalent FiniteRatio.zero :=
  Nat.rec (motive := fun n => ∀ rest : Nat, Eq (n.add rest) m →
    (sumRange FiniteRatio.zero FiniteRatio.add (fun t => f t.succ) n).Equivalent FiniteRatio.zero)
    (fun _ _ => rationalRingLaws.refl FiniteRatio.zero)
    (fun n ih rest index =>
      have shifted : Eq (n.add rest.succ) m :=
        (Nat.add_succ n rest).trans ((Nat.succ_add n rest).symm.trans index)
      rationalRingLaws.trans
        (rationalRingLaws.add_congr (ih rest.succ shifted) (h n.succ rest index))
        (rationalRingLaws.add_zero FiniteRatio.zero)) m Nat.zero (Nat.add_zero m)

/-- All constant and displayed low-band terms disappear for the actual finite sample.
The result is unnormalized and algebraic; epsilon is not required to be positive here. -/
theorem laurent_energy_after_low_band (m : Nat) (A epsilon : FiniteRatio) :
    (RationalFiniteGramEnergy.energy (weights m)
      (RationalLaurentGramEnergy.laurentKernel A epsilon node m) (sampleCount m)).Equivalent
      ((epsilon.mul
        ((QuadPoly.norm rationalRing
          (RationalLaurentGramEnergy.positiveMoment (weights m) node (sampleCount m) m.succ)).add
          (QuadPoly.norm rationalRing
            (RationalLaurentGramEnergy.negativeMoment (weights m) node (sampleCount m) m.succ))))).neg :=
  let pos := fun h => RationalLaurentGramEnergy.positiveMoment (weights m) node (sampleCount m) h
  let neg := fun h => RationalLaurentGramEnergy.negativeMoment (weights m) node (sampleCount m) h
  let band := fun h => (QuadPoly.norm rationalRing (pos h)).add (QuadPoly.norm rationalRing (neg h))
  have lowPos (h rest : Nat) (index : Eq (h.add rest) m) :
      QuadPoly.Equivalent rationalRing (pos h) (QuadPoly.zero rationalRing) :=
    Eq.subst (motive := fun degree => QuadPoly.Equivalent rationalRing
      (RationalLaurentGramEnergy.positiveMoment (weights degree) node (sampleCount degree) h)
      (QuadPoly.zero rationalRing)) index (positive_low_zero h rest)
  have lowNeg (h rest : Nat) (index : Eq (h.add rest) m) :
      QuadPoly.Equivalent rationalRing (neg h) (QuadPoly.zero rationalRing) :=
    Eq.subst (motive := fun degree => QuadPoly.Equivalent rationalRing
      (RationalLaurentGramEnergy.negativeMoment (weights degree) node (sampleCount degree) h)
      (QuadPoly.zero rationalRing)) index (negative_low_zero h rest)
  have bandZero :
      (sumRange FiniteRatio.zero FiniteRatio.add (fun t => band t.succ) m).Equivalent FiniteRatio.zero :=
    band_zero_from_split band m (fun h rest index => rationalRingLaws.trans
      (rationalRingLaws.add_congr (norm_of_zero (lowPos h rest index))
        (norm_of_zero (lowNeg h rest index)))
      (rationalRingLaws.add_zero FiniteRatio.zero))
  have constantZero : (A.mul (QuadPoly.norm rationalRing (pos Nat.zero))).Equivalent FiniteRatio.zero :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl A)
        (norm_of_zero (lowPos Nat.zero m (Nat.zero_add m))))
      (rationalRingLaws.mul_zero A)
  let highest := (QuadPoly.norm rationalRing (pos m.succ)).add (QuadPoly.norm rationalRing (neg m.succ))
  rationalRingLaws.trans
    (RationalLaurentGramEnergy.laurent_energy (weights m) node (sampleCount m) m A epsilon)
    (rationalRingLaws.trans
      (rationalRingLaws.sub_congr
        (rationalRingLaws.trans (rationalRingLaws.add_congr constantZero bandZero)
          (rationalRingLaws.add_zero FiniteRatio.zero))
        (rationalRingLaws.refl (epsilon.mul highest)))
      (rationalRingLaws.zero_add ((epsilon.mul highest).neg)))

end Omega.LagrangeSchur.RationalCayleyLaurentWitness
