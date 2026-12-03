/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Matrix.LagrangeSchur.RationalFiniteGramEnergy

/-!
Omega original.

Unnormalized finite Laurent Gram energy.
Weights are real rational FiniteRatio values; nodes use the existing RatQuadPoly
(0,-1) carrier. Negative features are powers of conjugated nodes, independently
of the positive features. No identity for arbitrary complex test weights is asserted.
The zero-frequency term is retained. Empty samples and empty frequency bands are
included. There is no division by 4m and no unit-node premise in this algebraic identity.
Interpreting conjugated nodes as negative powers requires their separate unit witness.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentGramEnergy

open Polynomial RationalFiniteGramEnergy

def positiveMoment (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n h : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  moment w (fun i => QuadPoly.pow rationalRing (z i) h) n

def negativeMoment (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n h : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  moment w (fun i => QuadPoly.pow rationalRing (QuadPoly.conj rationalRing (z i)) h) n

def positiveKernel (z : Nat → RatQuadPoly Int.zero Int.one.neg) (h i j : Nat) : FiniteRatio :=
  (QuadPoly.pow rationalRing
    (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing (z i)) (z j)) h).scalar

def negativeKernel (z : Nat → RatQuadPoly Int.zero Int.one.neg) (h i j : Nat) : FiniteRatio :=
  (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing
    (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing (z i)) (z j))) h).scalar

def bandKernel (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i j : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add
    (fun t => (positiveKernel z t.succ i j).add (negativeKernel z t.succ i j)) m

def laurentKernel (A epsilon : FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (m i j : Nat) : FiniteRatio :=
  (A.add (bandKernel z m i j)).sub
    (epsilon.mul ((positiveKernel z m.succ i j).add (negativeKernel z m.succ i j)))

private theorem pow_congr {x y : RatQuadPoly Int.zero Int.one.neg}
    (h : QuadPoly.Equivalent rationalRing x y) (k : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing x k) (QuadPoly.pow rationalRing y k) :=
  Nat.rec (motive := fun k =>
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing x k) (QuadPoly.pow rationalRing y k))
    (QuadPoly.refl rationalRingLaws (QuadPoly.one rationalRing))
    (fun _ ih => QuadPoly.mul_congr rationalRingLaws h ih) k

private theorem conjugate_one :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.one rationalRing) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.one rationalRing) :=
  And.intro
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl rationalRing.one)
        (rationalRingLaws.zero_mul rationalRing.zero))
      (rationalRingLaws.add_zero rationalRing.one))
    rationalRingLaws.neg_zero

private theorem conjugate_power (z : RatQuadPoly Int.zero Int.one.neg) (h : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing z h))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) h) :=
  Nat.rec (motive := fun h =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing z h))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) h))
    conjugate_one
    (fun h ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.conj_mul rationalRingLaws z (QuadPoly.pow rationalRing z h))
      (QuadPoly.mul_congr rationalRingLaws
        (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing z)) ih)) h

private theorem power_of_mul (x y : RatQuadPoly Int.zero Int.one.neg) (h : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing x y) h)
      (QuadPoly.mul rationalRing (QuadPoly.pow rationalRing x h) (QuadPoly.pow rationalRing y h)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  Nat.rec (motive := fun h =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing x y) h)
      (QuadPoly.mul rationalRing (QuadPoly.pow rationalRing x h) (QuadPoly.pow rationalRing y h)))
    (gl.symm (gl.mul_one gr.one))
    (fun h ih =>
      let vars := Variables.cons x (.cons y (.cons (QuadPoly.pow rationalRing x h)
        (.cons (QuadPoly.pow rationalRing y h) (Variables.nil gr))))
      gl.trans (gl.mul_congr (gl.refl (gr.mul x y)) ih)
        (prove gr gl vars (.mul (.mul e0 e1) (.mul e2 e3))
          (.mul (.mul e0 e2) (.mul e1 e3)) rfl)) h

private theorem positive_kernel_features (z : Nat → RatQuadPoly Int.zero Int.one.neg) (h i j : Nat) :
    (positiveKernel z h i j).Equivalent
      ((QuadPoly.mul rationalRing
        (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing (z i) h))
        (QuadPoly.pow rationalRing (z j) h)).scalar) :=
  (QuadPoly.trans rationalRingLaws
    (power_of_mul (QuadPoly.conj rationalRing (z i)) (z j) h)
    (QuadPoly.mul_congr rationalRingLaws
      (QuadPoly.symm rationalRingLaws (conjugate_power (z i) h))
      (QuadPoly.refl rationalRingLaws (QuadPoly.pow rationalRing (z j) h)))).left

theorem positive_energy (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n h : Nat) :
    (energy w (positiveKernel z h) n).Equivalent
      (QuadPoly.norm rationalRing (positiveMoment w z n h)) :=
  rationalRingLaws.trans
    (energy_congr w (positiveKernel z h)
      (fun i j => (QuadPoly.mul rationalRing
        (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing (z i) h))
        (QuadPoly.pow rationalRing (z j) h)).scalar)
      (positive_kernel_features z h) n)
    (rank_one w (fun i => QuadPoly.pow rationalRing (z i) h) n)

private theorem negative_kernel_features (z : Nat → RatQuadPoly Int.zero Int.one.neg) (h i j : Nat) :
    (negativeKernel z h i j).Equivalent
      (positiveKernel (fun t => QuadPoly.conj rationalRing (z t)) h i j) :=
  (pow_congr
    (QuadPoly.conj_mul rationalRingLaws (QuadPoly.conj rationalRing (z i)) (z j)) h).left

theorem negative_energy (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n h : Nat) :
    (energy w (negativeKernel z h) n).Equivalent
      (QuadPoly.norm rationalRing (negativeMoment w z n h)) :=
  rationalRingLaws.trans
    (energy_congr w (negativeKernel z h)
      (positiveKernel (fun t => QuadPoly.conj rationalRing (z t)) h)
      (negative_kernel_features z h) n)
    (positive_energy w (fun t => QuadPoly.conj rationalRing (z t)) n h)

/-- The constant coefficient multiplies the full zero-frequency norm; it is not discarded. -/
theorem constant_energy (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n : Nat) (A : FiniteRatio) :
    (energy w (fun _ _ => A) n).Equivalent
      (A.mul (QuadPoly.norm rationalRing (positiveMoment w z n Nat.zero))) :=
  rationalRingLaws.trans
    (energy_congr w (fun _ _ => A)
      (fun i j => A.mul (positiveKernel z Nat.zero i j))
      (fun _ _ => rationalRingLaws.symm (rationalRingLaws.mul_one A)) n)
    (rationalRingLaws.trans (energy_scale w A (positiveKernel z Nat.zero) n)
      (rationalRingLaws.mul_congr (rationalRingLaws.refl A) (positive_energy w z n Nat.zero)))

theorem band_energy (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n m : Nat) :
    (energy w (bandKernel z m) n).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (fun t =>
        (QuadPoly.norm rationalRing (positiveMoment w z n t.succ)).add
          (QuadPoly.norm rationalRing (negativeMoment w z n t.succ))) m) :=
  rationalRingLaws.trans
    (energy_sum w (fun t i j => (positiveKernel z t.succ i j).add (negativeKernel z t.succ i j)) n m)
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun t => rationalRingLaws.trans
        (energy_add w (positiveKernel z t.succ) (negativeKernel z t.succ) n)
        (rationalRingLaws.add_congr (positive_energy w z n t.succ) (negative_energy w z n t.succ))) m)

/-- The complete UNNORMALIZED finite Laurent energy identity, including M_0.
No unit-node condition or positivity claim is part of this purely algebraic theorem. -/
theorem laurent_energy (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n m : Nat) (A epsilon : FiniteRatio) :
    (energy w (laurentKernel A epsilon z m) n).Equivalent
      (((A.mul (QuadPoly.norm rationalRing (positiveMoment w z n Nat.zero))).add
        (sumRange FiniteRatio.zero FiniteRatio.add (fun t =>
          (QuadPoly.norm rationalRing (positiveMoment w z n t.succ)).add
            (QuadPoly.norm rationalRing (negativeMoment w z n t.succ))) m)).sub
        (epsilon.mul
          ((QuadPoly.norm rationalRing (positiveMoment w z n m.succ)).add
            (QuadPoly.norm rationalRing (negativeMoment w z n m.succ))))) :=
  rationalRingLaws.trans
    (energy_sub w
      (fun i j => A.add (bandKernel z m i j))
      (fun i j => epsilon.mul ((positiveKernel z m.succ i j).add (negativeKernel z m.succ i j))) n)
    (rationalRingLaws.sub_congr
      (rationalRingLaws.trans (energy_add w (fun _ _ => A) (bandKernel z m) n)
        (rationalRingLaws.add_congr (constant_energy w z n A) (band_energy w z n m)))
      (rationalRingLaws.trans
        (energy_scale w epsilon
          (fun i j => (positiveKernel z m.succ i j).add (negativeKernel z m.succ i j)) n)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl epsilon)
          (rationalRingLaws.trans
            (energy_add w (positiveKernel z m.succ) (negativeKernel z m.succ) n)
            (rationalRingLaws.add_congr (positive_energy w z n m.succ) (negative_energy w z n m.succ))))))

end Omega.LagrangeSchur.RationalLaurentGramEnergy
