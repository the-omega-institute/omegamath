/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.CayleyMomentLowWeights
public import OmegaMath.Algebra.NaturalSignedBinomialMoments
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyHighestMoment

/-!
Omega original.

Actual rational-complex consumer of the existing low-weight cancellation.
For m=k+s, the signed-binomial order is 2m+1 and the transformed powers have
total exponent 2m. Both affine recurrences hold at every natural index.
Only nonnegative node powers are covered. Explicit integer weights and projective
Cayley coordinates are not identified, and no negative-power interface is added.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyLowMoments

open Polynomial SignedBinomial
open Omega.RationalAffineReciprocalSpecialization
open Omega.LagrangeSchur.RationalCayleyHighestMoment

/-- The actual conjugate sequence has increment minus the original slope. -/
theorem hv (j : Nat) :
    QuadPoly.Equivalent rationalRing (v j.succ)
      (QuadPoly.add rationalRing (v j) (QuadPoly.neg rationalRing slope)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let vars := Variables.cons two (.cons (u j) (.cons slope (Variables.nil gr)))
  gl.trans (conjugate_eq_complement j.succ)
    (gl.trans (gl.sub_congr (gl.refl two) (hu j))
      (gl.trans
        (prove gr gl vars (.sub e0 (.add e1 e2)) (.add (.sub e0 e1) (.neg e2)) rfl)
        (gl.add_congr (gl.symm (conjugate_eq_complement j)) (gl.refl (gr.neg slope)))))

private theorem pow_congr (x y : RatQuadPoly Int.zero Int.one.neg)
    (h : QuadPoly.Equivalent rationalRing x y) (n : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing x n) (QuadPoly.pow rationalRing y n) :=
  Nat.rec (motive := fun n =>
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing x n) (QuadPoly.pow rationalRing y n))
    (QuadPoly.refl rationalRingLaws (QuadPoly.one rationalRing))
    (fun _ ih => QuadPoly.mul_congr rationalRingLaws h ih) n

/-- An equality of natural counts, not a degree or ordering structure. -/
private theorem count_eq (k s : Nat) :
    Eq (s.add ((k.add k).add s)) ((k.add s).add (k.add s)) :=
  (congrArg s.add (Nat.add_assoc k k s)).trans
    ((Nat.add_assoc s k (k.add s)).symm.trans
      (congrArg (fun count : Nat => count.add (k.add s)) (Nat.add_comm s k)))

/-- At m=k+s and n=2m+1 the actual low weighted moment vanishes.
The raw weight is (u*conj(u))^m and the raw node is conj(u)*inv(u). -/
theorem weighted_low_moment_zero (k s l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (SignedPascal.B gr (coefficient gr) ((k.add s).add (k.add s)).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (u j) (v j)) (k.add s))
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) k)) l)
      (QuadPoly.zero rationalRing) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let polynomial := fun j =>
    QuadPoly.mul rationalRing (QuadPoly.pow rationalRing (u j) s)
      (QuadPoly.pow rationalRing (v j) ((k.add k).add s))
  have annihilated :
      gr.eqv (SignedPascal.B gr (coefficient gr) (s.add ((k.add k).add s)).succ polynomial l)
        gr.zero :=
    affine_bipow_sum_zero gr gl u v slope (gr.neg slope) hu hv s ((k.add k).add s) l
  have polynomialZero :
      gr.eqv (SignedPascal.B gr (coefficient gr) ((k.add s).add (k.add s)).succ polynomial l)
        gr.zero :=
    Eq.subst (motive := fun order =>
      gr.eqv (SignedPascal.B gr (coefficient gr) order polynomial l) gr.zero)
      (congrArg Nat.succ (count_eq k s)) annihilated
  gl.trans
    (SignedPascal.B_congr gr gl (coefficient gr) ((k.add s).add (k.add s)).succ _ polynomial
      (fun j => CayleyMomentLowWeights.weighted_low_power gr gl
        (u j) (v j) (q j) (hq j) k s) l)
    polynomialZero

/-- The same zero moment with its weight expressed by the canonical norm scalar.
The weights use the canonical quadratic norm. -/
theorem norm_weighted_low_moment_zero (k s l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (SignedPascal.B gr (coefficient gr) ((k.add s).add (k.add s)).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing
            (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) (k.add s))
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) k)) l)
      (QuadPoly.zero rationalRing) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have transport :
      gr.eqv (SignedPascal.B gr (coefficient gr) ((k.add s).add (k.add s)).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (u j) (v j)) (k.add s))
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) k)) l)
        (SignedPascal.B gr (coefficient gr) ((k.add s).add (k.add s)).succ
          (fun j => QuadPoly.mul rationalRing
            (QuadPoly.pow rationalRing
              (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) (k.add s))
            (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) k)) l) :=
    SignedPascal.B_congr gr gl (coefficient gr) ((k.add s).add (k.add s)).succ _ _
      (fun j => gl.mul_congr
        (pow_congr (QuadPoly.mul rationalRing (u j) (v j))
          (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j)))
          (weight_is_norm_scalar j) (k.add s))
        (gl.refl (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) k))) l
  gl.trans (gl.symm transport) (weighted_low_moment_zero k s l)

end Omega.LagrangeSchur.RationalCayleyLowMoments
