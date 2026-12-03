/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.ReciprocalPowerNonzero
public import OmegaMath.Algebra.CayleyMomentWeights
public import OmegaMath.Matrix.LagrangeSchur.RationalAffineReciprocal

/-!
Omega original.

Highest moments on the existing rational-complex carrier RatQuadPoly (0,-1).
Actual conjugate powers and signed-binomial weighted highest moments are nonzero.
The node is conj(u)*inv(u), and weights use the canonical norm scalar.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyHighestMoment

open Polynomial SignedBinomial
open Omega.RationalAffineReciprocalSpecialization

def v (j : Nat) : RatQuadPoly Int.zero Int.one.neg := QuadPoly.conj rationalRing (u j)

def two : RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.add rationalRing (QuadPoly.one rationalRing) (QuadPoly.one rationalRing)

/-- The scalar 1/2, represented with positive denominator predecessor one. -/
def half : RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.ofScalar rationalRing (⟨Int.one, Nat.zero.succ⟩ : FiniteRatio)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Closed two-coordinate certificate; this is an actual inverse witness for two. -/
theorem two_mul_half :
    QuadPoly.Equivalent rationalRing (QuadPoly.mul rationalRing two half) (QuadPoly.one rationalRing) :=
  And.intro rfl rfl

/-- The actual conjugate of u_j=1-i*j agrees with 2-u_j, coordinatewise. -/
theorem conjugate_eq_complement (j : Nat) :
    QuadPoly.Equivalent rationalRing (v j) (QuadPoly.sub rationalRing two (u j)) :=
  let vars := Variables.cons (u j).linear (Variables.nil rationalRing)
  And.intro
    (prove rationalRing rationalRingLaws vars
      (.add .one (.mul .zero e0)) (.sub (.add .one .one) .one) rfl)
    (prove rationalRing rationalRingLaws vars
      (.neg e0) (.sub (.add .zero .zero) e0) rfl)

/-- This canonical norm identification follows directly from the existing mul_conj. -/
theorem weight_is_norm_scalar (j : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.mul rationalRing (u j) (v j))
      (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) :=
  QuadPoly.mul_conj rationalRingLaws (u j)

private theorem pow_congr (x y : RatQuadPoly Int.zero Int.one.neg)
    (h : QuadPoly.Equivalent rationalRing x y) (n : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing x n) (QuadPoly.pow rationalRing y n) :=
  Nat.rec (motive := fun n =>
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing x n) (QuadPoly.pow rationalRing y n))
    (QuadPoly.refl rationalRingLaws (QuadPoly.one rationalRing))
    (fun _ ih => QuadPoly.mul_congr rationalRingLaws h ih) n

/-- Actual B_n(q*conj(u)^n) is nonzero at every order and every natural offset. -/
theorem highest_conjugate_moment_ne_zero (n l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Not (QuadPoly.Equivalent rationalRing
      (SignedPascal.B gr (coefficient gr) n
        (fun j => QuadPoly.mul rationalRing (q j) (QuadPoly.pow rationalRing (v j) n)) l)
      (QuadPoly.zero rationalRing)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have complementNonzero :=
    ReciprocalPowerMoments.reciprocal_power_diagonal_ne_zero gr gl u q slope two half
      hu hq two_mul_half n l (reciprocal_sum_ne_zero n l)
  have transport :
      gr.eqv (SignedPascal.B gr (coefficient gr) n
        (fun j => QuadPoly.mul rationalRing (q j) (QuadPoly.pow rationalRing (v j) n)) l)
        (SignedPascal.B gr (coefficient gr) n
          (fun j => QuadPoly.mul rationalRing (q j)
            (QuadPoly.pow rationalRing (QuadPoly.sub rationalRing two (u j)) n)) l) :=
    SignedPascal.B_congr gr gl (coefficient gr) n _ _
      (fun j => gl.mul_congr (gl.refl (q j))
        (pow_congr (v j) (QuadPoly.sub rationalRing two (u j)) (conjugate_eq_complement j) n)) l
  fun hz => complementNonzero (gl.trans (gl.symm transport) hz)

/-- The actual signed-binomial weighted highest moment, at n=2m+1, is nonzero.
The displayed weight is (u*conj(u))^m and the displayed node is conj(u)*inv(u). -/
theorem weighted_highest_moment_ne_zero (m l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Not (QuadPoly.Equivalent rationalRing
      (SignedPascal.B gr (coefficient gr) (m.add m).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (u j) (v j)) m)
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) m.succ)) l)
      (QuadPoly.zero rationalRing)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have transport :
      gr.eqv (SignedPascal.B gr (coefficient gr) (m.add m).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (u j) (v j)) m)
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) m.succ)) l)
        (SignedPascal.B gr (coefficient gr) (m.add m).succ
          (fun j => QuadPoly.mul rationalRing (q j)
            (QuadPoly.pow rationalRing (v j) (m.add m).succ)) l) :=
    SignedPascal.B_congr gr gl (coefficient gr) (m.add m).succ _ _
      (fun j => CayleyMomentWeights.weighted_power gr gl (u j) (v j) (q j) (hq j) m) l
  fun hz => highest_conjugate_moment_ne_zero (m.add m).succ l
    (gl.trans (gl.symm transport) hz)

/-- The same nonzero moment with the weight expressed by the canonical norm scalar.
This does not yet identify that scalar with the integer expression 1+j*j. -/
theorem norm_weighted_highest_moment_ne_zero (m l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Not (QuadPoly.Equivalent rationalRing
      (SignedPascal.B gr (coefficient gr) (m.add m).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing
            (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) m)
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) m.succ)) l)
      (QuadPoly.zero rationalRing)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have transport :
      gr.eqv (SignedPascal.B gr (coefficient gr) (m.add m).succ
        (fun j => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (u j) (v j)) m)
          (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) m.succ)) l)
        (SignedPascal.B gr (coefficient gr) (m.add m).succ
          (fun j => QuadPoly.mul rationalRing
            (QuadPoly.pow rationalRing
              (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) m)
            (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) m.succ)) l) :=
    SignedPascal.B_congr gr gl (coefficient gr) (m.add m).succ _ _
      (fun j => gl.mul_congr
        (pow_congr (QuadPoly.mul rationalRing (u j) (v j))
          (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j)))
          (weight_is_norm_scalar j) m)
        (gl.refl (QuadPoly.pow rationalRing (QuadPoly.mul rationalRing (v j) (q j)) m.succ))) l
  fun hz => weighted_highest_moment_ne_zero m l (gl.trans transport hz)

end Omega.LagrangeSchur.RationalCayleyHighestMoment
