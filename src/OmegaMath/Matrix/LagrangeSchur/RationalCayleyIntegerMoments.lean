/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIntegerWeights
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyLowMoments

/-!
Omega original.

Actual integer-weight moments using the existing finite range sum.
The conventional weight uses local index j throughout. At a nonzero offset l,
the signed binomial coefficient still uses j, while its norm base uses l+j.
Only the explicitly shifted weight is used in the general-offset theorem.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyIntegerMoments

open Polynomial SignedBinomial
open Omega.RationalAffineReciprocalSpecialization
open Omega.LagrangeSchur.RationalCayleyIdentifications
open Omega.LagrangeSchur.RationalCayleyIntegerWeights

/-- The conventional closed integer weight, for nodes indexed from zero. -/
def weight (n m j : Nat) : Int :=
  ((intRing.powNat Int.one.neg j).mul (Int.ofNat (Nat.choose n j))).mul
    (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m)

/-- Local signed-binomial index j, but the node/norm index is l+j. -/
def shiftedWeight (n m l j : Nat) : Int :=
  ((intRing.powNat Int.one.neg j).mul (Int.ofNat (Nat.choose n j))).mul
    (intRing.powNat (Int.one.add (Int.square (Int.ofNat (l.add j)))) m)

/-- A transparent abbreviation for the existing finite sum, not a new fold. -/
abbrev moment (n m power : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun j => QuadPoly.mul rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (weight n m j)))
      (QuadPoly.pow rationalRing (node j) power)) n.succ

abbrev shiftedMoment (n m power l : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun j => QuadPoly.mul rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (shiftedWeight n m l j)))
      (QuadPoly.pow rationalRing (node (l.add j)) power)) n.succ

private theorem scalar_congr {a b : Int} (h : Eq a b) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt b)) :=
  Eq.subst (motive := fun z =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt z))) h
    (QuadPoly.refl rationalRingLaws (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a)))

private theorem scalar_product (a b : Int) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a))
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt b)) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (a.mul b))) :=
  let vars := Variables.cons (FiniteRatio.ofInt a)
    (.cons (FiniteRatio.ofInt b) (Variables.nil rationalRing))
  And.intro
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (.mul e0 e1) (.mul (.neg .one) (.mul .zero .zero))) (.mul e0 e1) rfl)
      (rationalRingLaws.refl (FiniteRatio.ofInt (a.mul b))))
    (prove rationalRing rationalRingLaws vars
      (.add (.add (.mul e0 .zero) (.mul .zero e1)) (.mul .zero (.mul .zero .zero)))
      .zero rfl)

/-- Direct use of the compiled unshifted coefficient/norm and integer-formula bridges. -/
theorem coefficient_weight (n m j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (coefficient gr n j)
        (QuadPoly.pow rationalRing
          (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j)) :
            RatQuadPoly Int.zero Int.one.neg) m))
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (weight n m j))) :=
  QuadPoly.trans rationalRingLaws (coefficient_norm_weight_as_integer n m j)
    (scalar_congr (integer_weight_formula n m j))

private theorem shifted_coefficient_weight (n m l j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (coefficient gr n j)
        (QuadPoly.pow rationalRing
          (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u (l.add j))) :
            RatQuadPoly Int.zero Int.one.neg) m))
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (shiftedWeight n m l j))) :=
  have formula :
      Eq ((coefficient intRing n j).mul
        (intRing.powNat (Int.one.add (Int.square (Int.ofNat (l.add j)))) m))
        (shiftedWeight n m l j) :=
    congrArg (fun a : Int => a.mul
      (intRing.powNat (Int.one.add (Int.square (Int.ofNat (l.add j)))) m))
      (integer_coefficient_formula n j)
  QuadPoly.trans rationalRingLaws
    (QuadPoly.trans rationalRingLaws
      (QuadPoly.mul_congr rationalRingLaws (coefficient_as_integer_scalar n j)
        (norm_scalar_power_as_integer (l.add j) m))
      (scalar_product (coefficient intRing n j)
        (intRing.powNat (Int.one.add (Int.square (Int.ofNat (l.add j)))) m)))
    (scalar_congr formula)

/-- General-offset equality: only shiftedWeight is used on the integer side. -/
theorem shifted_moment_eq_norm_B (n m power l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing (shiftedMoment n m power l)
      (SignedPascal.B gr (coefficient gr) n
        (fun t => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing
            (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u t)) :
              RatQuadPoly Int.zero Int.one.neg) m)
          (QuadPoly.pow rationalRing (node t) power)) l) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  RangeRing.sum_congr gr gl _ _
    (fun j => gl.trans
      (gl.mul_congr (gl.symm (shifted_coefficient_weight n m l j))
        (gl.refl (QuadPoly.pow rationalRing (node (l.add j)) power)))
      (gl.mul_assoc (coefficient gr n j)
        (QuadPoly.pow rationalRing
          (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u (l.add j))) :
            RatQuadPoly Int.zero Int.one.neg) m)
        (QuadPoly.pow rationalRing (node (l.add j)) power))) n.succ

private theorem moment_eq_shifted_zero (n m power : Nat) :
    QuadPoly.Equivalent rationalRing (moment n m power) (shiftedMoment n m power Nat.zero) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  RangeRing.sum_congr gr gl _ _
    (fun j =>
      let term (index : Nat) : RatQuadPoly Int.zero Int.one.neg :=
        QuadPoly.mul rationalRing
          (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt
            (((intRing.powNat Int.one.neg j).mul (Int.ofNat (Nat.choose n j))).mul
              (intRing.powNat (Int.one.add (Int.square (Int.ofNat index))) m))))
          (QuadPoly.pow rationalRing (node index) power)
      Eq.subst (motive := fun index => gr.eqv (term j) (term index))
        (Nat.zero_add j).symm (gl.refl (term j))) n.succ

/-- Conventional zero-offset integer weights give the actual canonical norm-weighted sum. -/
theorem moment_eq_norm_B (n m power : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing (moment n m power)
      (SignedPascal.B gr (coefficient gr) n
        (fun t => QuadPoly.mul rationalRing
          (QuadPoly.pow rationalRing
            (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u t)) :
              RatQuadPoly Int.zero Int.one.neg) m)
          (QuadPoly.pow rationalRing (node t) power)) Nat.zero) :=
  QuadPoly.trans rationalRingLaws (moment_eq_shifted_zero n m power)
    (shifted_moment_eq_norm_B n m power Nat.zero)

/-- Shifted highest moment: coefficient index j and norm/node index l+j remain distinct. -/
theorem shifted_highest_ne_zero (m l : Nat) :
    Not (QuadPoly.Equivalent rationalRing
      (shiftedMoment (m.add m).succ m m.succ l) (QuadPoly.zero rationalRing)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  fun hz => RationalCayleyHighestMoment.norm_weighted_highest_moment_ne_zero m l
    (gl.trans (gl.symm (shifted_moment_eq_norm_B (m.add m).succ m m.succ l)) hz)

/-- The conventional explicit integer witness has a nonzero highest moment. -/
theorem highest_ne_zero (m : Nat) :
    Not (QuadPoly.Equivalent rationalRing (moment (m.add m).succ m m.succ)
      (QuadPoly.zero rationalRing)) :=
  fun hz => shifted_highest_ne_zero m Nat.zero
    (QuadPoly.trans rationalRingLaws
      (QuadPoly.symm rationalRingLaws (moment_eq_shifted_zero (m.add m).succ m m.succ)) hz)

/-- Shifted nonnegative low moments vanish for m=k+s and n=2m+1. -/
theorem shifted_low_zero (k s l : Nat) :
    QuadPoly.Equivalent rationalRing
      (shiftedMoment ((k.add s).add (k.add s)).succ (k.add s) k l)
      (QuadPoly.zero rationalRing) :=
  QuadPoly.trans rationalRingLaws
    (shifted_moment_eq_norm_B ((k.add s).add (k.add s)).succ (k.add s) k l)
    (RationalCayleyLowMoments.norm_weighted_low_moment_zero k s l)

/-- The conventional explicit integer weights annihilate every displayed low moment. -/
theorem low_zero (k s : Nat) :
    QuadPoly.Equivalent rationalRing
      (moment ((k.add s).add (k.add s)).succ (k.add s) k)
      (QuadPoly.zero rationalRing) :=
  QuadPoly.trans rationalRingLaws
    (moment_eq_shifted_zero ((k.add s).add (k.add s)).succ (k.add s) k)
    (shifted_low_zero k s Nat.zero)

end Omega.LagrangeSchur.RationalCayleyIntegerMoments
