/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.NaturalSignedBinomial
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIdentifications

/-!
Omega original.

Integer-weight consumer for the actual integer weights.
Both coefficients use the existing SignedBinomial.coefficient, at intRing and at
the existing rational quadratic-extension ring. No coefficient is reimplemented.
The norm base is identified by the existing RationalCayleyIdentifications theorem.
The resulting scalar weight is the image of an explicit integer product.
No new carrier, field instance, factorial, global ring alias, or opaque IntRatio
ofInt_congr conversion is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyIntegerWeights

open Polynomial SignedBinomial
open Omega.RationalAffineReciprocalSpecialization
open Omega.LagrangeSchur.RationalCayleyIdentifications

private theorem cast_succ (j : Nat) :
    Eq (Int.ofNat j.succ) ((Int.ofNat j).add Int.one) :=
  (congrArg Int.ofNat (Nat.add_one j).symm).trans (Int.natCast_add_one j)

/-- The existing natural-count action on integer one is the standard integer cast. -/
theorem nsmul_int_one (n : Nat) :
    Eq (SignedBinomial.nsmul intRing n Int.one) (Int.ofNat n) :=
  Nat.rec (motive := fun n =>
    Eq (SignedBinomial.nsmul intRing n Int.one) (Int.ofNat n))
    rfl
    (fun n ih => (congrArg (fun a : Int => a.add Int.one) ih).trans (cast_succ n).symm) n

/-- The existing alternating-negation action is multiplication by (-1)^j. -/
theorem iterNeg_int_formula (j : Nat) (a : Int) :
    Eq (SignedBinomial.iterNeg intRing j a)
      ((intRing.powNat Int.one.neg j).mul a) :=
  Nat.rec (motive := fun j =>
    Eq (SignedBinomial.iterNeg intRing j a) ((intRing.powNat Int.one.neg j).mul a))
    (Int.one_mul a).symm
    (fun j ih =>
      let vars := Variables.cons (intRing.powNat Int.one.neg j) (.cons a (Variables.nil intRing))
      (congrArg Int.neg ih).trans
        (prove intRing intRingLaws vars (.neg (.mul e0 e1))
          (.mul (.mul (.neg .one) e0) e1) rfl)) j

/-- Standard closed formula for the existing integer signed-binomial coefficient. -/
theorem integer_coefficient_formula (n j : Nat) :
    Eq (coefficient intRing n j)
      ((intRing.powNat Int.one.neg j).mul (Int.ofNat (Nat.choose n j))) :=
  (congrArg (SignedBinomial.iterNeg intRing j) (nsmul_int_one (Nat.choose n j))).trans
    (iterNeg_int_formula j (Int.ofNat (Nat.choose n j)))

private theorem scalar_congr {a b : Int} (h : Eq a b) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt b)) :=
  Eq.subst (motive := fun z =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt z))) h
    (QuadPoly.refl rationalRingLaws (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a)))

private theorem scalar_neg (a : Int) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.neg rationalRing
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a)) : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a.neg)) :=
  And.intro (rationalRingLaws.refl (FiniteRatio.ofInt a.neg)) rationalRingLaws.neg_zero

private theorem iterNeg_scalar (j : Nat) (a : Int) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (SignedBinomial.iterNeg gr j (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a)))
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (SignedBinomial.iterNeg intRing j a))) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  Nat.rec (motive := fun j =>
    QuadPoly.Equivalent rationalRing
      (SignedBinomial.iterNeg gr j (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a)))
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (SignedBinomial.iterNeg intRing j a))))
    (gl.refl (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a)))
    (fun j ih => gl.trans (gl.neg_congr ih) (scalar_neg (SignedBinomial.iterNeg intRing j a))) j

/-- The actual complex coefficient is precisely the scalar image of the existing integer one. -/
theorem coefficient_as_integer_scalar (n j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing (coefficient gr n j)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (coefficient intRing n j))) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let count := Nat.choose n j
  have base : gr.eqv (SignedBinomial.nsmul gr count gr.one)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat count))) :=
    gl.trans (nsmul_as_scalar_mul count gr.one)
      (gl.mul_one (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat count))))
  gl.trans (SignedBinomial.iterNeg_congr gr gl j base)
    (gl.trans (iterNeg_scalar j (Int.ofNat count))
      (scalar_congr ((congrArg (SignedBinomial.iterNeg intRing j) (nsmul_int_one count)).symm)))

private theorem ofInt_mul (a b : Int) :
    ((FiniteRatio.ofInt a).mul (FiniteRatio.ofInt b)).Equivalent
      (FiniteRatio.ofInt (a.mul b)) :=
  rationalRingLaws.refl (FiniteRatio.ofInt (a.mul b))

private theorem scalar_mul (a b : Int) :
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
      (ofInt_mul a b))
    (prove rationalRing rationalRingLaws vars
      (.add (.add (.mul e0 .zero) (.mul .zero e1)) (.mul .zero (.mul .zero .zero)))
      .zero rfl)

private theorem norm_scalar_as_integer (j : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j)) :
        RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing
        (FiniteRatio.ofInt (Int.one.add (Int.square (Int.ofNat j))))) :=
  And.intro (norm_u_integer j) (rationalRingLaws.refl rationalRing.zero)

/-- Powers of the actual canonical norm scalar are scalar images of the integer powers. -/
theorem norm_scalar_power_as_integer (j m : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.pow rationalRing (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j)) : RatQuadPoly Int.zero Int.one.neg) m)
      (QuadPoly.ofScalar rationalRing
        (FiniteRatio.ofInt (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m))) :=
  let a := Int.one.add (Int.square (Int.ofNat j))
  Nat.rec (motive := fun m =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.pow rationalRing (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j)) : RatQuadPoly Int.zero Int.one.neg) m)
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (intRing.powNat a m))))
    (QuadPoly.refl rationalRingLaws (QuadPoly.one rationalRing))
    (fun m ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.mul_congr rationalRingLaws (norm_scalar_as_integer j) ih)
      (scalar_mul a (intRing.powNat a m))) m

/-- Exact scalar embedding of the actual coefficient times the norm-power weight. -/
theorem coefficient_norm_weight_as_integer (n m j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (coefficient gr n j)
        (QuadPoly.pow rationalRing
          (QuadPoly.ofScalar rationalRing (QuadPoly.norm rationalRing (u j))) m))
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt
        ((coefficient intRing n j).mul
          (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m)))) :=
  QuadPoly.trans rationalRingLaws
    (QuadPoly.mul_congr rationalRingLaws (coefficient_as_integer_scalar n j)
      (norm_scalar_power_as_integer j m))
    (scalar_mul (coefficient intRing n j)
      (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m))

/-- Consequently the explicit integer product has the conventional signed-binomial form. -/
theorem integer_weight_formula (n m j : Nat) :
    Eq ((coefficient intRing n j).mul
      (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m))
      (((intRing.powNat Int.one.neg j).mul (Int.ofNat (Nat.choose n j))).mul
        (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m)) :=
  congrArg (fun a : Int => a.mul (intRing.powNat (Int.one.add (Int.square (Int.ofNat j))) m))
    (integer_coefficient_formula n j)

end Omega.LagrangeSchur.RationalCayleyIntegerWeights
