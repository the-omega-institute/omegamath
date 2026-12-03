/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.AffineReciprocal
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram
public import OmegaMath.Calculus.DFiniteJet.Coefficients

/-!
Omega original.

Rational-complex affine reciprocal sums used by the finite Gram witness.
Uses the existing RatQuadPoly (0,-1) type and its existing ring operations.
No Gaussian carrier, field instance, factorial definition, or inverse choice is added.
-/

noncomputable section
@[expose] public section

namespace Omega.RationalAffineReciprocalSpecialization

open LagrangeSchur Polynomial

def u (j : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.pair FiniteRatio.one (FiniteRatio.ofInt (Int.ofNat j).neg)

def slope : RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.pair FiniteRatio.zero (FiniteRatio.ofInt Int.one.neg)

def q (j : Nat) : RatQuadPoly Int.zero Int.one.neg := RatQuadPoly.inv (u j)

private theorem finite_ofInt_congr {a b : Int} (h : Eq a b) :
    (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt b) :=
  Eq.subst (motive := fun z => (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt z))
    h (rationalRingLaws.refl (FiniteRatio.ofInt a))

private theorem ratio_eqv_zero_iff (x : FiniteRatio) :
    Iff (x.Equivalent FiniteRatio.zero) (Eq x.num Int.zero) :=
  Iff.intro
    (fun h => (Int.mul_one x.num).symm.trans
      (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred))))
    (fun h => (Int.mul_one x.num).trans
      (h.trans (Int.zero_mul (IntRatio.denominator x.denPred)).symm))

private theorem ofInt_mul (a b : Int) :
    ((FiniteRatio.ofInt a).mul (FiniteRatio.ofInt b)).Equivalent
      (FiniteRatio.ofInt (a.mul b)) :=
  rationalRingLaws.refl (FiniteRatio.ofInt (a.mul b))

private theorem ofInt_add (a b : Int) :
    (FiniteRatio.ofInt (a.add b)).Equivalent
      ((FiniteRatio.ofInt a).add (FiniteRatio.ofInt b)) :=
  IntRatio.Equivalent.symm (IntRatio.value_add_same a b Nat.zero.succ)

private theorem cast_succ (j : Nat) :
    Eq (Int.ofNat j.succ) ((Int.ofNat j).add Int.one) :=
  (congrArg Int.ofNat (Nat.add_one j).symm).trans (Int.natCast_add_one j)

/-- Actual pointwise affine witness for 1-i*j, with increment -i. -/
theorem hu (j : Nat) :
    QuadPoly.Equivalent rationalRing (u j.succ) (QuadPoly.add rationalRing (u j) slope) :=
  have imag : Eq (Int.ofNat j.succ).neg ((Int.ofNat j).neg.add Int.one.neg) :=
    (congrArg Int.neg (cast_succ j)).trans
      (Int.neg_add (a := Int.ofNat j) (b := Int.one))
  And.intro (rationalRingLaws.symm (rationalRingLaws.add_zero FiniteRatio.one))
    (rationalRingLaws.trans (finite_ofInt_congr imag)
      (ofInt_add (Int.ofNat j).neg Int.one.neg))

/-- Integer coordinate pairs have their ordinary integer sum of squares as norm. -/
theorem integer_pair_norm (a b : Int) :
    (QuadPoly.norm rationalRing
      (QuadPoly.pair (FiniteRatio.ofInt a) (FiniteRatio.ofInt b) :
        RatQuadPoly Int.zero Int.one.neg)).Equivalent
      (FiniteRatio.ofInt ((Int.square a).add (Int.square b))) :=
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws
      (QuadPoly.pair (FiniteRatio.ofInt a) (FiniteRatio.ofInt b)))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (ofInt_mul a a) (ofInt_mul b b))
      (IntRatio.value_add_same (Int.square a) (Int.square b) Nat.zero.succ))

theorem integer_pair_norm_num_ne_zero (a b : Int) (ha : Not (Eq a Int.zero)) :
    Not (Eq (QuadPoly.norm rationalRing
      (QuadPoly.pair (FiniteRatio.ofInt a) (FiniteRatio.ofInt b) :
        RatQuadPoly Int.zero Int.one.neg)).num Int.zero) :=
  fun hn =>
    have hzero := (ratio_eqv_zero_iff _).mpr hn
    have hsum := rationalRingLaws.trans (rationalRingLaws.symm (integer_pair_norm a b)) hzero
    have vanish : Eq ((Int.square a).add (Int.square b)) Int.zero :=
      (ratio_eqv_zero_iff _).mp hsum
    ha ((Int.sum_of_two_squares_eq_zero a b).mp vanish).left

theorem denominator_norm_num_ne_zero (j : Nat) :
    Not (Eq (QuadPoly.norm rationalRing (u j)).num Int.zero) :=
  integer_pair_norm_num_ne_zero Int.one (Int.ofNat j).neg
    (Int.ofNat_succ_ne_zero Nat.zero)

/-- The actual reciprocal witness required by AffineReciprocal.cleared. -/
theorem hq (j : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.mul rationalRing (u j) (q j))
      (QuadPoly.one rationalRing) :=
  RatQuadPoly.mul_inv (u j) (denominator_norm_num_ne_zero j)

theorem slope_norm_one :
    (QuadPoly.norm rationalRing slope).Equivalent FiniteRatio.one :=
  have integerIdentity : Eq ((Int.square Int.zero).add (Int.square Int.one.neg)) Int.one :=
    prove intRing intRingLaws (Variables.nil intRing)
      ((Expr.zero).square.add (Expr.one.neg).square) Expr.one rfl
  rationalRingLaws.trans (integer_pair_norm Int.zero Int.one.neg)
    (finite_ofInt_congr integerIdentity)

theorem slope_pow_norm_one (n : Nat) :
    (QuadPoly.norm rationalRing (QuadPoly.pow rationalRing slope n)).Equivalent FiniteRatio.one :=
  Nat.rec (motive := fun n =>
    (QuadPoly.norm rationalRing (QuadPoly.pow rationalRing slope n)).Equivalent FiniteRatio.one)
    (QuadPoly.norm_one rationalRingLaws)
    (fun n ih => rationalRingLaws.trans
      (QuadPoly.norm_mul rationalRingLaws slope (QuadPoly.pow rationalRing slope n))
      (rationalRingLaws.trans (rationalRingLaws.mul_congr slope_norm_one ih)
        (rationalRingLaws.mul_one FiniteRatio.one))) n

private theorem scalar_nat_succ (m : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m.succ)) :
        RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.add rationalRing
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m)))
        (QuadPoly.one rationalRing)) :=
  And.intro
    (rationalRingLaws.trans (finite_ofInt_congr (cast_succ m))
      (ofInt_add (Int.ofNat m) Int.one))
    (rationalRingLaws.symm (rationalRingLaws.add_zero FiniteRatio.zero))

/-- Connect the existing natural action to multiplication by the scalar integer. -/
theorem nsmul_as_scalar_mul (m : Nat) (z : RatQuadPoly Int.zero Int.one.neg) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing (SignedBinomial.nsmul gr m z)
      (QuadPoly.mul rationalRing
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m))) z) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  Nat.rec (motive := fun m =>
    QuadPoly.Equivalent rationalRing (SignedBinomial.nsmul gr m z)
      (QuadPoly.mul rationalRing
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m))) z))
    (gl.symm (gl.zero_mul z))
    (fun m ih =>
      let old : RatQuadPoly Int.zero Int.one.neg :=
        QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m))
      have expand :
          gr.eqv (gr.mul
            (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m.succ))) z)
            (gr.add (gr.mul old z) z) :=
        gl.trans (gl.mul_congr (scalar_nat_succ m) (gl.refl z))
          (gl.trans (gl.add_mul old gr.one z)
            (gl.add_congr (gl.refl (gr.mul old z)) (gl.one_mul z)))
      gl.trans (gl.add_congr ih (gl.refl z)) (gl.symm expand)) m

private theorem norm_zero_eq_zero :
    (QuadPoly.norm rationalRing
      (QuadPoly.zero rationalRing : RatQuadPoly Int.zero Int.one.neg)).Equivalent FiniteRatio.zero :=
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.zero rationalRing))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.mul_zero FiniteRatio.zero)
        (rationalRingLaws.mul_zero FiniteRatio.zero))
      (rationalRingLaws.add_zero FiniteRatio.zero))

theorem not_equiv_zero_of_norm_num (z : RatQuadPoly Int.zero Int.one.neg)
    (hn : Not (Eq (QuadPoly.norm rationalRing z).num Int.zero)) :
    Not (QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing)) :=
  fun hz => hn ((ratio_eqv_zero_iff _).mp
    (rationalRingLaws.trans (QuadPoly.norm_congr rationalRingLaws hz) norm_zero_eq_zero))

private theorem scalar_times_pow_norm_num_ne_zero (m n : Nat)
    (hm : Not (Eq (Int.ofNat m) Int.zero)) :
    Not (Eq (QuadPoly.norm rationalRing
      (QuadPoly.mul rationalRing
        (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m)))
        (QuadPoly.pow rationalRing slope n))).num Int.zero) :=
  fun hn =>
    have normToScalar :
        (QuadPoly.norm rationalRing (QuadPoly.mul rationalRing
          (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m)))
          (QuadPoly.pow rationalRing slope n))).Equivalent
          (QuadPoly.norm rationalRing
            (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat m)))) :=
      rationalRingLaws.trans (QuadPoly.norm_mul rationalRingLaws _ _)
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr (rationalRingLaws.refl _) (slope_pow_norm_one n))
          (rationalRingLaws.mul_one _))
    have scalarZero := rationalRingLaws.trans (rationalRingLaws.symm normToScalar)
      ((ratio_eqv_zero_iff _).mpr hn)
    have scalarNumZero := (ratio_eqv_zero_iff _).mp scalarZero
    integer_pair_norm_num_ne_zero (Int.ofNat m) Int.zero hm scalarNumZero

/-- The actual generic core RHS has nonzero norm numerator at every n. -/
theorem rhs_norm_num_ne_zero (n : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Not (Eq (QuadPoly.norm rationalRing
      (SignedBinomial.nsmul gr (JetSeq.factorial n) (QuadPoly.pow rationalRing slope n))).num Int.zero) :=
  fun hn =>
    have bridge := QuadPoly.norm_congr rationalRingLaws
      (nsmul_as_scalar_mul (JetSeq.factorial n) (QuadPoly.pow rationalRing slope n))
    have productZero := rationalRingLaws.trans (rationalRingLaws.symm bridge)
      ((ratio_eqv_zero_iff _).mpr hn)
    scalar_times_pow_norm_num_ne_zero (JetSeq.factorial n) n
      (Int.ofNat_succ_ne_zero (JetSeq.factorialPred n))
      ((ratio_eqv_zero_iff _).mp productZero)

theorem rhs_not_equiv_zero (n : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Not (QuadPoly.Equivalent rationalRing
      (SignedBinomial.nsmul gr (JetSeq.factorial n) (QuadPoly.pow rationalRing slope n))
      (QuadPoly.zero rationalRing)) :=
  not_equiv_zero_of_norm_num _ (rhs_norm_num_ne_zero n)

/-- Closed use of the existing factorial, in this explicitly consumer-owned file. -/
theorem cleared (n l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (AffineReciprocal.P gr u n l) (AffineReciprocal.S gr q n l))
      (SignedBinomial.nsmul gr (JetSeq.factorial n) (QuadPoly.pow rationalRing slope n)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  AffineReciprocal.cleared gr (QuadPoly.ringLaws rationalRingLaws)
    u q slope hu hq JetSeq.factorial rfl JetSeq.factorial_succ n l

/-- The actual reciprocal alternating sum is nonzero at every order and offset. -/
theorem reciprocal_sum_ne_zero (n l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    Not (QuadPoly.Equivalent rationalRing (AffineReciprocal.S gr q n l)
      (QuadPoly.zero rationalRing)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  fun hs => rhs_not_equiv_zero n
    (gl.trans (gl.symm (cleared n l))
      (gl.trans (gl.mul_congr (gl.refl (AffineReciprocal.P gr u n l)) hs)
        (gl.mul_zero (AffineReciprocal.P gr u n l))))

end Omega.RationalAffineReciprocalSpecialization
