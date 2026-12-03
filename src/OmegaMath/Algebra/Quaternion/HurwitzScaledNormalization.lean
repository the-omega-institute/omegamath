/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.Quaternion.ScaledHopfCovariance
public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

Eight integer Hurwitz sign numerators
have squared norm four. The moving-axis covariance is normalized coordinate
by coordinate using the existing FiniteRatio quarter. The moving raw numerator
is divided by64; the fixed-axis counterexample is divided by16.
No rational quaternion carrier, downstream D5 gate transport, unit-sphere
domain theorem, or faithful64-label readout is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.QuaternionHurwitzScaledNormalization

open Omega.Polynomial Omega.QuaternionScaledHopfCovariance

/-- The doubled body-diagonal numerator; signs are supplied as existing integers. -/
def numerator (s t u : Int) : Quaternion := ⟨Int.one, s, t, u⟩

private theorem positive_square : Eq (Int.one.mul Int.one) Int.one :=
  Int.mul_one Int.one

private theorem negative_square : Eq (Int.one.neg.mul Int.one.neg) Int.one :=
  let lhs : Quaternion.Polynomial.Expr := .mul (.neg .one) (.neg .one)
  lhs.sound .one .nil rfl

/-- Three explicit square-one witnesses suffice for the doubled norm-four certificate. -/
theorem numerator_norm_four (s t u : Int)
    (hs : Eq (s.mul s) Int.one) (ht : Eq (t.mul t) Int.one)
    (hu : Eq (u.mul u) Int.one) :
    Eq (Int.ofNat (numerator s t u).normSq) four :=
  (Quaternion.normSq_cast (numerator s t u)).trans
    ((Eq.map₂ Int.add (Eq.map₂ Int.add positive_square hs) (Eq.map₂ Int.add ht hu)).trans
      (Int.add_assoc Int.one Int.one (Int.one.add Int.one)))

/-- The same sign witnesses give the canonical scalar product certificate. -/
theorem numerator_mul_conj_four (s t u : Int)
    (hs : Eq (s.mul s) Int.one) (ht : Eq (t.mul t) Int.one)
    (hu : Eq (u.mul u) Int.one) :
    Eq ((numerator s t u).mul (numerator s t u).conj) (Quaternion.scalar four) :=
  (Quaternion.mul_conj_eq_normSq (numerator s t u)).trans
    (congrArg Quaternion.scalar (numerator_norm_four s t u hs ht hu))

theorem norm_ppp :
    Eq (Int.ofNat (numerator Int.one Int.one Int.one).normSq) four :=
  numerator_norm_four Int.one Int.one Int.one positive_square positive_square positive_square

theorem norm_ppm :
    Eq (Int.ofNat (numerator Int.one Int.one Int.one.neg).normSq) four :=
  numerator_norm_four Int.one Int.one Int.one.neg positive_square positive_square negative_square

theorem norm_pmp :
    Eq (Int.ofNat (numerator Int.one Int.one.neg Int.one).normSq) four :=
  numerator_norm_four Int.one Int.one.neg Int.one positive_square negative_square positive_square

theorem norm_pmm :
    Eq (Int.ofNat (numerator Int.one Int.one.neg Int.one.neg).normSq) four :=
  numerator_norm_four Int.one Int.one.neg Int.one.neg positive_square negative_square negative_square

theorem norm_mpp :
    Eq (Int.ofNat (numerator Int.one.neg Int.one Int.one).normSq) four :=
  numerator_norm_four Int.one.neg Int.one Int.one negative_square positive_square positive_square

theorem norm_mpm :
    Eq (Int.ofNat (numerator Int.one.neg Int.one Int.one.neg).normSq) four :=
  numerator_norm_four Int.one.neg Int.one Int.one.neg negative_square positive_square negative_square

theorem norm_mmp :
    Eq (Int.ofNat (numerator Int.one.neg Int.one.neg Int.one).normSq) four :=
  numerator_norm_four Int.one.neg Int.one.neg Int.one negative_square negative_square positive_square

theorem norm_mmm :
    Eq (Int.ofNat (numerator Int.one.neg Int.one.neg Int.one.neg).normSq) four :=
  numerator_norm_four Int.one.neg Int.one.neg Int.one.neg negative_square negative_square negative_square

/-- The actual rational1/4, with positive denominator four. -/
def quarter : FiniteRatio := ⟨Int.one, Nat.zero.succ.succ.succ⟩

/-- The actual rational1/16 used only for a fixed, unscaled observation axis. -/
def sixteenth : FiniteRatio := quarter.mul quarter

/-- The actual rational1/64 used when the observation axis is also divided by four. -/
def sixtyFourth : FiniteRatio := sixteenth.mul quarter

private def fourRatio : FiniteRatio := FiniteRatio.ofInt four

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_mul_quarter :
    (fourRatio.mul quarter).Equivalent FiniteRatio.one := rfl

private theorem finite_ofInt_congr {a b : Int} (h : Eq a b) :
    (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt b) :=
  Eq.subst (motive := fun value : Int =>
    (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt value)) h
    (rationalRingLaws.refl (FiniteRatio.ofInt a))

private theorem ofInt_mul (a b : Int) :
    ((FiniteRatio.ofInt a).mul (FiniteRatio.ofInt b)).Equivalent
      (FiniteRatio.ofInt (a.mul b)) :=
  rationalRingLaws.refl (FiniteRatio.ofInt (a.mul b))

private theorem sixteen_cast (x y : Int) (h : Eq x ((four.mul four).mul y)) :
    (FiniteRatio.ofInt x).Equivalent
      ((fourRatio.mul fourRatio).mul (FiniteRatio.ofInt y)) :=
  rationalRingLaws.trans (finite_ofInt_congr h)
    (rationalRingLaws.trans (rationalRingLaws.symm (ofInt_mul (four.mul four) y))
      (rationalRingLaws.mul_congr (rationalRingLaws.symm (ofInt_mul four four))
        (rationalRingLaws.refl (FiniteRatio.ofInt y))))

private theorem cancel_two_four_quarters (t : FiniteRatio) :
    (((fourRatio.mul quarter).mul (fourRatio.mul quarter)).mul t).Equivalent t :=
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr
      (rationalRingLaws.mul_congr four_mul_quarter four_mul_quarter)
      (rationalRingLaws.refl t))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.one_mul FiniteRatio.one)
        (rationalRingLaws.refl t))
      (rationalRingLaws.one_mul t))

private theorem divide_sixty_four (x y : Int) (h : Eq x ((four.mul four).mul y)) :
    ((FiniteRatio.ofInt x).mul sixtyFourth).Equivalent
      ((FiniteRatio.ofInt y).mul quarter) :=
  let t := FiniteRatio.ofInt y
  let vars := Variables.cons t (.cons fourRatio (.cons quarter (Variables.nil rationalRing)))
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (sixteen_cast x y h) (rationalRingLaws.refl sixtyFourth))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.mul (.mul (.mul e1 e1) e0) (.mul (.mul e2 e2) e2))
        (.mul (.mul (.mul e1 e2) (.mul e1 e2)) (.mul e0 e2)) rfl)
      (cancel_two_four_quarters (t.mul quarter)))

private theorem divide_sixteen (x y : Int) (h : Eq x ((four.mul four).mul y)) :
    ((FiniteRatio.ofInt x).mul sixteenth).Equivalent (FiniteRatio.ofInt y) :=
  let t := FiniteRatio.ofInt y
  let vars := Variables.cons t (.cons fourRatio (.cons quarter (Variables.nil rationalRing)))
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (sixteen_cast x y h) (rationalRingLaws.refl sixteenth))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.mul (.mul (.mul e1 e1) e0) (.mul e2 e2))
        (.mul (.mul (.mul e1 e2) (.mul e1 e2)) e0) rfl)
      (cancel_two_four_quarters t))

/-- The moving-axis raw numerator before its denominator64 is applied. -/
abbrev movingRaw (a b q n : Quaternion) : Quaternion :=
  hopfNumerator (gateNumerator a b q) (axisNumerator b n)

/-- The left-conjugated old Hopf numerator before its denominator4 is applied. -/
abbrev leftOutput (a q n : Quaternion) : Quaternion :=
  (a.mul (hopfNumerator q n)).mul a.conj

/-- Moving-axis real coordinate: raw/64 equals the left-conjugated numerator/4. -/
theorem moving_normalized_w (a b q n : Quaternion)
    (hb : Eq (Int.ofNat b.normSq) four) :
    ((FiniteRatio.ofInt (movingRaw a b q n).w).mul sixtyFourth).Equivalent
      ((FiniteRatio.ofInt (leftOutput a q n).w).mul quarter) :=
  divide_sixty_four _ _
    (congrArg Quaternion.w (scaled_covariance_of_norm_four a b q n hb))

theorem moving_normalized_x (a b q n : Quaternion)
    (hb : Eq (Int.ofNat b.normSq) four) :
    ((FiniteRatio.ofInt (movingRaw a b q n).x).mul sixtyFourth).Equivalent
      ((FiniteRatio.ofInt (leftOutput a q n).x).mul quarter) :=
  divide_sixty_four _ _
    (congrArg Quaternion.x (scaled_covariance_of_norm_four a b q n hb))

theorem moving_normalized_y (a b q n : Quaternion)
    (hb : Eq (Int.ofNat b.normSq) four) :
    ((FiniteRatio.ofInt (movingRaw a b q n).y).mul sixtyFourth).Equivalent
      ((FiniteRatio.ofInt (leftOutput a q n).y).mul quarter) :=
  divide_sixty_four _ _
    (congrArg Quaternion.y (scaled_covariance_of_norm_four a b q n hb))

theorem moving_normalized_z (a b q n : Quaternion)
    (hb : Eq (Int.ofNat b.normSq) four) :
    ((FiniteRatio.ofInt (movingRaw a b q n).z).mul sixtyFourth).Equivalent
      ((FiniteRatio.ofInt (leftOutput a q n).z).mul quarter) :=
  divide_sixty_four _ _
    (congrArg Quaternion.z (scaled_covariance_of_norm_four a b q n hb))

/-- Fixed axis i: the+++ gate at input one has normalized x-coordinate+1, using16. -/
theorem fixed_axis_one_x :
    ((FiniteRatio.ofInt
      (hopfNumerator (gateNumerator doubledPlus doubledPlus Quaternion.one) axisI).x).mul
      sixteenth).Equivalent FiniteRatio.one :=
  divide_sixteen _ Int.one (congrArg Quaternion.x raw_output_one)

/-- Fixed axis i: the same gate at input i has normalized x-coordinate-1, using16. -/
theorem fixed_axis_i_x :
    ((FiniteRatio.ofInt
      (hopfNumerator (gateNumerator doubledPlus doubledPlus axisI) axisI).x).mul
      sixteenth).Equivalent FiniteRatio.one.neg :=
  divide_sixteen _ Int.one.neg (congrArg Quaternion.x raw_output_i)

end Omega.QuaternionHurwitzScaledNormalization
