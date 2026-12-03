/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentPositiveConstant
public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

Concrete Laurent parameters at k=n+2. The existing coefficient bound is C,
epsilon is the actual FiniteRatio inverse of 4C, and A=2(n+1)+2epsilon.
Explicit quarter identities certify the coefficient gaps. The normalization
denominator is the positive rational 4(n+1); no denominator is cancelled here.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentParameters

open Polynomial

private def four : FiniteRatio := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)
private def quarter : FiniteRatio := ⟨Int.one, Nat.zero.succ.succ.succ⟩
private def threeQuarters : FiniteRatio := ⟨Int.ofNat Nat.zero.succ.succ.succ, Nat.zero.succ.succ.succ⟩
private def threeHalves : FiniteRatio := ⟨Int.ofNat Nat.zero.succ.succ.succ, Nat.zero.succ⟩
private abbrev countScalar (n : Nat) : FiniteRatio := FiniteRatio.ofInt (Int.ofNat n)

/-- The concrete epsilon=1/(4C), with the existing exact rational inverse. -/
def epsilon (n : Nat) : FiniteRatio :=
  ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
    (RationalLaurentPositivity.coefficientBound n.succ.succ)).inv

/-- Since k=n+2, the leading coefficient is 2(k-1)+2epsilon. -/
def leadingCoefficient (n : Nat) : FiniteRatio :=
  (rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat n.succ))).add
    (rationalRing.two.mul (epsilon n))

/-- The positive normalization denominator 4(k-1). -/
def normalizationDenominator (n : Nat) : FiniteRatio :=
  (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
    (FiniteRatio.ofInt (Int.ofNat n.succ))

private theorem nonnegative_congr {a b : FiniteRatio} (h : a.Equivalent b)
    (ha : RatioNonneg a) : RatioNonneg b :=
  (Int.nonneg_mul_ofNat_succ b.num a.denPred).mp
    (Eq.subst (motive := Int.NonNeg) h
      ((Int.nonneg_mul_ofNat_succ a.num b.denPred).mpr ha))

private theorem positive_of_nonnegative_num (x : FiniteRatio)
    (hx : RatioNonneg x) (hne : Not (Eq x.num Int.zero)) : FiniteRatio.zero.Lt x :=
  let d := IntRatio.denominator x.denPred
  let p := x.num.mul Int.one
  have normal : Eq (p.sub (Int.zero.mul d)) x.num :=
    (congrArg p.sub (Int.zero_mul d)).trans ((Int.sub_zero p).trans (Int.mul_one x.num))
  And.intro
    (Eq.subst (motive := Int.NonNeg) normal.symm hx)
    (fun h => hne ((Int.mul_one x.num).symm.trans (Eq.trans (Eq.symm h) (Int.zero_mul d))))

private theorem inverse_nonnegative (x : FiniteRatio) (hx : RatioNonneg x) :
    RatioNonneg x.inv :=
  FiniteRatio.rec (motive := fun x => RatioNonneg x → RatioNonneg x.inv)
    (fun _ denPred h =>
      Int.NonNeg.rec (motive := fun num _ =>
        RatioNonneg ((⟨num, denPred⟩ : FiniteRatio).inv))
        (fun n => Nat.rec (motive := fun n =>
          RatioNonneg ((⟨Int.ofNat n, denPred⟩ : FiniteRatio).inv))
          (Int.NonNeg.mk Nat.zero)
          (fun _ _ => Int.NonNeg.mk denPred.succ) n) h) x hx

private theorem four_nonnegative : RatioNonneg four :=
  Int.NonNeg.mk Nat.zero.succ.succ.succ.succ

private theorem four_num_ne_zero : Not (Eq four.num Int.zero) :=
  Int.ofNat_succ_ne_zero Nat.zero.succ.succ.succ

private theorem two_nonnegative : RatioNonneg rationalRing.two :=
  ratio_nonneg_add FiniteRatio.one FiniteRatio.one
    (Int.NonNeg.mk Nat.zero.succ) (Int.NonNeg.mk Nat.zero.succ)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_mul_quarter : (four.mul quarter).Equivalent FiniteRatio.one := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem one_sub_quarter : (FiniteRatio.one.sub quarter).Equivalent threeQuarters := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem two_sub_two_quarter :
    (rationalRing.two.sub (rationalRing.two.mul quarter)).Equivalent threeHalves := rfl

private theorem cast_succ (n : Nat) :
    Eq (Int.ofNat n.succ) ((Int.ofNat n).add Int.one) :=
  (congrArg Int.ofNat (Nat.add_one n).symm).trans (Int.natCast_add_one n)

private theorem ofInt_congr {a b : Int} (h : Eq a b) :
    (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt b) :=
  Eq.subst (motive := fun z => (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt z)) h
    (rationalRingLaws.refl (FiniteRatio.ofInt a))

private theorem count_succ (n : Nat) :
    (countScalar n.succ).Equivalent ((countScalar n).add FiniteRatio.one) :=
  rationalRingLaws.trans (ofInt_congr (cast_succ n))
    (rationalRingLaws.symm (IntRatio.value_add_same (Int.ofNat n) Int.one Nat.zero.succ))

/-- The actual reciprocal parameter is nonnegative. -/
theorem epsilon_nonnegative (n : Nat) : RatioNonneg (epsilon n) :=
  inverse_nonnegative (four.mul (RationalLaurentPositivity.coefficientBound n.succ.succ))
    (ratio_nonneg_mul four (RationalLaurentPositivity.coefficientBound n.succ.succ) four_nonnegative
      (ratio_positive_nonneg (RationalLaurentPositivity.coefficientBound n.succ.succ)
        (RationalLaurentPositiveConstant.coefficient_bound_positive n)))

/-- The exact multiplication needed by both coefficient gaps. -/
theorem epsilon_mul_coefficient_bound (n : Nat) :
    ((epsilon n).mul (RationalLaurentPositivity.coefficientBound n.succ.succ)).Equivalent
      (⟨Int.one, Nat.zero.succ.succ.succ⟩ : FiniteRatio) :=
  let c := RationalLaurentPositivity.coefficientBound n.succ.succ
  let e := epsilon n
  let x := e.mul c
  have productNonzero : Not (Eq (four.mul c).num Int.zero) :=
    Int.mul_ne_zero four_num_ne_zero
      (ratio_positive_num_ne_zero c (RationalLaurentPositiveConstant.coefficient_bound_positive n))
  have inverse : ((four.mul c).mul e).Equivalent FiniteRatio.one :=
    FiniteRatio.mul_inv_cancel (four.mul c) productNonzero
  let vars := Variables.cons four (.cons c (.cons e (Variables.nil rationalRing)))
  have rearrange : ((four.mul c).mul e).Equivalent (four.mul x) :=
    prove rationalRing rationalRingLaws vars (.mul (.mul e0 e1) e2)
      (.mul e0 (.mul e2 e1)) rfl
  have scaled : (quarter.mul (four.mul x)).Equivalent quarter :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl quarter)
        (rationalRingLaws.trans (rationalRingLaws.symm rearrange) inverse))
      (rationalRingLaws.mul_one quarter)
  have recover : (quarter.mul (four.mul x)).Equivalent x :=
    rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.mul_assoc quarter four x))
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr
          (rationalRingLaws.trans (rationalRingLaws.mul_comm quarter four) four_mul_quarter)
          (rationalRingLaws.refl x))
        (rationalRingLaws.one_mul x))
  rationalRingLaws.trans (rationalRingLaws.symm recover) scaled

/-- The low-band coefficient gap is exactly the nonnegative rational 3/4. -/
theorem band_gap_nonnegative (n : Nat) :
    RatioNonneg (FiniteRatio.one.sub
      ((epsilon n).mul (RationalLaurentPositivity.coefficientBound n.succ.succ))) :=
  have same : (FiniteRatio.one.sub
      ((epsilon n).mul (RationalLaurentPositivity.coefficientBound n.succ.succ))).Equivalent threeQuarters :=
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr (rationalRingLaws.refl FiniteRatio.one)
        (epsilon_mul_coefficient_bound n)) one_sub_quarter
  nonnegative_congr (rationalRingLaws.symm same) (Int.NonNeg.mk Nat.zero.succ.succ.succ)

private theorem leading_gap_algebra (x e q : FiniteRatio) :
    (((rationalRing.two.mul (x.add FiniteRatio.one)).add (rationalRing.two.mul e)).sub
      (rationalRing.two.mul q)).Equivalent
      ((rationalRing.two.mul x).add
        ((rationalRing.two.sub (rationalRing.two.mul q)).add (rationalRing.two.mul e))) :=
  let vars := Variables.cons x (.cons e (.cons q (Variables.nil rationalRing)))
  prove rationalRing rationalRingLaws vars
    (.sub (.add (.mul .two (.add e0 .one)) (.mul .two e1)) (.mul .two e2))
    (.add (.mul .two e0) (.add (.sub .two (.mul .two e2)) (.mul .two e1))) rfl

/-- The leading gap is 2n+3/2+2epsilon, exhibited without an abstract order subtraction. -/
theorem leading_gap_nonnegative (n : Nat) :
    RatioNonneg ((leadingCoefficient n).sub
      ((rationalRing.two.mul (epsilon n)).mul
        (RationalLaurentPositivity.coefficientBound n.succ.succ))) :=
  let c := RationalLaurentPositivity.coefficientBound n.succ.succ
  let e := epsilon n
  let target := (rationalRing.two.mul (countScalar n)).add
    (threeHalves.add (rationalRing.two.mul e))
  have product : ((rationalRing.two.mul e).mul c).Equivalent (rationalRing.two.mul quarter) :=
    rationalRingLaws.trans (rationalRingLaws.mul_assoc rationalRing.two e c)
      (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.two)
        (epsilon_mul_coefficient_bound n))
  have same : ((leadingCoefficient n).sub ((rationalRing.two.mul e).mul c)).Equivalent target :=
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr
        (rationalRingLaws.add_congr
          (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.two) (count_succ n))
          (rationalRingLaws.refl (rationalRing.two.mul e))) product)
      (rationalRingLaws.trans (leading_gap_algebra (countScalar n) e quarter)
        (rationalRingLaws.add_congr (rationalRingLaws.refl (rationalRing.two.mul (countScalar n)))
          (rationalRingLaws.add_congr two_sub_two_quarter
            (rationalRingLaws.refl (rationalRing.two.mul e)))))
  have targetNonnegative : RatioNonneg target :=
    ratio_nonneg_add (rationalRing.two.mul (countScalar n))
      (threeHalves.add (rationalRing.two.mul e))
      (ratio_nonneg_mul rationalRing.two (countScalar n) two_nonnegative (Int.NonNeg.mk n))
      (ratio_nonneg_add threeHalves (rationalRing.two.mul e) (Int.NonNeg.mk Nat.zero.succ.succ.succ)
        (ratio_nonneg_mul rationalRing.two e two_nonnegative (epsilon_nonnegative n)))
  nonnegative_congr (rationalRingLaws.symm same) targetNonnegative

/-- The actual positive normalization denominator 4(n+1). -/
theorem normalization_denominator_positive (n : Nat) :
    FiniteRatio.zero.Lt (normalizationDenominator n) :=
  positive_of_nonnegative_num (normalizationDenominator n)
    (ratio_nonneg_mul four (countScalar n.succ) four_nonnegative (Int.NonNeg.mk n.succ))
    (Int.mul_ne_zero four_num_ne_zero (Int.ofNat_succ_ne_zero n))

end Omega.LagrangeSchur.RationalLaurentParameters
