/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

Clearing the existing positive denominator of an arbitrary finite ratio by
the public exact-fraction multiplication and scaling theorems. This avoids
normalizing a chosen finite representative or unfolding a rational inverse.
-/

noncomputable section
@[expose] public section

namespace Omega.FiniteRatioDenominatorClear

/-- Multiplication by the displayed positive denominator recovers the numerator. -/
theorem denominator_mul (x : FiniteRatio) :
    ((FiniteRatio.ofInt (IntRatio.denominator x.denPred)).mul x).Equivalent
      (FiniteRatio.ofInt x.num) :=
  let d := IntRatio.denominator x.denPred
  let count := Nat.zero.succ.mul x.denPred.succ
  have multiplication : Eq (((FiniteRatio.ofInt d).mul x).toRatio)
      (IntRatio.value (x.num.mul d) count) :=
    Eq.trans (IntRatio.value_mul d x.num Nat.zero.succ x.denPred.succ)
      (congrArg (fun value : Int => IntRatio.value value count) (Int.mul_comm d x.num))
  Eq.subst (motive := fun value : IntRatio =>
    IntRatio.Equivalent value (FiniteRatio.ofInt x.num).toRatio)
    (Eq.symm multiplication) (IntRatio.value_scale x.num Nat.zero.succ x.denPred)

/-- A denominator is nonzero by construction, before any inverse is cancelled. -/
theorem denominator_num_ne_zero (x : FiniteRatio) :
    Not (Eq (FiniteRatio.ofInt (IntRatio.denominator x.denPred)).num Int.zero) :=
  Int.ofNat_succ_ne_zero x.denPred

/-- Uniqueness of an explicit multiplicative inverse uses only proved ring laws. -/
theorem inverse_unique (x a b : FiniteRatio)
    (ha : (x.mul a).Equivalent FiniteRatio.one)
    (hb : (x.mul b).Equivalent FiniteRatio.one) : a.Equivalent b :=
  have move : ((x.mul b).mul a).Equivalent ((x.mul a).mul b) :=
    rationalRingLaws.trans (rationalRingLaws.mul_assoc x b a)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.refl x) (rationalRingLaws.mul_comm b a))
        (rationalRingLaws.symm (rationalRingLaws.mul_assoc x a b)))
  rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.one_mul a))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.symm hb) (rationalRingLaws.refl a))
      (rationalRingLaws.trans move
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr ha (rationalRingLaws.refl b))
          (rationalRingLaws.one_mul b))))

/-- Congruence of the actual inverse, with nonzero numerators established first. -/
theorem inverse_congr (a b : FiniteRatio) (h : a.Equivalent b)
    (ha : Not (Eq a.num Int.zero)) (hb : Not (Eq b.num Int.zero)) :
    a.inv.Equivalent b.inv :=
  inverse_unique a a.inv b.inv (FiniteRatio.mul_inv_cancel a ha)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr h (rationalRingLaws.refl b.inv))
      (FiniteRatio.mul_inv_cancel b hb))

/-- Cancel a proved nonzero common right factor, without reducing its inverse. -/
theorem mul_right_cancel (a b d : FiniteRatio) (hd : Not (Eq d.num Int.zero))
    (h : (a.mul d).Equivalent (b.mul d)) : a.Equivalent b :=
  have undo (x : FiniteRatio) : ((x.mul d).mul d.inv).Equivalent x :=
    rationalRingLaws.trans (rationalRingLaws.mul_assoc x d d.inv)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.refl x) (FiniteRatio.mul_inv_cancel d hd))
        (rationalRingLaws.mul_one x))
  rationalRingLaws.trans (rationalRingLaws.symm (undo a))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr h (rationalRingLaws.refl d.inv)) (undo b))

/-- Every finite representative equals its numerator times its denominator inverse. -/
theorem equivalent_quotient (x : FiniteRatio) :
    x.Equivalent ((FiniteRatio.ofInt x.num).mul
      (FiniteRatio.ofInt (IntRatio.denominator x.denPred)).inv) :=
  let d := FiniteRatio.ofInt (IntRatio.denominator x.denPred)
  have cancel : (d.mul d.inv).Equivalent FiniteRatio.one :=
    FiniteRatio.mul_inv_cancel d (denominator_num_ne_zero x)
  rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.mul_one x))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl x) (rationalRingLaws.symm cancel))
      (rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.mul_assoc x d d.inv))
        (rationalRingLaws.mul_congr
          (rationalRingLaws.trans (rationalRingLaws.mul_comm x d) (denominator_mul x))
          (rationalRingLaws.refl d.inv))))

/-- Direct consumer bridge for an existing displayed fraction representative. -/
theorem fraction_eq (a : Int) (denPred : Nat) :
    (⟨a, denPred⟩ : FiniteRatio).Equivalent
      ((FiniteRatio.ofInt a).mul (FiniteRatio.ofInt (IntRatio.denominator denPred)).inv) :=
  equivalent_quotient ⟨a, denPred⟩

end Omega.FiniteRatioDenominatorClear
