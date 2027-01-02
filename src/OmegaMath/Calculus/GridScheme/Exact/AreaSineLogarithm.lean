/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.IntervalArguments
public import OmegaMath.Calculus.Functions.Logarithm.Inverse
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlow

/-!
Omega original.

The primitive of `1 / √(1 + x²)` that is zero at zero is `log (x + √(x² + 1))`, on every interval
that contains zero, because both functions have the same derivative and the same value at zero. On
`[-1, 1]` this primitive is the function `areaSine`, and `(exp u - exp (-u)) / 2 = w` for
`u = areaSine w`. So it is the inverse of the hyperbolic sine. The identities hold at rational
numbers and at real numbers given by sequences of intervals.
-/

noncomputable section

@[expose] public section

namespace Omega.AreaSine

open Omega.Polynomial (Variables Expr prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans le_trans le_of_equivalent)
open FiniteRatio (add_le_add mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open RatioInterval (Inside Ordered Overlap AvoidsZero Mem point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber const convergent_const overlap_trans_of_convergent)
open RatioInterval.Sequence.RealNumber (Within Equal ring ringLaws ofRatio ofRatio_isHom)
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (eqv_of_sum le_of_certificate areaSineReal)
open Arctangent (root inverseRoot denominator denominatorRange ordered_denominatorRange)

variable {D E J : RatioInterval}

/-! ### The function `x + √(1 + x²)` -/

/-- The function `x + √(1 + x²)`. -/
def rootSum (D : RatioInterval) : StreamExtension D := (identity D).add (root D)

/-- The function `√(1 + x²) - x`, the reciprocal of `x + √(1 + x²)`. -/
def rootDifference (D : RatioInterval) : StreamExtension D := (root D).add (identity D).neg

/-- The product of `x + √(1 + x²)` and `√(1 + x²) - x` is one. -/
theorem rootSum_mul (D : RatioInterval) :
    ((rootSum D).mul (rootDifference D)).Agree (constant D one) D :=
  let R := root D
  let I := identity D
  have square : (R.mul R).Agree ((constant D one).add (I.mul I)) D :=
    fun _ hx => Arctangent.root_mul_self hx
  (eqv_of_sum (functionRingLaws D) square (prove (functionRing D) (functionRingLaws D) (.cons I
      (.cons R (Variables.nil (functionRing D)))) (.add (.mul (.add e0 e1) (.add e1 (.neg e0)))
      (.add .one (.mul e0 e0))) (.add .one (.mul e1 e1)) rfl))

/-- An upper bound of `x + √(1 + x²)` and of its reciprocal. -/
def sumBound (D : RatioInterval) : FiniteRatio :=
  (one.add ((rootSum D).bound.add (rootDifference D).bound))

/-- An interval of positive numbers that contains the values of `x + √(1 + x²)` on `D`. -/
def sumRange (D : RatioInterval) : RatioInterval := ⟨(sumBound D).inv, sumBound D⟩

private theorem one_le_sumBound (D : RatioInterval) : Le one (sumBound D) :=
  let a := (rootSum D).bound
  let b := (rootDifference D).bound
  (le_of_certificate (add_le_add (rootSum D).bound_nonneg (rootDifference D).bound_nonneg) (prove
      rationalRing rationalRingLaws (.cons a (.cons b (Variables.nil rationalRing))) (.add .one
      (.add e0 e1)) (.add (.add .one (.add e0 e1)) (.add .zero .zero)) rfl))

private theorem sumBound_pos (D : RatioInterval) : Lt zero (sumBound D) :=
  FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (one_le_sumBound D)

/-- The interval has a positive lower end. -/
theorem sumRange_pos (D : RatioInterval) : Lt zero (sumRange D).lower :=
  FiniteRatio.inv_pos_iff.mpr (sumBound_pos D)

private theorem sumBound_inv_le {u : FiniteRatio} (h : Le one ((sumBound D).mul u)) :
    Le (sumBound D).inv u :=
  FiniteRatio.le_of_mul_le_mul_left (sumBound_pos D) (le_trans (le_of_equivalent
    (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (sumBound_pos D)))) h)

/-- The endpoints of the interval are in order. -/
theorem ordered_sumRange (D : RatioInterval) : Ordered (sumRange D) :=
  let C := sumBound D
  le_trans (sumBound_inv_le (le_trans (one_le_sumBound D) (le_of_equivalent (prove rationalRing
      rationalRingLaws (.cons C (Variables.nil rationalRing)) e0 (.mul e0 .one) rfl))))
    (one_le_sumBound D)

/-- The values of `x + √(1 + x²)` lie in the interval. -/
theorem rootSum_staysIn (D : RatioInterval) : (rootSum D).StaysIn D (sumRange D) :=
  fun x hx n =>
    let C := sumBound D
    let F := rootSum D
    let H := rootDifference D
    let L := ((root D).value x n).lower
    have low : Le zero L := Arctangent.root_nonneg hx n
    have unit := rootSum_mul D x hx n
    ((RatioInterval.mul_range _ _ one).mp unit).elim (fun u hu => hu.elim (fun v hv =>
      have hu' : Inside (point u) (F.value x n) :=
        (RatioInterval.mem_iff_of_ordered (F.ordered_value hx n)).mp hv.left
      have hv' : Inside (point v) (H.value x n) :=
        (RatioInterval.mem_iff_of_ordered (H.ordered_value hx n)).mp hv.right.left
      have below : Le x u := le_trans (le_of_certificate low (prove rationalRing rationalRingLaws
          (.cons x (.cons L (Variables.nil rationalRing))) (.add e0 e1) (.add (.add e0 e1) .zero)
          rfl)) hu'.left
      have above : Le x.neg v := le_trans (le_of_certificate low (prove rationalRing
          rationalRingLaws (.cons x (.cons L (Variables.nil rationalRing))) (.add (.neg e0) e1)
          (.add (.add e1 (.neg e0)) .zero) rfl)) hv'.left
      have one_le : Le one (u.mul v) := le_of_equivalent hv.right.right
      have pu : Lt zero u := (FiniteRatio.lt_or_le zero u).elim (fun h => h) (fun h =>
        have hv₀ : Le zero v := le_of_certificate (add_le_add above (add_le_add below h)) (prove
            rationalRing rationalRingLaws (.cons v (.cons u (.cons x (Variables.nil rationalRing))))
            (.add .zero (.add e0 (.add e1 .zero))) (.add e0 (.add (.neg e2) (.add e2 e1))) rfl)
        False.elim (FiniteRatio.lt_irrefl one (FiniteRatio.lt_of_le_of_lt
          (le_of_certificate (add_le_add one_le (mul_le_mul_of_nonneg_right hv₀ h)) (prove
              rationalRing rationalRingLaws (.cons u (.cons v (Variables.nil rationalRing)))
              (.add .one (.add (.mul e0 e1) (.mul .zero e1))) (.add .zero (.add .one (.mul e0 e1)))
              rfl))
          FiniteRatio.zero_lt_one)))
      let a := F.bound
      let b := H.bound
      have au : Le u a := le_trans (FiniteRatio.le_abs_self u) (le_trans
        (RatioInterval.abs_le_magnitude hv.left)
        (F.magnitude_le_bound (RatioInterval.ordered_point x) hx n))
      have bv : Le v b := le_trans (FiniteRatio.le_abs_self v) (le_trans
        (RatioInterval.abs_le_magnitude hv.right.left)
        (H.magnitude_le_bound (RatioInterval.ordered_point x) hx n))
      have ha : Le zero a := F.bound_nonneg
      have hb : Le zero b := H.bound_nonneg
      have uC : Le u C := le_of_certificate (add_le_add au (add_le_add hb FiniteRatio.zero_le_one))
          (prove rationalRing rationalRingLaws (.cons u (.cons a (.cons b (Variables.nil
          rationalRing)))) (.add e0 (.add e1 (.add e2 .one))) (.add (.add .one (.add e1 e2))
          (.add e0 (.add .zero .zero))) rfl)
      have vC : Le v C := le_of_certificate (add_le_add bv (add_le_add ha FiniteRatio.zero_le_one))
          (prove rationalRing rationalRingLaws (.cons v (.cons b (.cons a (Variables.nil
          rationalRing)))) (.add e0 (.add e1 (.add e2 .one))) (.add (.add .one (.add e2 e1))
          (.add e0 (.add .zero .zero))) rfl)
      have low' : Le C.inv u := sumBound_inv_le (le_trans one_le (le_trans
        (mul_le_mul_of_nonneg_left pu.left vC) (le_of_equivalent (prove rationalRing
            rationalRingLaws (.cons u (.cons C (Variables.nil rationalRing))) (.mul e0 e1) (.mul e1
            e0) rfl))))
      RatioInterval.overlap_symm (RatioInterval.overlap_symm
        (And.intro (le_trans hu'.left uC) (le_trans low' hu'.right)))))

/-! ### The logarithm -/

/-- The function `log (x + √(1 + x²))`. -/
def logRoot (D : RatioInterval) : StreamExtension D :=
  (Logarithm.log (sumRange D) (sumRange_pos D)).compose (rootSum D) (fun _ => ordered_sumRange D)

/-- The derivative of `log (x + √(1 + x²))` is `1 / √(1 + x²)`. -/
theorem primitive_logRoot (D : RatioInterval) :
    (inverseRoot D).Primitive (logRoot D).value D :=
  let i := inside_refl D
  let o := ordered_sumRange D
  let a : AvoidsZero (sumRange D) := Logarithm.avoidsZero_of_pos (sumRange_pos D) o
  let I := identity D
  let R := root D
  let P := inverseRoot D
  let Q := (rootSum D).reciprocalOf (sumRange D) o a
  have laws := functionRingLaws D
  have inner : ((constant D one).add (I.mul P)).Primitive (rootSum D).value D :=
    (primitive_identity D).add i (Arctangent.primitive_root D)
  have first : ((I.add R).mul Q).Agree (constant D one) D := fun _ hx n =>
    (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul _ _)).mp
      ((rootSum D).mul_reciprocalOf o a i (rootSum_staysIn D) hx n)
  have second : (R.mul P).Agree (constant D one) D := fun _ hx => Arctangent.root_mul_inverseRoot hx
  ((Logarithm.primitive_log (sumRange_pos D) a).compose inner i (rootSum_staysIn D)
    (fun _ => o)).transfer
    (eqv_of_sum (functionRingLaws D) ((functionRingLaws D).add_congr (laws.mul_congr (laws.refl P)
        first) (laws.mul_congr (laws.refl Q) (laws.symm second))) (prove (functionRing D)
        (functionRingLaws D) (.cons Q (.cons I (.cons P (.cons R (Variables.nil (functionRing
        D)))))) (.add (.mul e0 (.add .one (.mul e1 e2))) (.add (.mul e2 .one) (.mul e0 (.mul e3
        e2)))) (.add e2 (.add (.mul e2 (.mul (.add e1 e3) e0)) (.mul e0 .one))) rfl))
    (laws.refl (logRoot D))

/-- The value of `√(1 + x²)` at zero is one. -/
theorem root_zero (h : Inside (point zero) D) : (root D).HasValue zero one :=
  let B := denominatorRange D
  let o := ordered_denominatorRange D
  let S := SquareRoot.sqrt B (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one)
  let s := (one.mul one)
  have value : (denominator D).HasValue zero s :=
    (Arctangent.hasValue_denominator zero).congr (prove rationalRing rationalRingLaws (Variables.nil
        rationalRing) (.add .one (.mul .zero .zero)) (.mul .one .one) rfl)
  have meets : Inside (point s) B :=
    have c := (denominator D).convergent_value h
    have m := overlap_trans_of_convergent (K := fun _ => B) (convergent_const s).nested c
      (fun _ _ _ => inside_refl _) (RatioInterval.Sequence.overlap_symm value)
          (Arctangent.staysIn_denominatorRange D zero h) Nat.zero
    And.intro m.right m.left
  have c := S.convergent_value meets
  overlap_trans_of_convergent ((root D).nested_value h) c (convergent_const one).nested
    (S.overlap_compose (denominator D) (fun _ => o) (inside_refl D)
      (Arctangent.staysIn_denominatorRange D) h (convergent_const s) (fun _ => meets) value)
    (fun n => (RatioInterval.mem_iff_of_ordered (c.ordered n)).mp (RatioInterval.mem_congr
      (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one)
      (SquareRoot.abs_mem_sqrt_mul_self _ meets n)))

/-- The value of `log (x + √(1 + x²))` at zero is zero. -/
theorem logRoot_zero (h : Inside (point zero) D) : (logRoot D).HasValue zero zero :=
  let B := sumRange D
  let L := Logarithm.log B (sumRange_pos D)
  have value : (rootSum D).HasValue zero one :=
    ((hasValue_identity zero).add (root_zero h)).congr (prove rationalRing rationalRingLaws
        (Variables.nil rationalRing) (.add .zero .one) .one rfl)
  have meets : Inside (point one) B :=
    have c := (rootSum D).convergent_value h
    have m := overlap_trans_of_convergent (K := fun _ => B) (convergent_const one).nested c
      (fun _ _ _ => inside_refl _) (RatioInterval.Sequence.overlap_symm value) (rootSum_staysIn D
          zero h) Nat.zero
    And.intro m.right m.left
  have c := L.convergent_value meets
  overlap_trans_of_convergent ((logRoot D).nested_value h) c (convergent_const zero).nested
    (L.overlap_compose (rootSum D) (fun _ => ordered_sumRange D) (inside_refl D)
      (rootSum_staysIn D) h (convergent_const one) (fun _ => meets) value)
    (fun n => (RatioInterval.mem_iff_of_ordered (c.ordered n)).mp
      (Logarithm.zero_mem_log_one (sumRange_pos D) n))

/-- **The primitive of `1 / √(1 + x²)`.** On every interval that contains zero the integral of
`1 / √(1 + t²)` from zero to `x` is `log (x + √(1 + x²))`. -/
theorem primitiveFrom_agree_logRoot (h : Inside (point zero) D) :
    ((inverseRoot D).primitiveFrom zero h).Agree (logRoot D) D := fun _ hx =>
  let A := (inverseRoot D).primitiveFrom zero h
  have c := convergent_const zero
  Primitive.determined (inside_refl D) (fun _ i => A.convergent_value i)
    (fun _ i => (logRoot D).convergent_value i) ((inverseRoot D).primitive_primitiveFrom h)
    (primitive_logRoot D) h hx (overlap_trans_of_convergent (A.nested_value h) c
      ((logRoot D).nested_value h) ((inverseRoot D).hasValue_primitiveFrom h)
      (RatioInterval.Sequence.overlap_symm (logRoot_zero h)))

/-- On `[-1, 1]` the function `areaSine` is `log (x + √(1 + x²))`. -/
theorem areaSine_agree_logRoot : areaSine.Agree (logRoot symmetricUnit) symmetricUnit :=
  primitiveFrom_agree_logRoot zero_inside

end Omega.AreaSine
