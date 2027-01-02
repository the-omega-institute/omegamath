/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Members
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlow

/-!
Omega original.

The solution `arsinh (e⁻ᵗ cos x)` of the curvature flow as a function of `x` and as a function of
`τ = -t`. Its derivatives in `x` up to the fourth order and in `τ` up to the second order are
computable functions. For `τ ≤ 0` they are bounded by `2/5` for the second derivative in `τ`, and by
`4/5`, `2` and `25/6` for the second, third and fourth derivative in `x`. This gives Taylor
formulas for the solution in `t` and in `x` with constants that do not depend on the point.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Mem point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber const)
open RatioInterval.Sequence.RealNumber
open Integral (StreamExtension)
open Integral.StreamExtension
open PowerSeries (exp cos sin)
open AreaSine

variable {D : RatioInterval} {τ σ x y : FiniteRatio}

/-! ### The solution as a function of the place -/

/-- The function `x ↦ c cos x` for a real number `c`. -/
def scaledCosine (c : RealNumber) (D : RatioInterval) : StreamExtension D :=
  (ofStream D c.val c.property).mul (cos D)

/-- The function `x ↦ -c sin x` for a real number `c`. -/
def scaledSine (c : RealNumber) (D : RatioInterval) : StreamExtension D :=
  ((ofStream D c.val c.property).mul (sin D)).neg

private theorem primitive_scaledCosine (c : RealNumber) (D : RatioInterval) :
    (scaledSine c D).Primitive (scaledCosine c D).value D :=
  let C := ofStream D c.val c.property
  let S := sin D
  let K := cos D
  (Primitive.mul (inside_refl D) (primitive_ofStream c) (PowerSeries.primitive_cos D D)).transfer
    (prove (functionRing D) (functionRingLaws D) (.cons K (.cons C (.cons S (Variables.nil
        (functionRing D))))) (.add (.mul .zero e0) (.mul e1 (.neg e2))) (.neg (.mul e1 e2)) rfl)
        ((functionRingLaws D).refl (scaledCosine c D))

private theorem primitive_scaledSine (c : RealNumber) (D : RatioInterval) :
    (scaledCosine c D).neg.Primitive (scaledSine c D).value D :=
  let C := ofStream D c.val c.property
  let S := sin D
  let K := cos D
  have raw : (((constant D zero).mul S).add (C.mul K)).neg.Primitive (scaledSine c D).value D :=
    (Primitive.mul (inside_refl D) (primitive_ofStream c) (PowerSeries.primitive_sin D D)).neg
  raw.transfer (prove (functionRing D) (functionRingLaws D) (.cons S (.cons C (.cons K
      (Variables.nil (functionRing D))))) (.neg (.add (.mul .zero e0) (.mul e1 e2))) (.neg (.mul e1
      e2)) rfl) ((functionRingLaws D).refl (scaledSine c D))

private theorem real_scaledCosine (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((scaledCosine (expReal τ) D).real h) (cosineWave τ y) :=
  real_mul h (real_ofStream (expReal τ) h) (real_cos h e)

private theorem real_scaledSine (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((scaledSine (expReal τ) D).real h) (ring.neg (ring.mul (expReal τ) (sinReal y))) :=
  real_neg h (real_mul h (real_ofStream (expReal τ) h) (real_sin h e))

private theorem staysIn_of_near {F : StreamExtension D}
    (b : ∀ x (h : Inside (point x) D), Near (F.real h) zero one) : F.StaysIn D symmetricUnit :=
  fun x h => (near_zero_iff F h).mp (b x h)

private theorem staysIn_scaledCosine (hτ : Le τ zero) :
    (scaledCosine (expReal τ) D).StaysIn D symmetricUnit :=
  staysIn_of_near (fun x h => (Within.near (e := one) (cosineWave_bound hτ x)).congr
    (ringLaws.symm (real_scaledCosine h (equivalent_refl x))))

/-- The function `x ↦ arsinh (exp τ cos x)` and its derivatives up to the fourth order. -/
def placeProfile (τ : FiniteRatio) (D : RatioInterval) : Nat → StreamExtension D :=
  waveProfile (scaledCosine (expReal τ) D) (scaledSine (expReal τ) D)

/-- For `τ ≤ 0` each of these five functions is the derivative of the one before. -/
theorem successive_placeProfile (hτ : Le τ zero) : Successive (placeProfile τ D) 4 D :=
  successive_waveProfile (staysIn_scaledCosine hτ) (primitive_scaledCosine (expReal τ) D)
    (primitive_scaledSine (expReal τ) D)

/-- The values of the function `x ↦ arsinh (exp τ cos x)`. -/
theorem real_placeProfile_zero (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((placeProfile τ D Nat.zero).real h) (areaSineReal (cosineWave τ y)) :=
  real_compose areaSine ordered_symmetricUnit (q := fun _ => ordered_symmetricUnit) h
    (real_scaledCosine h e)

private theorem real_placeScale (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((scale (scaledCosine (expReal τ) D)).real h) (scaleReal (cosineWave τ y)) :=
  real_compose (Arctangent.inverseRoot symmetricUnit) ordered_symmetricUnit
    (q := fun _ => ordered_symmetricUnit) h (real_scaledCosine h e)

private theorem real_placeTangent (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((tangent (scaledCosine (expReal τ) D)).real h) (cosineTangent τ y) :=
  real_mul h (real_scaledCosine h e) (real_placeScale h e)

/-- The values of the first derivative. -/
theorem real_placeProfile_one (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((placeProfile τ D Nat.one).real h) (cosineSlope τ y) :=
  real_mul h (real_scaledSine h e) (real_placeScale h e)

private theorem real_three (h : Inside (point x) D) : Equal ((((constant D one).add (constant D
    one)).add (constant D one)).real h) (ring.add (ring.add ring.one ring.one) ring.one) :=
  have u := real_constant one h
  real_add h (real_add h u u) u

private theorem real_slopeFactor {Y : StreamExtension D} {y : RealNumber} (h : Inside (point x) D)
    (b : Equal (Y.real h) y) : Equal (((constant D one).add (Y.mul Y)).real h) (ring.add ring.one
        (ring.mul y y)) :=
  real_add h (real_constant one h) (real_mul h b b)

private theorem real_speedFactor {T : StreamExtension D} {t : RealNumber} (h : Inside (point x) D)
    (a : Equal (T.real h) t) : Equal (((constant D one).add ((((constant D one).add (constant D
        one)).add (constant D one)).mul (T.mul T)).neg).real h) (ring.sub ring.one (ring.mul
        (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul t t))) :=
  real_add h (real_constant one h) (real_neg h (real_mul h (real_three h) (real_mul h a a)))

private theorem real_sum_of_ones (h : Inside (point x) D) (n : Nat) :
    Equal ((Nat.rec (motive := fun _ => StreamExtension D) (constant D one)
      (fun _ F => F.add (constant D one)) n).real h) (numeral n) :=
  Nat.rec (motive := fun n => Equal ((Nat.rec (motive := fun _ => StreamExtension D)
      (constant D one) (fun _ F => F.add (constant D one)) n).real h) (numeral n))
    (real_constant one h) (fun _ ih => real_add h ih (real_constant one h)) n

/-- The values of the second derivative. -/
theorem real_placeProfile_two (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((placeProfile τ D 2).real h) (profileSecond (cosineTangent τ y) (cosineSlope τ y)) :=
  real_neg h (real_mul h (real_placeTangent h e)
    (real_slopeFactor h (real_placeProfile_one h e)))

/-- The values of the third derivative. -/
theorem real_placeProfile_three (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((placeProfile τ D 3).real h) (profileThird (cosineTangent τ y) (cosineSlope τ y)) :=
  have b := real_placeProfile_one (τ := τ) h e
  real_neg h (real_mul h (real_mul h b (real_slopeFactor h b))
    (real_speedFactor h (real_placeTangent h e)))

/-- The values of the fourth derivative. -/
theorem real_placeProfile_four (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((placeProfile τ D 4).real h) (profileFourth (cosineTangent τ y) (cosineSlope τ y)) :=
  have a := real_placeTangent (τ := τ) h e
  have b := real_placeProfile_one (τ := τ) h e
  real_mul h (real_mul h a (real_slopeFactor h b)) (real_add h (real_speedFactor h a)
    (real_mul h (real_mul h b b) (real_add h (real_sum_of_ones h 8)
      (real_neg h (real_mul h (real_sum_of_ones h 14) (real_mul h a a))))))

private theorem inside_between {s r z : FiniteRatio} (o : Ordered D) (hs : Inside (point s) D)
    (hr : Inside (point r) D) (hz : Mem z ⟨s, r⟩) : Inside (point z) D :=
  (RatioInterval.mem_iff_of_ordered o).mp (RatioInterval.mem_of_between
    ((RatioInterval.mem_iff_of_ordered o).mpr hs) ((RatioInterval.mem_iff_of_ordered o).mpr hr) hz)

private theorem inside_first (x h : FiniteRatio) :
    Inside (point x) (RatioInterval.ball (x.abs.add h.abs)) := FiniteRatio.abs_le_iff.mp
  ((le_of_certificate (FiniteRatio.abs_nonneg h) (prove rationalRing rationalRingLaws (.cons x.abs
      (.cons h.abs (Variables.nil rationalRing))) (.add e0 e1) (.add (.add e0 e1) .zero) rfl)))

/-- **Taylor formula in `x`.** For `τ ≤ 0`, every `x` and every `h` the value at `x + h` is the
value of the cubic Taylor polynomial up to `25 h⁴ / 144`. -/
theorem placeProfile_taylor (hτ : Le τ zero) (x h : FiniteRatio) {z : FiniteRatio}
    (e : Equivalent (x.add h) z) :
    TaylorNear h ((natDiv 25 144).mul (((h.mul h).mul h).mul h)) (areaSineReal (cosineWave τ x))
        (cosineSlope τ x)
      (ring.mul (profileSecond (cosineTangent τ x) (cosineSlope τ x)) (ofRatio (natDiv 1 2)))
      (ring.mul (profileThird (cosineTangent τ x) (cosineSlope τ x)) (ofRatio (natDiv 1 6)))
      (areaSineReal (cosineWave τ z)) :=
  let D : RatioInterval := RatioInterval.ball (x.abs.add h.abs)
  have hx : Inside (point x) D := inside_first x h
  have hh : Inside (point (x.add h)) D := FiniteRatio.abs_le_iff.mp (FiniteRatio.abs_add_le x h)
  have o : Ordered D := FiniteRatio.le_trans hx.left hx.right
  have r := equivalent_refl x
  have near : ∀ y, Mem y ⟨x, (x.add h)⟩ → ∀ i, RatioInterval.Overlap
      ((placeProfile τ D 4).value y i) (RatioInterval.ball (natDiv 25 6)) := fun y hy =>
    have i := inside_between o hx hh hy
    have small : Near (ring.mul (profileFourth (cosineTangent τ y) (cosineSlope τ y)) (ofRatio one))
        zero (natDiv 25 6) :=
      near_of_multiple 5 24 (d := natDiv 1 6) (profileFourth_bound (cosineWave_admissible hτ y))
        (FiniteRatio.natDiv_nonneg _ _) rfl rfl
    (near_zero_iff _ i).mp (small.congr (ringLaws.trans (ringLaws.mul_one _)
      (ringLaws.symm (real_placeProfile_four i (equivalent_refl y)))))
  ((successive_placeProfile (D := D) hτ).taylorNear hx hh (FiniteRatio.natDiv_nonneg _ _)
    near).congr (real_placeProfile_zero hx r) (real_placeProfile_one hx r)
    (ringLaws.mul_congr (real_placeProfile_two hx r) (ringLaws.refl _))
    (ringLaws.mul_congr (real_placeProfile_three hx r) (ringLaws.refl _))
    (real_placeProfile_zero hh e)
    (FiniteRatio.mul_congr (rfl : Equivalent ((natDiv 1 24).mul (natDiv 25 6)) (natDiv 25 144))
      (equivalent_refl (((h.mul h).mul h).mul h)))

private theorem successive_shift {F : Nat → StreamExtension D} {n : Nat}
    (c : Successive F n.succ D) : Successive (fun k => F k.succ) n D :=
  fun k hk => c k.succ (Nat.succ_lt_succ hk)

/-- **First derivative in `x`.** For `τ ≤ 0`, every `x` and every `h` the value at `x + h` is the
value at `x` plus `h` times the slope up to `2 h² / 5`. -/
theorem placeProfile_line (hτ : Le τ zero) (x h : FiniteRatio) {z : FiniteRatio}
    (e : Equivalent (x.add h) z) :
    Near (ring.sub (areaSineReal (cosineWave τ z)) (ring.add (areaSineReal (cosineWave τ x))
        (ring.mul (cosineSlope τ x) (ofRatio h)))) zero
      ((natDiv 2 5).mul (h.mul h)) :=
  let D : RatioInterval := RatioInterval.ball (x.abs.add h.abs)
  have hx : Inside (point x) D := inside_first x h
  have hh : Inside (point (x.add h)) D := FiniteRatio.abs_le_iff.mp (FiniteRatio.abs_add_le x h)
  have r := equivalent_refl x
  have near : ∀ y, Mem y ⟨x, (x.add h)⟩ → ∀ i, RatioInterval.Overlap
      ((placeProfile τ D 2).value y i) (RatioInterval.ball (natDiv 4 5)) := fun y hy =>
    have i := inside_between (FiniteRatio.le_trans hx.left hx.right) hx hh hy
    have small : Near (ring.mul (profileSecond (cosineTangent τ y) (cosineSlope τ y)) (ofRatio one))
        zero (natDiv 4 5) :=
      near_of_multiple 4 3 (d := natDiv 1 5) (profileSecond_bound (cosineWave_admissible hτ y))
        (FiniteRatio.natDiv_nonneg _ _) rfl rfl
    (near_zero_iff _ i).mp (small.congr (ringLaws.trans (ringLaws.mul_one _)
      (ringLaws.symm (real_placeProfile_two i (equivalent_refl y)))))
  have c : Successive (placeProfile τ D) 2 D := fun k hk => successive_placeProfile hτ k
    (Nat.lt_of_lt_of_le hk (Nat.le_succ_of_le (Nat.le_succ _)))
  ((c.near_line hx hh (FiniteRatio.natDiv_nonneg _ _) near).congr
    (ringLaws.add_congr (real_placeProfile_zero hh e) (ringLaws.neg_congr
      (ringLaws.add_congr (real_placeProfile_zero hx r)
        (ringLaws.mul_congr (real_placeProfile_one hx r) (ringLaws.refl (ofRatio h))))))).same
    (equivalent_refl zero) (FiniteRatio.mul_congr
      (rfl : Equivalent ((natDiv 1 2).mul (natDiv 4 5)) (natDiv 2 5)) (equivalent_refl (h.mul h)))

/-- **Second derivative in `x`.** For `τ ≤ 0`, every `x` and every `h` the slope at `x + h` is the
slope at `x` plus `h` times the second derivative up to `h²`. -/
theorem placeSlope_line (hτ : Le τ zero) (x h : FiniteRatio) {z : FiniteRatio}
    (e : Equivalent (x.add h) z) :
    Near (ring.sub (cosineSlope τ z) (ring.add (cosineSlope τ x) (ring.mul (profileSecond
        (cosineTangent τ x) (cosineSlope τ x)) (ofRatio h)))) zero (h.mul h) :=
  let D : RatioInterval := RatioInterval.ball (x.abs.add h.abs)
  have hx : Inside (point x) D := inside_first x h
  have hh : Inside (point (x.add h)) D := FiniteRatio.abs_le_iff.mp (FiniteRatio.abs_add_le x h)
  have r := equivalent_refl x
  have near : ∀ y, Mem y ⟨x, (x.add h)⟩ → ∀ i, RatioInterval.Overlap
      ((placeProfile τ D 3).value y i) (RatioInterval.ball (natDiv 2 1)) := fun y hy =>
    have i := inside_between (FiniteRatio.le_trans hx.left hx.right) hx hh hy
    have small := (profileThird_bound (cosineWave_admissible hτ y)).near (e := natDiv 2 1)
    (near_zero_iff _ i).mp (small.congr
      (ringLaws.symm (real_placeProfile_three i (equivalent_refl y))))
  have c : Successive (fun k => placeProfile τ D k.succ) 2 D := fun k hk =>
    successive_shift (successive_placeProfile hτ) k (Nat.lt_of_lt_of_le hk (Nat.le_succ _))
  ((c.near_line hx hh (FiniteRatio.natDiv_nonneg _ _) near).congr
    (ringLaws.add_congr (real_placeProfile_one hh e) (ringLaws.neg_congr
      (ringLaws.add_congr (real_placeProfile_one hx r)
        (ringLaws.mul_congr (real_placeProfile_two hx r) (ringLaws.refl (ofRatio h))))))).same
    (equivalent_refl zero) (equivalent_trans (FiniteRatio.mul_congr
      (rfl : Equivalent ((natDiv 1 2).mul (natDiv 2 1)) one) (equivalent_refl (h.mul h)))
      (prove rationalRing rationalRingLaws (.cons h (Variables.nil rationalRing)) (.mul .one
          (.mul e0 e0)) (.mul e0 e0) rfl))

/-! ### The solution as a function of `τ = -t` -/

/-- The function `τ ↦ c exp τ` for a real number `c`. -/
def scaledExponential (c : RealNumber) (D : RatioInterval) : StreamExtension D :=
  (exp D).mul (ofStream D c.val c.property)

private theorem primitive_scaledExponential (c : RealNumber) (D : RatioInterval) :
    (scaledExponential c D).Primitive (scaledExponential c D).value D :=
  let C := ofStream D c.val c.property
  let A := exp D
  (Primitive.mul (inside_refl D) (PowerSeries.primitive_exp D D) (primitive_ofStream c)).transfer
    (prove (functionRing D) (functionRingLaws D) (.cons A (.cons C (Variables.nil (functionRing
        D)))) (.add (.mul e0 e1) (.mul e0 .zero)) (.mul e0 e1) rfl) ((functionRingLaws D).refl
        (scaledExponential c D))

private theorem real_scaledExponential (h : Inside (point τ) D) (e : Equivalent τ σ) :
    Equal ((scaledExponential (cosReal x) D).real h) (cosineWave σ x) :=
  real_mul h (real_exp h e) (real_ofStream (cosReal x) h)

private theorem staysIn_scaledExponential (hD : Le D.upper zero) :
    (scaledExponential (cosReal x) D).StaysIn D symmetricUnit :=
  staysIn_of_near (fun τ h =>
    (Within.near (e := one) (cosineWave_bound (FiniteRatio.le_trans h.right hD) x)).congr
      (ringLaws.symm (real_scaledExponential h (equivalent_refl τ))))

/-- The function `τ ↦ arsinh (exp τ cos x)` and its derivatives up to the second order. -/
def timeProfile (x : FiniteRatio) (D : RatioInterval) : Nat → StreamExtension D :=
  growthProfile (scaledExponential (cosReal x) D)

/-- On an interval of numbers `τ ≤ 0` each of these three functions is the derivative of the one
before. -/
theorem successive_timeProfile (hD : Le D.upper zero) : Successive (timeProfile x D) 2 D :=
  successive_growthProfile (staysIn_scaledExponential hD) (primitive_scaledExponential _ D)

/-- The values of the function `τ ↦ arsinh (exp τ cos x)`. -/
theorem real_timeProfile_zero (h : Inside (point τ) D) (e : Equivalent τ σ) :
    Equal ((timeProfile x D Nat.zero).real h) (areaSineReal (cosineWave σ x)) :=
  real_compose areaSine ordered_symmetricUnit (q := fun _ => ordered_symmetricUnit) h
    (real_scaledExponential h e)

/-- The values of the first derivative. -/
theorem real_timeProfile_one (h : Inside (point τ) D) (e : Equivalent τ σ) :
    Equal ((timeProfile x D Nat.one).real h) (cosineTangent σ x) :=
  real_mul h (real_scaledExponential h e)
    (real_compose (Arctangent.inverseRoot symmetricUnit) ordered_symmetricUnit
      (q := fun _ => ordered_symmetricUnit) h (real_scaledExponential h e))

/-- The values of the second derivative. -/
theorem real_timeProfile_two (h : Inside (point τ) D) (e : Equivalent τ σ) :
    Equal ((timeProfile x D 2).real h) (profileAcceleration (cosineTangent σ x)) :=
  have a := real_timeProfile_one (x := x) h e
  real_mul h a (real_add h (real_constant one h) (real_neg h (real_mul h a a)))

/-- **Taylor formula in `τ`.** For `τ ≤ 0` and every `k` with `τ - k ≤ 0` the value at `τ - k` is
the value at `τ` minus `k` times the derivative up to `k² / 5`. -/
theorem timeProfile_taylor (hτ : Le τ zero) {k : FiniteRatio} (x : FiniteRatio)
    (e : Equivalent (τ.add k.neg) σ) (hσ : Le σ zero) :
    Near (ring.sub (areaSineReal (cosineWave σ x)) (ring.add (areaSineReal (cosineWave τ x))
        (ring.mul (ring.neg (cosineTangent τ x)) (ofRatio k)))) zero
      ((natDiv 1 5).mul (k.mul k)) :=
  let D : RatioInterval := ⟨(τ.abs.add k.neg.abs).neg, zero⟩
  have low {y : FiniteRatio} (h : Le (y).abs (τ.abs.add k.neg.abs)) (u : Le y zero) :
      Inside (point y) D := And.intro (FiniteRatio.abs_le_iff.mp h).left u
  have hx : Inside (point τ) D :=
    low ((le_of_certificate (FiniteRatio.abs_nonneg k.neg) (prove rationalRing rationalRingLaws
        (.cons τ.abs (.cons k.neg.abs (Variables.nil rationalRing))) (.add e0 e1) (.add (.add e0 e1)
        .zero) rfl))) hτ
  have hh : Inside (point (τ.add k.neg)) D := low (FiniteRatio.abs_add_le τ k.neg)
    (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent e) hσ)
  have o : Ordered D := FiniteRatio.le_trans hx.left hx.right
  have r := equivalent_refl τ
  have near : ∀ y, Mem y ⟨τ, (τ.add k.neg)⟩ → ∀ i, RatioInterval.Overlap
      ((timeProfile x D 2).value y i) (RatioInterval.ball (natDiv 2 5)) := fun y hy =>
    have i := inside_between o hx hh hy
    have small : Near (ring.mul (profileAcceleration (cosineTangent y x)) (ofRatio one)) zero
        (natDiv 2 5) :=
      near_of_multiple 4 1 (d := natDiv 1 5)
        (profileAcceleration_bound (cosineWave_admissible i.right x))
        (FiniteRatio.natDiv_nonneg _ _) rfl rfl
    (near_zero_iff _ i).mp (small.congr (ringLaws.trans (ringLaws.mul_one _)
      (ringLaws.symm (real_timeProfile_two i (equivalent_refl y)))))
  have sign (v a b : RealNumber) : Equal (ring.sub v (ring.add a (ring.mul b (ring.neg (ofRatio
      k))))) (ring.sub v (ring.add a (ring.mul (ring.neg b) (ofRatio k)))) :=
    prove ring ringLaws (.cons v (.cons a (.cons b (.cons (ofRatio k) (Variables.nil ring)))))
        (.sub e0 (.add e1 (.mul e2 (.neg e3)))) (.sub e0 (.add e1 (.mul (.neg e2) e3))) rfl
  (((successive_timeProfile (D := D) (FiniteRatio.le_refl zero)).near_line hx hh
      (FiniteRatio.natDiv_nonneg _ _)
    near).congr (ringLaws.trans (ringLaws.add_congr (real_timeProfile_zero hh e)
      (ringLaws.neg_congr (ringLaws.add_congr (real_timeProfile_zero hx r)
        (ringLaws.mul_congr (real_timeProfile_one hx r) (ringLaws.refl (ofRatio k.neg))))))
      (sign _ _ _))).same (equivalent_refl zero)
    (equivalent_trans (FiniteRatio.mul_congr (rfl : Equivalent ((natDiv 1 2).mul (natDiv 2 5))
      (natDiv 1 5)) (equivalent_refl (k.neg.mul k.neg))) (prove rationalRing rationalRingLaws (.cons
          (natDiv 1 5) (.cons k (Variables.nil rationalRing))) (.mul e0 (.mul (.neg e1) (.neg e1)))
          (.mul e0 (.mul e1 e1)) rfl))

end Omega.GridScheme
