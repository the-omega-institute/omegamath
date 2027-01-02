/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Order
public import OmegaMath.Calculus.Functions.Exponential.Trigonometric
public import OmegaMath.Calculus.GridScheme.Exact.Profile

/-!
Omega original.

The function `v(t, x) = arsinh (e⁻ᵗ cos x)` for rational `t ≥ 0` and `x`, a solution of the
curvature flow `v_t (1 + v_x²) = v_xx` of graphs. The value, the speed `v_t`, the slope `v_x` and
the second derivative `v_xx` are computable real numbers, and they satisfy the equation. The slope
`Y` and the speed `-T` satisfy `Y² + 2 T² ≤ 1`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber const)
open RatioInterval.Sequence.RealNumber
open Integral (StreamExtension)
open Integral.StreamExtension
open PowerSeries (exp cos sin around self_inside_around zero_inside_around)
open AreaSine (symmetricUnit ordered_symmetricUnit areaSine)

/-! ### The exponential function, the cosine and the sine -/

/-- The real number `exp t`. -/
def expReal (t : FiniteRatio) : RealNumber := (exp (around t)).real (self_inside_around t)

/-- The real number `cos x`. -/
def cosReal (x : FiniteRatio) : RealNumber := (cos (around x)).real (self_inside_around x)

/-- The real number `sin x`. -/
def sinReal (x : FiniteRatio) : RealNumber := (sin (around x)).real (self_inside_around x)

variable {D : RatioInterval} {t x y : FiniteRatio}

private theorem overlap_points (e : Equivalent x y) : RatioInterval.Overlap (point x) (point y) :=
  And.intro (FiniteRatio.le_of_equivalent e) (FiniteRatio.ge_of_equivalent e)

/-- The value of the exponential function on any interval. -/
theorem real_exp (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((exp D).real h) (expReal y) :=
  real_congr h (self_inside_around y) (PowerSeries.overlap_exp D (around y) (overlap_points e))

/-- The value of the cosine on any interval. -/
theorem real_cos (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((cos D).real h) (cosReal y) :=
  real_congr h (self_inside_around y) (PowerSeries.overlap_cos D (around y) (overlap_points e))

/-- The value of the sine on any interval. -/
theorem real_sin (h : Inside (point x) D) (e : Equivalent x y) :
    Equal ((sin D).real h) (sinReal y) :=
  real_congr h (self_inside_around y) (PowerSeries.overlap_sin D (around y) (overlap_points e))

private theorem real_at {F : StreamExtension D} {c : FiniteRatio} (h : Inside (point x) D)
    (m : ∀ n, RatioInterval.Mem c (F.value x n)) : Equal (F.real h) (ofRatio c) :=
  real_congr (G := constant D c) h h (fun n =>
    (RatioInterval.mem_iff_of_ordered (F.ordered_value h n)).mp (m n))

/-- The value of the exponential function at zero is one. -/
theorem expReal_zero (e : Equivalent x zero) : Equal (expReal x) ring.one :=
  have i := self_inside_around zero
  ringLaws.trans (ringLaws.symm (real_exp i (equivalent_symm e)))
    (real_at i (PowerSeries.one_mem_exp_zero i))

/-- The cosine of zero is one. -/
theorem cosReal_zero (e : Equivalent x zero) : Equal (cosReal x) ring.one :=
  have i := self_inside_around zero
  ringLaws.trans (ringLaws.symm (real_cos i (equivalent_symm e)))
    (real_at i (PowerSeries.one_mem_cos_zero i))

/-- The sine of zero is zero. -/
theorem sinReal_zero (e : Equivalent x zero) : Equal (sinReal x) ring.zero :=
  have i := self_inside_around zero
  ringLaws.trans (ringLaws.symm (real_sin i (equivalent_symm e)))
    (real_at i (PowerSeries.zero_mem_sin_zero i))

/-- The squares of the cosine and of the sine have the sum one. -/
theorem cosReal_sinReal (x : FiniteRatio) :
    Equal (ring.add (ring.mul (cosReal x) (cosReal x)) (ring.mul (sinReal x) (sinReal x))) ring.one
        :=
  let A := around x
  have h := self_inside_around x
  let F := ((cos A).mul (cos A)).add ((sin A).mul (sin A))
  have value : Equal (F.real h) (ring.add (ring.mul (cosReal x) (cosReal x)) (ring.mul (sinReal x)
      (sinReal x))) :=
    real_add h (real_mul h (ringLaws.refl _) (ringLaws.refl _))
      (real_mul h (ringLaws.refl _) (ringLaws.refl _))
  ringLaws.trans (ringLaws.symm value)
    (real_congr (G := constant A one) h h (RatioInterval.Sequence.overlap_symm
      (PowerSeries.cos_mul_self_add_sin_mul_self h h)))

private theorem exp_upper (h : Inside (point x) D) (n : Nat) :
    Le zero ((exp D).value x n).upper :=
  let N := PowerSeries.expLevel D x
  let m := Nat.max n N
  have low := PowerSeries.exp_pos h
  FiniteRatio.le_trans low.left.left (FiniteRatio.le_trans (low.right m (Nat.le_max_right n N))
    (FiniteRatio.le_trans ((exp D).ordered_value h m)
      ((exp D).nested_value h n m (Nat.le_max_left n N)).right))

/-- The exponential function has nonnegative values. -/
theorem expReal_nonneg (t : FiniteRatio) : AtMost ring.zero (expReal t) :=
  fun _ => exp_upper (self_inside_around t) _

/-- For `t ≤ 0` the value `exp t` is at most one. -/
theorem expReal_le_one (ht : Le t zero) : AtMost (expReal t) ring.one :=
  let I : RatioInterval := ⟨t, zero⟩
  let F := exp I
  have i := inside_refl I
  have h0 : Inside (point zero) I := RatioInterval.Sequence.right_inside ht
  have h1 : Inside (point t) I := RatioInterval.Sequence.left_inside ht
  have growth := Arctangent.growth_ge (c := zero) ht (PowerSeries.primitive_exp I I) i
    (fun _ hu n => exp_upper hu n)
  have same := ((F.approximates_value h0).add (F.approximates_value h1).neg).overlap
    (approximates_add (F.approximates_real h0) (approximates_neg (F.approximates_real h1)))
    (N := Nat.zero) (fun _ _ => equivalent_refl _)
  have start : Equal (F.real h0) ring.one := real_congr (G := constant I one) h0 h0 (fun n =>
    (RatioInterval.mem_iff_of_ordered (F.ordered_value h0 n)).mp
      (PowerSeries.one_mem_exp_zero h0 n))
  have step : AtMost (ofRatio (zero.mul (zero.sub t))) (ring.sub (F.real h0) (F.real h1)) :=
    growth.trans (RatioInterval.Sequence.isDyadic_const _).nested
      ((F.convergent_value h0).add (F.convergent_value h1).neg)
      (ring.sub (F.real h0) (F.real h1)).property.nested
      (RatioInterval.Sequence.AtMost.of_overlap same)
  have room := atMost_congr (ofRatio_isHom.congr (FiniteRatio.zero_mul _))
    (ringLaws.add_congr start (ringLaws.neg_congr (real_exp h1 (equivalent_refl t)))) step
  atMost_iff_sub.mpr room

/-- For `t ≤ 0` the square of `exp t` is at most one. -/
theorem expReal_square (ht : Le t zero) : AtMost (ring.mul (expReal t) (expReal t)) ring.one :=
  have low := expReal_nonneg t
  have high := expReal_le_one ht
  (atMost_of_certificate (atMost_zero_mul (atMost_iff_sub.mp high)
      (atMost_of_certificate (atMost_add low (numeral_nonneg 0)) (prove ring ringLaws (.cons
      (expReal t) (Variables.nil ring)) (.add .zero (.add e0 .one)) (.add (.add .one e0) (.add .zero
      .zero)) rfl))) (prove ring ringLaws (.cons (expReal t) (Variables.nil ring)) (.add (.mul e0
      e0) (.mul (.sub .one e0) (.add .one e0))) (.add .one .zero) rfl))

/-! ### The solution -/

/-- The real number `1 / √(1 + w²)` for `w` between `-1` and `1`. -/
def scaleReal (w : RealNumber) : RealNumber :=
  (Arctangent.inverseRoot symmetricUnit).atReal ordered_symmetricUnit w

/-- The real number `arsinh w` for `w` between `-1` and `1`. -/
def areaSineReal (w : RealNumber) : RealNumber := areaSine.atReal ordered_symmetricUnit w

/-- The number `exp τ cos x`. -/
def cosineWave (τ x : FiniteRatio) : RealNumber := (ring.mul (expReal τ) (cosReal x))

/-- The hyperbolic tangent of `arsinh (exp τ cos x)`. -/
def cosineTangent (τ x : FiniteRatio) : RealNumber := (ring.mul (cosineWave τ x) (scaleReal
    (cosineWave τ x)))

/-- The derivative of `arsinh (exp τ cos x)` with respect to `x`. -/
def cosineSlope (τ x : FiniteRatio) : RealNumber :=
  (ring.mul (ring.neg (ring.mul (expReal τ) (sinReal x))) (scaleReal (cosineWave τ x)))

/-- The solution `arsinh (e⁻ᵗ cos x)`. -/
def cosineFlow (t x : FiniteRatio) : RealNumber := areaSineReal (cosineWave t.neg x)

/-- The derivative of the solution with respect to `t`. -/
def cosineFlowSpeed (t x : FiniteRatio) : RealNumber := (ring.neg (cosineTangent t.neg x))

/-- The derivative of the solution with respect to `x`. -/
def cosineFlowSlope (t x : FiniteRatio) : RealNumber := cosineSlope t.neg x

/-- The second derivative of the solution with respect to `x`. -/
def cosineFlowSecond (t x : FiniteRatio) : RealNumber :=
  profileSecond (cosineTangent t.neg x) (cosineSlope t.neg x)

/-- **The equation.** The derivatives satisfy `v_t (1 + v_x²) = v_xx`. -/
theorem cosineFlow_equation (t x : FiniteRatio) :
    Equal (ring.mul (cosineFlowSpeed t x) (ring.add ring.one (ring.mul (cosineFlowSlope t x)
        (cosineFlowSlope t x))))
      (cosineFlowSecond t x) :=
  have generic (T Y : RealNumber) : Equal (ring.mul (ring.neg T) (ring.add ring.one (ring.mul Y Y)))
      (profileSecond T Y) :=
    prove ring ringLaws (.cons T (.cons Y (Variables.nil ring))) (.mul (.neg e0) (.add .one (.mul e1
        e1))) (.neg (.mul e0 (.add .one (.mul e1 e1)))) rfl
  generic _ _

/-! ### Bounds -/

/-- If the squares of two numbers have the sum one, the absolute value of the first is at most
one. -/
private theorem within_one {c s : RealNumber} (e : Equal (ring.add (ring.mul c c) (ring.mul s s))
    ring.one) :
    Within c ring.one :=
  have square : AtMost (ring.mul c c) ring.one := atMost_of_certificate (atMost_add
      (atMost_of_equal e) (atMost_zero_square s)) (prove ring ringLaws (.cons c (.cons s
      (Variables.nil ring))) (.add (.mul e0 e0) (.add .one (.mul e1 e1))) (.add .one
      (.add (.add (.mul e0 e0) (.mul e1 e1)) .zero)) rfl)
  And.intro
    (atMost_of_twice (atMost_of_certificate (atMost_add square (atMost_zero_square (ring.sub
        ring.one c))) (prove ring ringLaws (.cons c (Variables.nil ring)) (.add (.add e0 e0)
        (.add .one (.mul (.sub .one e0) (.sub .one e0)))) (.add (.add .one .one) (.add (.mul e0 e0)
        .zero)) rfl)))
    (atMost_of_twice (atMost_of_certificate (atMost_add square (atMost_zero_square (ring.add
        ring.one c))) (prove ring ringLaws (.cons c (Variables.nil ring)) (.add (.add (.neg e0)
        (.neg e0)) (.add .one (.mul (.add .one e0) (.add .one e0)))) (.add (.add .one .one)
        (.add (.mul e0 e0) .zero)) rfl)))

/-- The absolute value of the cosine is at most one. -/
theorem cosReal_within (x : FiniteRatio) : Within (cosReal x) ring.one :=
  within_one (cosReal_sinReal x)

/-- The absolute value of the sine is at most one. -/
theorem sinReal_within (x : FiniteRatio) : Within (sinReal x) ring.one :=
  within_one (ringLaws.trans (ringLaws.add_comm (ring.mul (sinReal x) (sinReal x)) (ring.mul
      (cosReal x) (cosReal x)))
    (cosReal_sinReal x))

/-- For `τ ≤ 0` the absolute value of `exp τ cos x` is at most one. -/
theorem cosineWave_bound {τ : FiniteRatio} (hτ : Le τ zero) (x : FiniteRatio) :
    Within (cosineWave τ x) ring.one :=
  have e : Within (expReal τ) ring.one :=
    (Within.of_nonneg (expReal_nonneg τ)).weaken (expReal_le_one hτ)
  (e.mul (cosReal_within x)).congr (ringLaws.refl _) (ringLaws.mul_one ring.one)

/-- The intervals of a real number between `-1` and `1` meet `[-1, 1]`. -/
theorem overlap_symmetricUnit {w : RealNumber} (h : Within w ring.one) (n : Nat) :
    RatioInterval.Overlap (w.val n) symmetricUnit :=
  RatioInterval.overlap_congr (J := ⟨(zero.sub one), (zero.add one)⟩) (J' := symmetricUnit)
    (RatioInterval.same_refl _) (And.intro (prove rationalRing rationalRingLaws (Variables.nil
        rationalRing) (.sub .zero .one) (.neg .one) rfl) (prove rationalRing rationalRingLaws
        (Variables.nil rationalRing) (.add .zero .one) .one rfl))
    (Within.near (e := one) h n)

/-- The square of `1 / √(1 + w²)` times `1 + w²` is one. -/
theorem scaleReal_square {w : RealNumber} (h : Within w ring.one) :
    Equal (ring.mul (ring.mul (scaleReal w) (scaleReal w)) (ring.add ring.one (ring.mul w w)))
        ring.one :=
  let I := symmetricUnit
  let A := Arctangent.inverseRoot I
  let S := Arctangent.slope I
  let X := Integral.StreamExtension.identity I
  let U := constant I one
  have o := ordered_symmetricUnit
  have laws := functionRingLaws I
  have first : (A.mul A).Agree S I := fun _ hx => Arctangent.inverseRoot_mul_self hx
  have second : (S.mul (U.add (X.mul X))).Agree U I :=
    fun _ hx => Arctangent.slope_mul_denominator hx
  have total : ((A.mul A).mul (U.add (X.mul X))).Agree U I :=
    laws.trans (laws.mul_congr first (laws.refl (U.add (X.mul X)))) second
  have id : Equal (X.atReal o w) w := atReal_identity o (overlap_symmetricUnit h)
  have value : Equal (((A.mul A).mul (U.add (X.mul X))).atReal o w)
      (ring.mul (ring.mul (scaleReal w) (scaleReal w)) (ring.add ring.one (ring.mul w w))) :=
    ringLaws.trans (atReal_mul (A.mul A) (U.add (X.mul X)) o w) (ringLaws.mul_congr
      (atReal_mul A A o w) (ringLaws.trans (atReal_add U (X.mul X) o w)
        (ringLaws.add_congr (atReal_constant one o w)
          (ringLaws.trans (atReal_mul X X o w) (ringLaws.mul_congr id id)))))
  ringLaws.trans (ringLaws.symm value) (ringLaws.trans (atReal_congr o total (ringLaws.refl w))
    (atReal_constant one o w))

/-- **The gradient bound.** For `τ ≤ 0` the hyperbolic tangent `T` and the slope `Y` of
`arsinh (exp τ cos x)` satisfy `Y² + 2 T² ≤ 1`. -/
theorem cosineWave_admissible {τ : FiniteRatio} (hτ : Le τ zero) (x : FiniteRatio) :
    Admissible (cosineTangent τ x) (cosineSlope τ x) :=
  have generic {E C S a : RealNumber} (e : AtMost (ring.mul E E) ring.one)
      (c : Equal (ring.add (ring.mul C C) (ring.mul S S)) ring.one)
      (s : Equal (ring.mul (ring.mul a a) (ring.add ring.one (ring.mul (ring.mul E C) (ring.mul E
          C)))) ring.one) :
      Admissible (ring.mul (ring.mul E C) a) (ring.mul (ring.neg (ring.mul E S)) a) :=
    have room : AtMost ring.zero (ring.sub ring.one (ring.mul E E)) := atMost_iff_sub.mp e
    (atMost_of_certificate (atMost_add (atMost_zero_mul (atMost_zero_square a) room)
        (atMost_add (atMost_of_equal (ringLaws.mul_congr (ringLaws.refl (ring.mul (ring.mul a
        a) (ring.mul E E))) c)) (atMost_of_equal s))) (prove ring ringLaws (.cons E (.cons S (.cons
        a (.cons C (Variables.nil ring))))) (.add (.mul (.mul (.neg (.mul e0 e1)) e2)
        (.mul (.neg (.mul e0 e1)) e2)) (.add (.mul (.mul e2 e2) (.sub .one (.mul e0 e0)))
        (.add (.mul (.mul (.mul e2 e2) (.mul e0 e0)) .one) .one))) (.add (.sub .one (.mul (.add .one
        .one) (.mul (.mul (.mul e0 e3) e2) (.mul (.mul e0 e3) e2)))) (.add .zero
        (.add (.mul (.mul (.mul e2 e2) (.mul e0 e0)) (.add (.mul e3 e3) (.mul e1 e1)))
        (.mul (.mul e2 e2) (.add .one (.mul (.mul e0 e3) (.mul e0 e3))))))) rfl))
  generic (expReal_square hτ) (cosReal_sinReal x) (scaleReal_square (cosineWave_bound hτ x))

end Omega.GridScheme
