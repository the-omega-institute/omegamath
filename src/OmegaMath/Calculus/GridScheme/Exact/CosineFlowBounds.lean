/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Exact.Order

/-!
Omega original.

Bounds of polynomials in two real numbers `T` and `Y` with `Y² + 2 T² ≤ 1`. For the solution
`arsinh (e⁻ᵗ cos x)` of the curvature flow `Y` is the slope and `T` is minus the speed, and the
derivatives with respect to `x` and `t` are the polynomials of this file.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber

/-! ### The polynomials -/

/-- The second derivative in `x`, the polynomial `-T (1 + Y²)`. -/
def profileSecond (T Y : RealNumber) : RealNumber := (ring.neg (ring.mul T (ring.add ring.one
    (ring.mul Y Y))))

/-- The third derivative in `x`, the polynomial `-Y (1 + Y²) (1 - 3 T²)`. -/
def profileThird (T Y : RealNumber) : RealNumber := (ring.neg (ring.mul (ring.mul Y (ring.add
    ring.one (ring.mul Y Y))) (ring.sub ring.one (ring.mul (ring.add (ring.add ring.one ring.one)
    ring.one) (ring.mul T T)))))

/-- The fourth derivative in `x`, the polynomial `T (1 + Y²) (1 - 3 T² + Y² (9 - 15 T²))`. -/
def profileFourth (T Y : RealNumber) : RealNumber :=
  (ring.mul (ring.mul T (ring.add ring.one (ring.mul Y Y))) (ring.add (ring.sub ring.one (ring.mul
      (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul T T))) (ring.mul (ring.mul Y Y)
      (ring.sub (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      ring.one ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
      (ring.mul (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) (ring.mul T T))))))

/-- The second derivative in `t`, the polynomial `T (1 - T²)`. -/
def profileAcceleration (T : RealNumber) : RealNumber := (ring.mul T (ring.sub ring.one (ring.mul T
    T)))

variable {T Y r u : RealNumber}

/-! ### Bounds of the factors -/

/-- The set of speeds and slopes: `Y² ≤ 1 - 2 T²`. -/
def Admissible (T Y : RealNumber) : Prop := AtMost (ring.mul Y Y) (ring.sub ring.one (ring.mul
    (ring.add ring.one ring.one) (ring.mul T T)))

private theorem one_nonneg : AtMost ring.zero ring.one := numeral_nonneg 0

/-- The bounds of `r = 1 - 2 T²` and `u = Y²`. -/
private structure Factors (T r u : RealNumber) : Prop where
  speed : Equal (ring.mul (ring.add ring.one ring.one) (ring.mul T T)) (ring.sub ring.one r)
  low : AtMost ring.zero r
  high : AtMost r ring.one
  slope : AtMost ring.zero u
  below : AtMost u r

private theorem factors (h : Admissible T Y) : Factors T (ring.sub ring.one (ring.mul (ring.add
    ring.one ring.one) (ring.mul T T))) (ring.mul Y Y) where
  speed := prove ring ringLaws (.cons T (Variables.nil ring)) (.mul (.add .one .one) (.mul e0 e0))
      (.sub .one (.sub .one (.mul (.add .one .one) (.mul e0 e0)))) rfl
  low := atMost_trans (atMost_zero_square Y) h
  high := atMost_of_certificate (atMost_zero_mul (numeral_nonneg 1) (atMost_zero_square T)) (prove
      ring ringLaws (.cons T (Variables.nil ring)) (.add (.sub .one (.mul (.add .one .one) (.mul e0
      e0))) (.mul (.add .one .one) (.mul e0 e0))) (.add .one .zero) rfl)
  slope := atMost_zero_square Y
  below := h

private theorem speed_four (h : Factors T r u) : Within (ring.mul (ring.add (ring.add (ring.add
    ring.one ring.one) ring.one) ring.one) T) (ring.sub (ring.add (ring.add ring.one ring.one)
    ring.one) (ring.mul (ring.add ring.one ring.one) r)) :=
  have e := atMost_zero_mul (numeral_nonneg 1) (atMost_of_certificate (atMost_of_equal h.speed)
      (prove ring ringLaws (.cons r (.cons T (Variables.nil ring))) (.add .zero (.sub .one e0))
      (.add (.sub (.sub .one e0) (.mul (.add .one .one) (.mul e1 e1))) (.mul (.add .one .one)
      (.mul e1 e1))) rfl))
  And.intro
    (atMost_of_certificate (atMost_add e (atMost_zero_square (ring.sub (ring.mul (ring.add
        ring.one ring.one) T) ring.one))) (prove ring ringLaws (.cons T (.cons r (Variables.nil
        ring))) (.add (.mul (.add (.add (.add .one .one) .one) .one) e0) (.add (.mul (.add .one
        .one) (.sub (.sub .one e1) (.mul (.add .one .one) (.mul e0 e0))))
        (.mul (.sub (.mul (.add .one .one) e0) .one) (.sub (.mul (.add .one .one) e0) .one))))
        (.add (.sub (.add (.add .one .one) .one) (.mul (.add .one .one) e1)) (.add .zero .zero))
        rfl))
    (atMost_of_certificate (atMost_add e (atMost_zero_square (ring.add (ring.mul (ring.add
        ring.one ring.one) T) ring.one))) (prove ring ringLaws (.cons T (.cons r (Variables.nil
        ring))) (.add (.neg (.mul (.add (.add (.add .one .one) .one) .one) e0))
        (.add (.mul (.add .one .one) (.sub (.sub .one e1) (.mul (.add .one .one) (.mul e0 e0))))
        (.mul (.add (.mul (.add .one .one) e0) .one) (.add (.mul (.add .one .one) e0) .one))))
        (.add (.sub (.add (.add .one .one) .one) (.mul (.add .one .one) e1)) (.add .zero .zero))
        rfl))

private theorem speed_twelve (h : Factors T r u) : Within (ring.mul (ring.add (ring.add (ring.add
    ring.one ring.one) ring.one) ring.one) (ring.mul (ring.add (ring.add ring.one ring.one)
    ring.one) T)) (ring.sub (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
    (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one) ring.one)
    ring.one) ring.one) ring.one) ring.one) ring.one) (ring.mul (ring.add (ring.add (ring.add
    (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one)
    ring.one) ring.one) ring.one) ring.one) ring.one) r)) :=
  have e := atMost_zero_mul (numeral_nonneg 8) (atMost_of_certificate (atMost_of_equal h.speed)
      (prove ring ringLaws (.cons r (.cons T (Variables.nil ring))) (.add .zero (.sub .one e0))
      (.add (.sub (.sub .one e0) (.mul (.add .one .one) (.mul e1 e1))) (.mul (.add .one .one)
      (.mul e1 e1))) rfl))
  And.intro
    (atMost_of_certificate (atMost_add e (atMost_add (atMost_zero_square (ring.sub
        (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) T) ring.one)) (atMost_zero_square
        (ring.sub (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) T) ring.one)))) (prove
        ring ringLaws (.cons T (.cons r (Variables.nil ring))) (.add (.mul (.add (.add (.add .one
        .one) .one) .one) (.mul (.add (.add .one .one) .one) e0))
        (.add (.mul (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) (.sub (.sub .one e1) (.mul (.add .one .one) (.mul e0 e0))))
        (.add (.mul (.sub (.mul (.add (.add .one .one) .one) e0) .one) (.sub (.mul (.add (.add .one
        .one) .one) e0) .one)) (.mul (.sub (.mul (.add (.add .one .one) .one) e0) .one)
        (.sub (.mul (.add (.add .one .one) .one) e0) .one)))))
        (.add (.sub (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one)
        (.mul (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) e1)) (.add .zero (.add .zero .zero))) rfl))
    (atMost_of_certificate (atMost_add e (atMost_add (atMost_zero_square (ring.add
        (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) T) ring.one)) (atMost_zero_square
        (ring.add (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) T) ring.one)))) (prove
        ring ringLaws (.cons T (.cons r (Variables.nil ring)))
        (.add (.neg (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.add (.add .one .one)
        .one) e0))) (.add (.mul (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) (.sub (.sub .one e1) (.mul (.add .one .one) (.mul e0
        e0)))) (.add (.mul (.add (.mul (.add (.add .one .one) .one) e0) .one)
        (.add (.mul (.add (.add .one .one) .one) e0) .one)) (.mul (.add (.mul (.add (.add .one .one)
        .one) e0) .one) (.add (.mul (.add (.add .one .one) .one) e0) .one)))))
        (.add (.sub (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one)
        (.mul (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) e1)) (.add .zero (.add .zero .zero))) rfl))

private theorem slope_factor (h : Factors T r u) : Within (ring.add ring.one u) (ring.add ring.one
    r) :=
  And.intro (atMost_add (atMost_refl ring.one) h.below)
    (atMost_of_certificate (atMost_add h.slope (atMost_add h.low (numeral_nonneg 1)))
        (prove ring ringLaws (.cons u (.cons r (Variables.nil ring))) (.add (.neg (.add .one e0))
        (.add e0 (.add e1 (.add .one .one)))) (.add (.add .one e1) (.add .zero (.add .zero .zero)))
        rfl))

private theorem slope_factor_two (h : Factors T r u) : Within (ring.add ring.one u) (ring.add
    ring.one ring.one) :=
  (slope_factor h).weaken (atMost_add (atMost_refl ring.one) h.high)

private theorem slope_bound (h : Admissible T Y) : Within Y ring.one :=
  have f := factors h
  And.intro
    (atMost_of_twice (atMost_of_certificate (atMost_add (atMost_zero_square (ring.sub
        ring.one Y)) (atMost_add h f.high)) (prove ring ringLaws (.cons Y (.cons T
        (Variables.nil ring))) (.add (.add e0 e0) (.add (.mul (.sub .one e0) (.sub .one e0))
        (.add (.sub .one (.mul (.add .one .one) (.mul e1 e1))) .one))) (.add (.add .one .one)
        (.add .zero (.add (.mul e0 e0) (.sub .one (.mul (.add .one .one) (.mul e1 e1)))))) rfl)))
    (atMost_of_twice (atMost_of_certificate (atMost_add (atMost_zero_square (ring.add
        ring.one Y)) (atMost_add h f.high)) (prove ring ringLaws (.cons Y (.cons T
        (Variables.nil ring))) (.add (.add (.neg e0) (.neg e0)) (.add (.mul (.add .one e0)
        (.add .one e0)) (.add (.sub .one (.mul (.add .one .one) (.mul e1 e1))) .one)))
        (.add (.add .one .one) (.add .zero (.add (.mul e0 e0) (.sub .one (.mul (.add .one .one)
        (.mul e1 e1)))))) rfl)))

/-! ### The derivatives in `t` and the second derivative in `x` -/

private theorem linear_product {b : RealNumber} (h : Factors T r u) (k : Within b (ring.add ring.one
    r)) :
    Within (ring.mul (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one)
        ring.one) (ring.mul T b)) (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
        ring.one) :=
  have square : AtMost (ring.mul (ring.add (ring.add (ring.add (ring.add ring.one ring.one)
      ring.one) ring.one) ring.one) (ring.mul (ring.sub (ring.add (ring.add ring.one ring.one)
      ring.one) (ring.mul (ring.add ring.one ring.one) r)) (ring.add ring.one r))) (ring.mul
      (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) (ring.add (ring.add
      (ring.add ring.one ring.one) ring.one) ring.one)) :=
    atMost_of_certificate (atMost_add (atMost_zero_square (ring.sub ring.one (ring.mul
        (ring.add (ring.add ring.one ring.one) ring.one) r))) (atMost_add h.low
        (atMost_zero_square r))) (prove ring ringLaws (.cons r (Variables.nil ring))
        (.add (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
        (.mul (.sub (.add (.add .one .one) .one) (.mul (.add .one .one) e0)) (.add .one e0)))
        (.add (.mul (.sub .one (.mul (.add (.add .one .one) .one) e0)) (.sub .one
        (.mul (.add (.add .one .one) .one) e0))) (.add e0 (.mul e0 e0))))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.add (.add (.add .one .one) .one)
        .one)) (.add .zero (.add .zero .zero))) rfl)
  have p : Within (ring.mul (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
      ring.one) ring.one) (ring.mul (ring.mul (ring.add (ring.add (ring.add ring.one ring.one)
      ring.one) ring.one) T) b)) (ring.mul (ring.add (ring.add (ring.add (ring.add ring.one
      ring.one) ring.one) ring.one) ring.one) (ring.mul (ring.sub (ring.add (ring.add ring.one
      ring.one) ring.one) (ring.mul (ring.add ring.one ring.one) r)) (ring.add ring.one r))) :=
    Within.mul (Within.of_nonneg (b := (ring.add (ring.add (ring.add (ring.add ring.one ring.one)
        ring.one) ring.one) ring.one)) (numeral_nonneg 4)) ((speed_four h).mul k)
  And.intro
    (atMost_of_multiple 3 (atMost_trans (atMost_of_equal
      (prove ring ringLaws (.cons T (.cons b (Variables.nil ring))) (.mul (.add (.add (.add .one
          .one) .one) .one) (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.mul e0
          e1))) (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
          (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0) e1)) rfl)) (atMost_trans p.left
          square)))
    (atMost_of_multiple 3 (atMost_trans (atMost_of_equal
      (prove ring ringLaws (.cons T (.cons b (Variables.nil ring))) (.mul (.add (.add (.add .one
          .one) .one) .one) (.neg (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
          (.mul e0 e1)))) (.neg (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
          (.mul (.mul (.add (.add (.add .one .one) .one) .one) e0) e1))) rfl)) (atMost_trans
          p.right square)))

/-- Five times the second derivative in `x` is at most `4` in absolute value. -/
theorem profileSecond_bound (h : Admissible T Y) : Within (ring.mul (ring.add (ring.add (ring.add
    (ring.add ring.one ring.one) ring.one) ring.one) ring.one) (profileSecond T Y)) (ring.add
    (ring.add (ring.add ring.one ring.one) ring.one) ring.one) :=
  have f := factors h
  (linear_product f (slope_factor f)).neg.congr
    (prove ring ringLaws (.cons T (.cons Y (Variables.nil ring)))
        (.neg (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.mul e0 (.add .one
        (.mul e1 e1))))) (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.neg (.mul e0
        (.add .one (.mul e1 e1))))) rfl) (ringLaws.refl _)

/-- Five times the second derivative in `t` is at most `2` in absolute value. -/
theorem profileAcceleration_bound (h : Admissible T Y) :
    Within (ring.mul (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one)
        ring.one) (profileAcceleration T)) (ring.add ring.one ring.one) :=
  have f := factors h
  have b : Within (ring.mul (ring.add ring.one ring.one) (ring.sub ring.one (ring.mul T T)))
      (ring.add ring.one (ring.sub ring.one (ring.mul (ring.add ring.one ring.one) (ring.mul T T))))
      :=
    And.intro (atMost_of_equal (prove ring ringLaws (.cons T (Variables.nil ring)) (.mul (.add .one
        .one) (.sub .one (.mul e0 e0))) (.add .one (.sub .one (.mul (.add .one .one) (.mul e0 e0))))
        rfl))
      (atMost_of_certificate (atMost_add (atMost_add f.low f.low) (numeral_nonneg 1))
          (prove ring ringLaws (.cons T (Variables.nil ring)) (.add (.neg (.mul (.add .one .one)
          (.sub .one (.mul e0 e0)))) (.add (.add (.sub .one (.mul (.add .one .one) (.mul e0 e0)))
          (.sub .one (.mul (.add .one .one) (.mul e0 e0)))) (.add .one .one))) (.add (.add .one
          (.sub .one (.mul (.add .one .one) (.mul e0 e0)))) (.add (.add .zero .zero) .zero)) rfl))
  have p := linear_product f b
  And.intro
    (atMost_of_twice (atMost_of_certificate p.left (prove ring ringLaws (.cons T (Variables.nil
        ring)) (.add (.add (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.mul e0
        (.sub .one (.mul e0 e0)))) (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
        (.mul e0 (.sub .one (.mul e0 e0))))) (.add (.add (.add .one .one) .one) .one))
        (.add (.add (.add .one .one) (.add .one .one)) (.mul (.add (.add (.add (.add .one .one)
        .one) .one) .one) (.mul e0 (.mul (.add .one .one) (.sub .one (.mul e0 e0)))))) rfl)))
    (atMost_of_twice (atMost_of_certificate p.right (prove ring ringLaws (.cons T (Variables.nil
        ring)) (.add (.add (.neg (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.mul e0
        (.sub .one (.mul e0 e0))))) (.neg (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
        (.mul e0 (.sub .one (.mul e0 e0)))))) (.add (.add (.add .one .one) .one) .one))
        (.add (.add (.add .one .one) (.add .one .one))
        (.neg (.mul (.add (.add (.add (.add .one .one) .one) .one) .one) (.mul e0 (.mul (.add .one
        .one) (.sub .one (.mul e0 e0))))))) rfl)))

/-! ### The third and the fourth derivative in `x` -/

/-- The third derivative in `x` is at most `2` in absolute value. -/
theorem profileThird_bound (h : Admissible T Y) : Within (profileThird T Y) (ring.add ring.one
    ring.one) :=
  have f := factors h
  have z := atMost_zero_square T
  have factor : Within (ring.sub ring.one (ring.mul (ring.add (ring.add ring.one ring.one) ring.one)
      (ring.mul T T))) ring.one :=
    And.intro (atMost_of_certificate (atMost_add z (atMost_add z z)) (prove ring ringLaws
        (.cons T (Variables.nil ring)) (.add (.sub .one (.mul (.add (.add .one .one) .one) (.mul e0
        e0))) (.add (.mul e0 e0) (.add (.mul e0 e0) (.mul e0 e0)))) (.add .one (.add .zero
        (.add .zero .zero))) rfl))
      (atMost_of_twice (atMost_of_certificate (atMost_add f.low (atMost_add f.low
          (atMost_add f.low one_nonneg))) (prove ring ringLaws (.cons T (Variables.nil ring))
          (.add (.add (.neg (.sub .one (.mul (.add (.add .one .one) .one) (.mul e0 e0))))
          (.neg (.sub .one (.mul (.add (.add .one .one) .one) (.mul e0 e0))))) (.add (.sub .one
          (.mul (.add .one .one) (.mul e0 e0))) (.add (.sub .one (.mul (.add .one .one) (.mul e0
          e0))) (.add (.sub .one (.mul (.add .one .one) (.mul e0 e0))) .one)))) (.add (.add .one
          .one) (.add .zero (.add .zero (.add .zero .zero)))) rfl)))
  (((slope_bound h).mul (slope_factor_two f)).mul factor).neg.congr (ringLaws.refl _)
    (prove ring ringLaws (Variables.nil ring) (.mul (.mul .one (.add .one .one)) .one) (.add .one
        .one) rfl)

private theorem first_factors (h : Factors T r u) :
    Within (ring.mul (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) T) (ring.add
        ring.one u)) (ring.sub (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul (ring.add
        ring.one ring.one) (ring.mul r r))) :=
  have room : AtMost (ring.mul (ring.sub (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) (ring.mul (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) r)) (ring.add ring.one r))
      (ring.mul (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) (ring.sub
      (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul (ring.add ring.one ring.one)
      (ring.mul r r)))) :=
    atMost_of_certificate (atMost_zero_square (ring.sub ring.one r)) (prove ring ringLaws (.cons r
        (Variables.nil ring)) (.add
        (.mul (.sub (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one)
        (.mul (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) e0)) (.add .one e0)) (.mul (.sub .one e0) (.sub .one e0)))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.sub (.add (.add .one .one) .one)
        (.mul (.add .one .one) (.mul e0 e0)))) .zero) rfl)
  have p := ((speed_twelve h).mul (slope_factor h)).weaken room
  And.intro
    (atMost_of_multiple 3 (atMost_trans (atMost_of_equal
      (prove ring ringLaws (.cons T (.cons u (Variables.nil ring))) (.mul (.add (.add (.add .one
          .one) .one) .one) (.mul (.mul (.add (.add .one .one) .one) e0) (.add .one e1)))
          (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.add (.add .one .one) .one)
          e0)) (.add .one e1)) rfl)) p.left))
    (atMost_of_multiple 3 (atMost_trans (atMost_of_equal
      (prove ring ringLaws (.cons T (.cons u (Variables.nil ring))) (.mul (.add (.add (.add .one
          .one) .one) .one) (.neg (.mul (.mul (.add (.add .one .one) .one) e0) (.add .one e1))))
          (.neg (.mul (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.add (.add .one .one)
          .one) e0)) (.add .one e1))) rfl)) p.right))

private theorem last_factor (h : Factors T r u) :
    Within (ring.mul (ring.add ring.one ring.one) (ring.add (ring.sub ring.one (ring.mul (ring.add
        (ring.add ring.one ring.one) ring.one) (ring.mul T T))) (ring.mul u (ring.sub (ring.add
        (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one)
        ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) (ring.mul (ring.add
        (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
        (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one)
        ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
        ring.one) (ring.mul T T)))))) (ring.mul (ring.add (ring.add ring.one ring.one) ring.one)
        (ring.add ring.one (ring.mul (ring.add (ring.add (ring.add (ring.add (ring.add ring.one
        ring.one) ring.one) ring.one) ring.one) ring.one) (ring.mul r r)))) :=
  have e : Equal (ring.mul (ring.add ring.one ring.one) (ring.add (ring.sub ring.one (ring.mul
      (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul T T))) (ring.mul u (ring.sub
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add ring.one
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) (ring.mul
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) (ring.mul T T))))))
      (ring.add (ring.sub (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) r) ring.one)
          (ring.mul u (ring.add (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul (ring.add
          (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
          (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one)
          ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
          ring.one) r)))) :=
    eqv_of_sum ringLaws (ringLaws.mul_congr (ringLaws.refl (ring.neg (ring.add (ring.add (ring.add
        ring.one ring.one) ring.one) (ring.mul (ring.add (ring.add (ring.add (ring.add (ring.add
        (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
        ring.one ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
        ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) u)))) h.speed) (prove ring
        ringLaws (.cons T (.cons u (.cons r (Variables.nil ring)))) (.add (.mul (.add .one .one)
        (.add (.sub .one (.mul (.add (.add .one .one) .one) (.mul e0 e0))) (.mul e1
        (.sub (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) (.mul (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0
        e0)))))) (.mul (.neg (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e1))) (.sub .one e2)))
        (.add (.add (.sub (.mul (.add (.add .one .one) .one) e2) .one) (.mul e1
        (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e2))))
        (.mul (.neg (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e1))) (.mul (.add .one .one)
        (.mul e0 e0)))) rfl)
  have weight : AtMost ring.zero (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
      (ring.mul (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) r)) :=
    atMost_of_certificate (atMost_add (atMost_zero_mul (numeral_nonneg 14) h.low)
        (numeral_nonneg 2)) (prove ring ringLaws (.cons r (Variables.nil ring)) (.add .zero
        (.add (.mul (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0) (.add (.add .one .one)
        .one))) (.add (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0)) (.add .zero .zero)) rfl)
  have gap := atMost_iff_sub.mp h.below
  have q := atMost_zero_square (ring.sub ring.one r)
  Within.congr (ringLaws.symm e) (ringLaws.refl _) (And.intro
    (atMost_of_certificate (atMost_add (atMost_zero_mul gap weight) (atMost_add
        (atMost_zero_mul (numeral_nonneg 2) q) one_nonneg)) (prove ring ringLaws (.cons r (.cons u
        (Variables.nil ring))) (.add (.add (.sub (.mul (.add (.add .one .one) .one) e0) .one)
        (.mul e1 (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0)))) (.add (.mul (.sub e0 e1)
        (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0)))
        (.add (.mul (.add (.add .one .one) .one) (.mul (.sub .one e0) (.sub .one e0))) .one)))
        (.add (.mul (.add (.add .one .one) .one) (.add .one
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e0 e0))))
        (.add .zero (.add .zero .zero))) rfl))
    (atMost_of_certificate (atMost_add (atMost_zero_mul h.slope weight) (atMost_add
        (atMost_zero_mul (numeral_nonneg 2) h.low) (atMost_add (atMost_zero_mul (numeral_nonneg
        17) (atMost_zero_square r)) (numeral_nonneg 1)))) (prove ring ringLaws (.cons r (.cons u
        (Variables.nil ring))) (.add (.neg (.add (.sub (.mul (.add (.add .one .one) .one) e0) .one)
        (.mul e1 (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0))))) (.add (.mul e1
        (.add (.add (.add .one .one) .one)
        (.mul (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) e0)))
        (.add (.mul (.add (.add .one .one) .one) e0)
        (.add (.mul (.add (.add (.add
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0 e0))
        (.add .one .one))))) (.add (.mul (.add (.add .one .one) .one) (.add .one
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul e0 e0))))
        (.add .zero (.add .zero (.add .zero .zero)))) rfl)))

private theorem quadratic_bound (s : RealNumber) :
    AtMost (ring.mul (ring.sub (ring.add (ring.add ring.one ring.one) ring.one) (ring.mul (ring.add
        ring.one ring.one) s)) (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) (ring.add
        ring.one (ring.mul (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one)
        ring.one) ring.one) ring.one) ring.one) s)))) (ring.add (ring.add (ring.add (ring.add
        (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
        (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
        (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
        ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
        ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
        ring.one) :=
  have bound (e : RealNumber) : AtMost (ring.mul (ring.sub (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) (ring.mul (ring.add ring.one ring.one) e)) (ring.add
      ring.one (ring.mul (ring.add ring.one ring.one) e))) (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
      (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
      ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
      ring.one) :=
    atMost_of_certificate (atMost_zero_square (ring.sub (ring.add (ring.add (ring.add ring.one
        ring.one) ring.one) ring.one) (ring.mul (ring.add ring.one ring.one) e))) (prove ring
        ringLaws (.cons e (Variables.nil ring))
        (.add (.mul (.sub (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one)
        .one) .one) .one) .one) .one) (.mul (.add .one .one) e0)) (.add .one (.mul (.add .one .one)
        e0))) (.mul (.sub (.add (.add (.add .one .one) .one) .one) (.mul (.add .one .one) e0))
        (.sub (.add (.add (.add .one .one) .one) .one) (.mul (.add .one .one) e0))))
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .zero) rfl)
  atMost_congr (prove ring ringLaws (.cons s (Variables.nil ring))
      (.mul (.sub (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
      .one) .one) .one) (.mul (.add .one .one) (.mul (.add (.add .one .one) .one) e0))) (.add .one
      (.mul (.add .one .one) (.mul (.add (.add .one .one) .one) e0)))) (.mul (.sub (.add (.add .one
      .one) .one) (.mul (.add .one .one) e0)) (.mul (.add (.add .one .one) .one) (.add .one
      (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) e0)))) rfl)
    (ringLaws.refl _) (bound (ring.mul (ring.add (ring.add ring.one ring.one) ring.one) s))

/-- Six times the fourth derivative in `x` is at most `25` in absolute value. -/
theorem profileFourth_bound (h : Admissible T Y) : Within (ring.mul (ring.add (ring.add (ring.add
    (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one) ring.one) (profileFourth T
    Y)) (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
    (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add
    (ring.add (ring.add (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one)
    ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
    ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one) ring.one)
    ring.one) ring.one) ring.one) ring.one) :=
  have f := factors h
  have swap (a b : RealNumber) : Equal (ring.mul (ring.mul (ring.mul (ring.add (ring.add ring.one
      ring.one) ring.one) T) a) (ring.mul (ring.add ring.one ring.one) b)) (ring.mul (ring.add
      (ring.add (ring.add (ring.add (ring.add ring.one ring.one) ring.one) ring.one) ring.one)
      ring.one) (ring.mul (ring.mul T a) b)) :=
    prove ring ringLaws (.cons T (.cons a (.cons b (Variables.nil ring))))
        (.mul (.mul (.mul (.add (.add .one .one) .one) e0) e1) (.mul (.add .one .one) e2))
        (.mul (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one) (.mul (.mul e0 e1)
        e2)) rfl
  (((first_factors f).mul (last_factor f)).weaken (quadratic_bound _)).congr (swap _ _)
    (ringLaws.refl _)

end Omega.GridScheme
