/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Arithmetic.RatioInterval.Product
public import OmegaMath.Arithmetic.RatioInterval.Width

/-!
Omega original.

Intervals of the form `[-e, e]`, the magnitude of a sum of intervals, and the opposite of a sum and
of a product.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open Omega.Polynomial (Variables prove e0 e1)
open FiniteRatio (Le Equivalent zero)

/-- The interval `[-e, e]`. -/
def ball (e : FiniteRatio) : RatioInterval := ⟨e.neg, e⟩

/-- The magnitude of a sum is at most the sum of the magnitudes. -/
theorem magnitude_add_le (I J : RatioInterval) :
    Le (magnitude (I.add J)) ((magnitude I).add (magnitude J)) :=
  FiniteRatio.max_le
    (FiniteRatio.le_trans (FiniteRatio.abs_add_le I.lower J.lower)
      (FiniteRatio.add_le_add (FiniteRatio.le_max_left _ _) (FiniteRatio.le_max_left _ _)))
    (FiniteRatio.le_trans (FiniteRatio.abs_add_le I.upper J.upper)
      (FiniteRatio.add_le_add (FiniteRatio.le_max_right _ _) (FiniteRatio.le_max_right _ _)))

/-- An interval of magnitude at most `e` lies inside `[-e, e]`. -/
theorem inside_ball {J : RatioInterval} {e : FiniteRatio} (h : Le (magnitude J) e) :
    Inside J (ball e) :=
  And.intro
    (FiniteRatio.abs_le_iff.mp (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) h)).left
    (FiniteRatio.abs_le_iff.mp (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) h)).right

/-- For `e ≥ 0` the interval `[-e, e]` is ordered. -/
theorem ordered_ball {e : FiniteRatio} (h : Le zero e) : Ordered (ball e) :=
  FiniteRatio.le_trans (FiniteRatio.neg_nonpos h) h

/-- For `e ≥ 0` the interval `c + [-e, e]` has magnitude at most `|c| + e`. -/
theorem magnitude_add_ball_le (c : FiniteRatio) {e : FiniteRatio} (h : Le zero e) :
    Le (magnitude ((point c).add (ball e))) (c.abs.add e) :=
  have size : Le e.abs e := FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg h)
  FiniteRatio.le_trans (magnitude_add_le (point c) (ball e))
    (FiniteRatio.add_le_add (FiniteRatio.max_le (FiniteRatio.le_refl _) (FiniteRatio.le_refl _))
      (FiniteRatio.max_le (FiniteRatio.le_trans
        (FiniteRatio.le_of_equivalent (FiniteRatio.abs_neg e)) size) size))

/-- The width of `c + [-e, e]` is `2 e`. -/
theorem width_add_ball (c e : FiniteRatio) :
    Equivalent ((point c).add (ball e)).width (e.add e) :=
  prove rationalRing rationalRingLaws (.cons c (.cons e (Variables.nil rationalRing)))
    (.sub (.add e0 e1) (.add e0 (.neg e1))) (.add e1 e1) rfl

/-- The opposite of a sum is the sum of the opposite intervals. -/
theorem neg_add (I J : RatioInterval) : Same (I.add J).neg (I.neg.add J.neg) :=
  have e (x y : FiniteRatio) : Equivalent (x.add y).neg (x.neg.add y.neg) :=
    prove rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil rationalRing)))
      (.neg (.add e0 e1)) (.add (.neg e0) (.neg e1)) rfl
  And.intro (e _ _) (e _ _)

/-- The product with an opposite interval is the opposite of the product. -/
theorem mul_neg (I J : RatioInterval) : Same (I.mul J.neg) (I.mul J).neg :=
  same_trans (mul_comm _ _) (same_trans (neg_mul _ _) (neg_congr (mul_comm _ _)))

end Omega.RatioInterval
