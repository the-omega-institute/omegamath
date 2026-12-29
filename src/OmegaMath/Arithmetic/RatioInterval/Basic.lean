/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

Closed intervals of exact finite ratios and their arithmetic. An interval is a pair of
endpoints that need not be in order; sums, negatives, products and reciprocals are defined
for every pair.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- An interval of exact ratios, given by its two endpoints. They need not be in order. -/
structure RatioInterval where
  lower : FiniteRatio
  upper : FiniteRatio

namespace RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)

/-- The interval `[c, c]`. -/
def point (c : FiniteRatio) : RatioInterval := ⟨c, c⟩

/-- The sum, endpoint by endpoint. -/
def add (I J : RatioInterval) : RatioInterval :=
  ⟨I.lower.add J.lower, I.upper.add J.upper⟩

/-- The reflected interval. -/
def neg (I : RatioInterval) : RatioInterval := ⟨I.upper.neg, I.lower.neg⟩

/-- The product: from the least to the greatest of the four endpoint products. -/
def mul (I J : RatioInterval) : RatioInterval :=
  ⟨FiniteRatio.min (FiniteRatio.min (I.lower.mul J.lower) (I.lower.mul J.upper))
      (FiniteRatio.min (I.upper.mul J.lower) (I.upper.mul J.upper)),
    FiniteRatio.max (FiniteRatio.max (I.lower.mul J.lower) (I.lower.mul J.upper))
      (FiniteRatio.max (I.upper.mul J.lower) (I.upper.mul J.upper))⟩

/-- The inverted interval: the reciprocal of the upper endpoint, then of the lower one. -/
def inv (I : RatioInterval) : RatioInterval := ⟨I.upper.inv, I.lower.inv⟩

/-- The upper endpoint minus the lower endpoint. It is negative for a reversed interval. -/
def width (I : RatioInterval) : FiniteRatio := I.upper.sub I.lower

/-- The larger absolute value of the two endpoints. -/
def magnitude (I : RatioInterval) : FiniteRatio := FiniteRatio.max I.lower.abs I.upper.abs

/-- Both pairs of endpoints agree as ratios. -/
def Same (I J : RatioInterval) : Prop :=
  And (Equivalent I.lower J.lower) (Equivalent I.upper J.upper)

/-- Each lower endpoint is at most the other upper endpoint. -/
def Overlap (I J : RatioInterval) : Prop :=
  And (Le I.lower J.upper) (Le J.lower I.upper)

/-- The endpoints are in order. -/
def Ordered (I : RatioInterval) : Prop := Le I.lower I.upper

/-- The lower endpoint of `J` is at most that of `I`, and the upper endpoint of `I` is at most that
of `J`. For ordered `I`, every point of `I` is then a point of `J`. -/
def Inside (I J : RatioInterval) : Prop :=
  And (Le J.lower I.lower) (Le I.upper J.upper)

/-- `x` lies between the two endpoints, whichever of them is the smaller. -/
def Mem (x : FiniteRatio) (I : RatioInterval) : Prop :=
  And (Le (FiniteRatio.min I.lower I.upper) x) (Le x (FiniteRatio.max I.lower I.upper))

/-- Both endpoints are positive or both are negative. -/
def AvoidsZero (I : RatioInterval) : Prop :=
  Or (And (Lt zero I.lower) (Lt zero I.upper)) (And (Lt I.lower zero) (Lt I.upper zero))

end RatioInterval

end Omega
