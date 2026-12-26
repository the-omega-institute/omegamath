/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Jet
public import OmegaMath.Data.FiniteRatio.NatDiv

/-!
Omega original.

The polynomial `1 - 2 X + X³` at `x = 1` with the step `h = 1/2`, worked out in rational numbers:
the interval that contains the increment, the interval that contains the error of the tangent,
and the exact error of the second-order jet. Another polynomial shows that Horner's interval value
can be strictly narrower than the power-sum value.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial.Example

open FiniteRatio (Le Equivalent zero one natDiv)
open CoeffList (hasse)
open RatioInterval (Mem Same Inside)

/-- The natural number two. -/
abbrev two : Nat := Nat.one.succ
/-- The natural number three. -/
abbrev three : Nat := two.succ
/-- The natural number eight. -/
abbrev eight : Nat := two.mul (two.mul two)
/-- The natural number nine. -/
abbrev nine : Nat := three.mul three
/-- The natural number eleven. -/
abbrev eleven : Nat := eight.add three
/-- The natural number nineteen. -/
abbrev nineteen : Nat := eleven.add eight

/-- The ratio one half. -/
def half : FiniteRatio := natDiv Nat.one two

/-- The interval `[1, 3/2]`. -/
def interval : RatioInterval := ⟨one, natDiv three two⟩

/-- The polynomial `1 - 2 X + X³`. -/
def cubic : List FiniteRatio :=
  .cons one (.cons (natDiv two Nat.one).neg (.cons zero (.cons one .nil)))

private theorem start_mem : Mem one interval := RatioInterval.mem_lower interval

private theorem stop_mem : Mem (one.add half) interval :=
  RatioInterval.mem_congr (x := natDiv three two) rfl (RatioInterval.mem_upper interval)

/-- For `1 - 2 X + X³` at `x = 1` and `h = 1/2` the increment is `11/8`; the interval `h p'(I)` with
`I = [1, 3/2]` in power-sum form is `[1/2, 19/8]`, and it contains the increment. -/
theorem increment_example :
    let increment := (value cubic (one.add half)).sub (value cubic one)
    let enclosure := (RatioInterval.point half).mul
      (powerSum (hasse ratios Nat.zero.succ cubic) interval)
    And (Equivalent increment (natDiv eleven eight))
      (And (Same enclosure ⟨natDiv Nat.one two, natDiv nineteen eight⟩)
        (Mem increment enclosure)) :=
  And.intro rfl (And.intro (And.intro rfl rfl)
    (increment_mem_powerSum cubic start_mem stop_mem))

/-- For the same polynomial, point and step the error of the tangent is `7/8`; the interval
`h² p^[2](I)` is `[3/4, 9/8]`, and it contains the error. -/
theorem tangent_example :
    let deviation := ((value cubic (one.add half)).sub (value cubic one)).sub
      (half.mul (derivative Nat.zero.succ cubic one))
    let enclosure := (RatioInterval.point (half.mul half)).mul
      (powerSum (hasse ratios Nat.zero.succ.succ cubic) interval)
    And (Equivalent deviation (natDiv (three.add (two.mul two)) eight))
      (And (Same enclosure ⟨natDiv three (two.mul two), natDiv nine eight⟩)
        (Mem deviation enclosure)) :=
  And.intro rfl (And.intro (And.intro rfl rfl)
    (tangent_error_mem_powerSum cubic start_mem stop_mem))

/-- For the same polynomial, point and step the jet is `(0, 1, 3)`; it predicts `5/4` for the value
`11/8`, and the error `1/8` is the only point of the interval that encloses it. -/
theorem jet_example :
    let deviation := (value cubic (one.add half)).sub (predict (jet cubic one) half)
    let enclosure := (RatioInterval.point (half.mul (half.mul half))).mul
      (horner (hasse ratios Nat.zero.succ.succ.succ cubic) interval)
    And (RingJet2.Equivalent rationalRing (jet cubic one) ⟨zero, one, natDiv three Nat.one⟩)
      (And (Equivalent (predict (jet cubic one) half) (natDiv two.succ.succ.succ (two.mul two)))
        (And (Equivalent deviation (natDiv Nat.one eight))
          (Same enclosure (RatioInterval.point (natDiv Nat.one eight))))) :=
  And.intro (And.intro rfl (And.intro rfl rfl))
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

/-- The polynomial `X - X²`. -/
def parabola : List FiniteRatio := .cons zero (.cons one (.cons one.neg .nil))

/-- The interval `[0, 1]`. -/
def unit : RatioInterval := ⟨zero, one⟩

/-- For `X - X²` on `[0, 1]` Horner's value is `[0, 1]` and the power-sum value is `[-1, 1]`, so the
two forms differ. -/
theorem horner_example :
    And (Same (horner parabola unit) unit)
      (And (Same (powerSum parabola unit) ⟨one.neg, one⟩)
        (Not (Inside (powerSum parabola unit) (horner parabola unit)))) :=
  have direct : Same (horner parabola unit) unit := And.intro rfl rfl
  have powers : Same (powerSum parabola unit) ⟨one.neg, one⟩ := And.intro rfl rfl
  And.intro direct (And.intro powers (fun h =>
    have low : Le zero one.neg := FiniteRatio.le_congr direct.left powers.left h.left
    FiniteRatio.lt_irrefl zero (FiniteRatio.lt_of_le_of_lt low
      (FiniteRatio.lt_congr (FiniteRatio.equivalent_refl _) FiniteRatio.neg_zero
        (FiniteRatio.neg_lt_neg FiniteRatio.zero_lt_one)))))

end Omega.RatioPolynomial.Example
