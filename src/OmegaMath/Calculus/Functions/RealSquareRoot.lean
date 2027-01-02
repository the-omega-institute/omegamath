/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.RealOrder
public import OmegaMath.Calculus.Functions.SquareRoot
public import OmegaMath.Calculus.Integral.Stream.Value

/-!
Omega original.

The square root of a real number that is given by rational intervals. The program replaces negative
ends of the intervals by zero and applies the square root on rational intervals. So it has a value
for every real number. For a number `x` that is at least zero the value is at least zero and its
square is `x`, and no other number has these two properties. The square root of a positive number is
positive.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence.RealNumber

open FiniteRatio (Le zero)
open Polynomial (prove e0 e1)

/-- The intervals of a real number with negative ends replaced by zero. -/
def positivePart (x : RealNumber) (k : Nat) : RatioInterval :=
  ⟨FiniteRatio.max zero (x.val k).lower, FiniteRatio.max zero (x.val k).upper⟩

/-- The intervals with negative ends replaced by zero are a real number, too. -/
theorem isDyadic_positivePart (x : RealNumber) : IsDyadic (positivePart x) :=
  ⟨fun k => FiniteRatio.max_le_max (FiniteRatio.le_refl zero) (x.property.ordered k),
    fun k m l => ⟨FiniteRatio.max_le_max (FiniteRatio.le_refl zero) (x.property.nested k m l).left,
      FiniteRatio.max_le_max (FiniteRatio.le_refl zero) (x.property.nested k m l).right⟩,
    fun k =>
      let I := x.val k
      let w := I.width
      have hw : Le zero w := FiniteRatio.sub_nonneg_iff.mpr (x.property.ordered k)
      have upper : Le (FiniteRatio.max zero I.upper) ((FiniteRatio.max zero I.lower).add w) :=
        FiniteRatio.max_le
          (FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (FiniteRatio.equivalent_refl _)
            (FiniteRatio.add_le_add (FiniteRatio.le_max_left zero I.lower) hw))
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (prove rationalRing
              rationalRingLaws (.cons I.upper (.cons I.lower (.nil rationalRing))) e0
              (e1.add (e0.sub e1)) rfl))
            (FiniteRatio.add_le_add_right (FiniteRatio.le_max_right zero I.lower) w))
      have narrow : Le (positivePart x k).width w := FiniteRatio.sub_le_iff_le_add.mpr upper
      FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg
          (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.max_le_max (FiniteRatio.le_refl zero)
            (x.property.ordered k)))))
        (FiniteRatio.le_trans narrow (FiniteRatio.le_trans (FiniteRatio.le_abs_self w)
          (x.property.rate k)))⟩

/-- A number that is at least zero does not change when negative ends are replaced by zero. -/
theorem positivePart_eq {x : RealNumber} (h : AtMost ring.zero x) :
    Equal ⟨positivePart x, isDyadic_positivePart x⟩ x := fun k =>
  ⟨FiniteRatio.max_le (h k) (x.property.ordered k),
    FiniteRatio.le_trans (x.property.ordered k) (FiniteRatio.le_max_right zero _)⟩

/-! ### The square root -/

/-- An interval that contains all intervals of the number with negative ends replaced by zero. -/
def rootDomain (x : RealNumber) : RatioInterval := ⟨zero, (positivePart x Nat.zero).upper⟩

/-- Every interval of the number with negative ends replaced by zero lies in this interval. -/
theorem inside_rootDomain (x : RealNumber) (k : Nat) :
    Inside (positivePart x k) (rootDomain x) :=
  ⟨FiniteRatio.le_max_left zero _,
    ((isDyadic_positivePart x).nested Nat.zero k (Nat.zero_le k)).right⟩

/-- The square root on the interval that belongs to a real number. -/
def rootExtension (x : RealNumber) : Integral.StreamExtension (rootDomain x) :=
  SquareRoot.sqrt (rootDomain x) (FiniteRatio.le_refl zero)

/-- From this level on the intervals of the square root have at most the given width. -/
def rootModulus (x : RealNumber) (ε : FiniteRatio) : Nat :=
  Nat.max ((rootExtension x).stage ε) ((rootExtension x).precision ε).denPred

/-- The square root of a real number. For a negative number the value is zero. -/
def squareRoot (x : RealNumber) : RealNumber :=
  ⟨sample (sampleLevel (rootModulus x)) ((rootExtension x).along (positivePart x)),
    have h := isDyadic_positivePart x
    isDyadic_sample_of_modulus
      ((rootExtension x).ordered_along h.ordered (inside_rootDomain x))
      ((rootExtension x).nested_along h.ordered h.nested (inside_rootDomain x))
      ((rootExtension x).modulus_along h.ordered (inside_rootDomain x)
        (modulus_of_dyadicRate h.rate))⟩

/-- The square of the square root of a real number that is at least zero is the number. -/
theorem squareRoot_mul_self {x : RealNumber} (h : AtMost ring.zero x) :
    Equal (ring.mul (squareRoot x) (squareRoot x)) x :=
  have positive : Equal (ring.mul (squareRoot x) (squareRoot x))
      ⟨positivePart x, isDyadic_positivePart x⟩ := fun k =>
    let t := (magnitudeLevel (squareRoot x).val).succ
    let n := sampleLevel (rootModulus x) (shift t k)
    have d := isDyadic_positivePart x
    RatioInterval.overlap_of_inside (K := positivePart x n) (d.ordered n)
      (SquareRoot.inside_sqrt_mul_self (FiniteRatio.le_refl zero) (d.ordered n)
        (inside_rootDomain x n) n)
      (d.nested k n (Nat.le_trans (Nat.le_add_right k t)
        (le_sampleLevel (rootModulus x) (shift t k)).left))
  ringLaws.trans positive (positivePart_eq h)

/-- The square root is at least zero. -/
theorem atMost_zero_squareRoot (x : RealNumber) : AtMost ring.zero (squareRoot x) := fun k =>
  have d := isDyadic_positivePart x
  let n := sampleLevel (rootModulus x) k
  FiniteRatio.le_trans (SquareRoot.sqrt_bounds (FiniteRatio.le_refl zero) (d.ordered n)
    (inside_rootDomain x n) n).left ((squareRoot x).property.ordered k)

/-- Two real numbers that are at least zero and have equal squares are equal. -/
theorem equal_of_square {x y : RealNumber} (hx : AtMost ring.zero x) (hy : AtMost ring.zero y)
    (e : Equal (ring.mul x x) (ring.mul y y)) : Equal x y :=
  have less {x y : RealNumber} (hx : AtMost ring.zero x)
      (e : Equal (ring.mul x x) (ring.mul y y)) : AtMost y x :=
    atMost_iff_not_precedes.mpr (fun l =>
      have sum : Precedes ring.zero.val (ring.add y x).val :=
        precedes_of_precedes_of_atMost (precedes_of_atMost_of_precedes hx l)
          (atMost_congr (ringLaws.add_zero y) (ringLaws.refl _) (atMost_add (atMost_refl y) hx))
      (precedes_zero_mul (precedes_zero_sub l) sum).not_overlap (ringLaws.symm (ringLaws.trans
        (prove ring ringLaws (.cons x (.cons y (.nil ring))) ((e1.sub e0).mul (e1.add e0))
          ((e1.mul e1).sub (e0.mul e0)) rfl)
        (ringLaws.trans (ringLaws.add_congr (ringLaws.symm e) (ringLaws.refl _))
          (ringLaws.add_neg _)))))
  equal_iff_atMost.mpr ⟨less hy (ringLaws.symm e), less hx e⟩

/-- **The square root of a real number.** For a real number `x` that is at least zero, a real number
`y` is equal to the square root of `x` if and only if `y` is at least zero and its square is
`x`. -/
theorem equal_squareRoot_iff {x : RealNumber} (h : AtMost ring.zero x) (y : RealNumber) :
    Iff (Equal y (squareRoot x)) (And (AtMost ring.zero y) (Equal (ring.mul y y) x)) :=
  Iff.intro
    (fun e => ⟨atMost_congr (ringLaws.refl _) (ringLaws.symm e) (atMost_zero_squareRoot x),
      ringLaws.trans (ringLaws.mul_congr e e) (squareRoot_mul_self h)⟩)
    (fun e => equal_of_square e.left (atMost_zero_squareRoot x)
      (ringLaws.trans e.right (ringLaws.symm (squareRoot_mul_self h))))

/-- The square root of a positive number is positive. -/
theorem precedes_zero_squareRoot {x : RealNumber} (h : Precedes ring.zero.val x.val) :
    Precedes ring.zero.val (squareRoot x).val :=
  have e := ringLaws.symm (squareRoot_mul_self (atMost_of_precedes h))
  (nonzero_of_precedes_zero_mul (precedes_of_precedes_of_atMost h (atMost_of_equal e))).elim
    (fun l => False.elim (atMost_iff_not_precedes.mp (atMost_zero_squareRoot x) l)) (fun l => l)

end Omega.RatioInterval.Sequence.RealNumber
