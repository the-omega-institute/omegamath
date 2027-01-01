/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Exponential.Series

/-!
Omega original.

The exponential function, the cosine and the sine on every rational interval, as stream extensions.
Their values at a rational point do not depend on the interval. The exponential function is its own
primitive, the sine is a primitive of the cosine, and minus the cosine is a primitive of the sine.
The integrals of the three functions between rational points are therefore differences of their
values.

A primitive on `D` is compared with a derivative on a second domain `E`. On a part of `D` outside
`E` the map of the derivative is read outside its domain: the overlap holds there as well, but no
width is promised.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open FiniteRatio (Le Equivalent zero one)
open FiniteRatio (equivalent_refl)
open RatioInterval (Same Inside Overlap point ball)

/-! ### Opposite series -/

/-- Series with equal coefficients have the same enclosures. -/
theorem enclosure_congr {a b : Nat → FiniteRatio} (h : ∀ n, Equivalent (a n) (b n))
    (e : Nat → FiniteRatio) (I : RatioInterval) (n : Nat) :
    Same (enclosure a e I n) (enclosure b e I n) :=
  Nat.rec (motive := fun n => ∀ a b e : Nat → FiniteRatio, (∀ n, Equivalent (a n) (b n)) →
      Same (enclosure a e I n) (enclosure b e I n))
    (fun _ _ _ h => RatioInterval.add_congr (RatioInterval.Sequence.point_congr (h Nat.zero))
      (RatioInterval.same_refl _))
    (fun _ ih a b e h => RatioInterval.add_congr
      (RatioInterval.Sequence.point_congr (h Nat.zero))
      (RatioInterval.mul_congr (RatioInterval.same_refl I)
        (ih (tail a) (tail b) (tail e) (fun k => h k.succ)))) n a b e h

/-- The enclosures of the series with the opposite coefficients are the opposite enclosures. -/
theorem enclosure_neg (a e : Nat → FiniteRatio) (I : RatioInterval) (n : Nat) :
    Same (enclosure (fun k => (a k).neg) e I n) (enclosure a e I n).neg :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio,
      Same (enclosure (fun k => (a k).neg) e I n) (enclosure a e I n).neg)
    (fun a e => RatioInterval.same_symm (RatioInterval.same_trans
      (RatioInterval.neg_add (point (a Nat.zero)) (ball (e Nat.zero)))
      (RatioInterval.add_congr (RatioInterval.same_refl _)
        (And.intro (equivalent_refl _) (FiniteRatio.neg_neg _)))))
    (fun n ih a e => RatioInterval.same_symm (RatioInterval.same_trans
      (RatioInterval.neg_add (point (a Nat.zero)) (I.mul (enclosure (tail a) (tail e) I n)))
      (RatioInterval.add_congr (RatioInterval.same_refl _)
        (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.mul_neg _ _))
          (RatioInterval.mul_congr (RatioInterval.same_refl I)
            (RatioInterval.same_symm (ih (tail a) (tail e)))))))) n a e

/-! ### The coefficient sequences -/

/-- The constant sequence one. -/
def ones : Nat → FiniteRatio := fun _ => one

/-- The sequence `1, 0, -1, 0, 1, ...` of the real parts of the powers of the imaginary unit. -/
def cosSigns : Nat → FiniteRatio := fun n => FiniteRatio.ofInt (JetSeq.trigNumerator n).cos

/-- The sequence `0, 1, 0, -1, 0, ...` of the imaginary parts of the powers of the imaginary
unit. -/
def sinSigns : Nat → FiniteRatio := fun n => FiniteRatio.ofInt (JetSeq.trigNumerator n).sin

/-- The constant sequence one is bounded by one. -/
theorem bounded_ones : Bounded ones := fun _ =>
  FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg
    (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one))

/-- The opposite of a sequence bounded by one is bounded by one. -/
theorem Bounded.neg {s : Nat → FiniteRatio} (h : Bounded s) : Bounded (fun k => (s k).neg) :=
  fun k => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_neg (s k))) (h k)

private theorem bounded_signs (n : Nat) :
    And (Le (cosSigns n).abs one) (Le (sinSigns n).abs one) :=
  Nat.rec (motive := fun n => And (Le (cosSigns n).abs one) (Le (sinSigns n).abs one))
    (And.intro (bounded_ones Nat.zero) (FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg (FiniteRatio.le_refl zero)))
      (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one)))
    (fun n ih => And.intro (FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (FiniteRatio.abs_neg (sinSigns n))) ih.right) ih.left) n

/-- The signs of the cosine are bounded by one. -/
theorem bounded_cosSigns : Bounded cosSigns := fun n => (bounded_signs n).left

/-- The signs of the sine are bounded by one. -/
theorem bounded_sinSigns : Bounded sinSigns := fun n => (bounded_signs n).right

/-! ### The three functions -/

/-- The exponential function `Σ x ^ k / k!` on the rational interval `D` as a stream extension. -/
def exp (D : RatioInterval) : Integral.StreamExtension D := dividedExtension bounded_ones D

/-- The cosine `Σ (-1) ^ k x ^ (2 k) / (2 k)!` on the rational interval `D` as a stream
extension. -/
def cos (D : RatioInterval) : Integral.StreamExtension D := dividedExtension bounded_cosSigns D

/-- The sine `Σ (-1) ^ k x ^ (2 k + 1) / (2 k + 1)!` on the rational interval `D` as a stream
extension. -/
def sin (D : RatioInterval) : Integral.StreamExtension D := dividedExtension bounded_sinSigns D

/-- The values of the exponential function at overlapping intervals overlap at every level, whatever
the two domains are. -/
theorem overlap_exp (D E : RatioInterval) {I J : RatioInterval} (h : Overlap I J) (n : Nat) :
    Overlap (((exp D).map n).toFun I) (((exp E).map n).toFun J) :=
  overlap_dividedExtension bounded_ones D E h n

/-- The values of the cosine at overlapping intervals overlap at every level, whatever the two
domains are. -/
theorem overlap_cos (D E : RatioInterval) {I J : RatioInterval} (h : Overlap I J) (n : Nat) :
    Overlap (((cos D).map n).toFun I) (((cos E).map n).toFun J) :=
  overlap_dividedExtension bounded_cosSigns D E h n

/-- The values of the sine at overlapping intervals overlap at every level, whatever the two domains
are. -/
theorem overlap_sin (D E : RatioInterval) {I J : RatioInterval} (h : Overlap I J) (n : Nat) :
    Overlap (((sin D).map n).toFun I) (((sin E).map n).toFun J) :=
  overlap_dividedExtension bounded_sinSigns D E h n

/-! ### Primitives and integrals -/

/-- The exponential function is a primitive of itself. For rational `x ≤ y` the difference
`exp y - exp x` overlaps `(y - x) exp([x, y])` at every level. If `[x, y]` leaves `E`, no width is
promised for `exp([x, y])`. -/
theorem primitive_exp (D E : RatioInterval) : (exp E).Primitive (exp D).value D :=
  primitive_dividedExtension bounded_ones bounded_ones D E

/-- The sine is a primitive of the cosine. For rational `x ≤ y` the difference `sin y - sin x`
overlaps `(y - x) cos([x, y])` at every level. If `[x, y]` leaves `E`, no width is promised for
`cos([x, y])`. -/
theorem primitive_sin (D E : RatioInterval) : (cos E).Primitive (sin D).value D :=
  primitive_dividedExtension bounded_sinSigns bounded_cosSigns D E

/-- The cosine is a primitive of minus the sine. For rational `x ≤ y` the difference `cos y - cos x`
overlaps `-(y - x) sin([x, y])` at every level. If `[x, y]` leaves `E`, no width is promised for
`sin([x, y])`. -/
theorem primitive_cos (D E : RatioInterval) : (sin E).neg.Primitive (cos D).value D :=
  fun x y l g n =>
    let e := (dividedTail bounded_sinSigns (reach_pos E)).error
    have same : Same (enclosure (divided (fun k => (sinSigns k).neg)) e ⟨x, y⟩ n)
        (enclosure (divided sinSigns) e ⟨x, y⟩ n).neg :=
      RatioInterval.same_trans
        (enclosure_congr (fun k => FiniteRatio.neg_mul (sinSigns k) _) e ⟨x, y⟩ n)
        (enclosure_neg (divided sinSigns) e ⟨x, y⟩ n)
    RatioInterval.overlap_congr (RatioInterval.same_refl _)
      (RatioInterval.mul_congr (RatioInterval.same_refl _) same)
      (primitive_dividedExtension bounded_cosSigns bounded_sinSigns.neg D E x y l g n)

/-- Minus the cosine is a primitive of the sine. For rational `x ≤ y` the difference `cos x - cos y`
overlaps `(y - x) sin([x, y])` at every level. If `[x, y]` leaves `E`, no width is promised for
`sin([x, y])`. -/
theorem primitive_neg_cos (D E : RatioInterval) : (sin E).Primitive (cos D).neg.value D :=
  fun x y l g n => RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.mul_congr (RatioInterval.same_refl _) (RatioInterval.neg_neg _))
    ((primitive_cos D E).neg x y l g n)

/-- The integral of the exponential function from `a` to `b` overlaps `exp b - exp a`, for rational
`a ≤ b`. -/
theorem integral_exp {D : RatioInterval} {a b : FiniteRatio} (hab : Le a b)
    (h : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((exp D).integral a b) ((exp D).difference b a) :=
  (primitive_exp D D).overlap_integral hab h

/-- The integral of the cosine from `a` to `b` overlaps `sin b - sin a`, for rational `a ≤ b`. -/
theorem integral_cos {D : RatioInterval} {a b : FiniteRatio} (hab : Le a b)
    (h : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((cos D).integral a b) ((sin D).difference b a) :=
  (primitive_sin D D).overlap_integral hab h

/-- The integral of the sine from `a` to `b` overlaps `cos a - cos b`, for rational `a ≤ b`. -/
theorem integral_sin {D : RatioInterval} {a b : FiniteRatio} (hab : Le a b)
    (h : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((sin D).integral a b) ((cos D).difference a b) :=
  fun k => RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.same_trans (RatioInterval.add_comm _ _)
      (RatioInterval.add_congr (RatioInterval.neg_neg _) (RatioInterval.same_refl _)))
    ((primitive_neg_cos D D).overlap_integral hab h k)

end Omega.PowerSeries
