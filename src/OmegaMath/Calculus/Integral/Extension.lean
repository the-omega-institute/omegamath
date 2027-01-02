/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Mesh

/-!
Omega original.

Interval extensions on a rational interval `D`: maps from intervals to intervals whose values are
ordered and become smaller with the input, together with a rate that tells how narrow an input must
be for a given width of the value. Sums and multiples of interval extensions are interval
extensions.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point)

/-- A monotone interval map on `D`: a map from intervals to intervals that sends ordered intervals
inside `D` to ordered intervals, and smaller inputs to smaller outputs. -/
structure IntervalMap (D : RatioInterval) where
  toFun : RatioInterval → RatioInterval
  ordered : ∀ I, Ordered I → Inside I D → Ordered (toFun I)
  inside : ∀ I J, Ordered I → Inside I J → Inside J D → Inside (toFun I) (toFun J)

/-- An interval extension on `D`: a monotone interval map with a rate. The rate gives for every
`ε > 0` a width `precision ε > 0` such that intervals inside `D` of at most that width have a value
of width at most `ε`.

The interval `[x, x]` has width zero, so the rate forces the value there to be a single rational
number (`Extension.same_point`). A function with an irrational value at one rational point of `D`
therefore has no interval extension on `D`. For the square root on an interval of positive length
this is proved in `Extension.not_square_root`. The exponential function, the sine, the cosine and
the logarithm have irrational values at every rational number in their domain except `0`, `0`, `0`
and `1`. Hence none of them has an interval extension, except on a domain that is only that point.
This is proved in `OmegaMath.Calculus.Functions.IrrationalValues.Extensions` and
`OmegaMath.Calculus.Functions.IrrationalValues.Logarithm`.
`StreamExtension` allows irrational values. -/
structure Extension (D : RatioInterval) where
  map : IntervalMap D
  precision : FiniteRatio → FiniteRatio
  precision_pos : ∀ ε, Lt zero ε → Lt zero (precision ε)
  narrow : ∀ ε I, Lt zero ε → Ordered I → Inside I D → Le I.width (precision ε) →
    Le (map.toFun I).width ε

namespace IntervalMap

variable {D : RatioInterval}

/-- A monotone interval map takes equal values at equal intervals. -/
theorem congr (F : IntervalMap D) {I J : RatioInterval} (o : Ordered I) (h : Inside I D)
    (e : Same I J) : Same (F.toFun I) (F.toFun J) :=
  have back : Same J I := RatioInterval.same_symm e
  have hJ : Inside J D := RatioInterval.inside_trans (RatioInterval.inside_of_same back) h
  RatioInterval.same_of_inside (F.inside I J o (RatioInterval.inside_of_same e) hJ)
    (F.inside J I (RatioInterval.ordered_congr e o) (RatioInterval.inside_of_same back) h)

/-- The sum of two monotone interval maps. -/
def add (F G : IntervalMap D) : IntervalMap D where
  toFun I := (F.toFun I).add (G.toFun I)
  ordered I o h := RatioInterval.ordered_add (F.ordered I o h) (G.ordered I o h)
  inside I J o h g := RatioInterval.inside_add (F.inside I J o h g) (G.inside I J o h g)

/-- The multiple of a monotone interval map by a number of either sign. -/
def smul (c : FiniteRatio) (F : IntervalMap D) : IntervalMap D where
  toFun I := (point c).mul (F.toFun I)
  ordered _ _ _ := RatioInterval.ordered_mul _ _
  inside I J o h g := RatioInterval.mul_inside (FiniteRatio.le_refl c)
    (F.ordered I o (RatioInterval.inside_trans h g)) (RatioInterval.inside_refl _)
    (F.inside I J o h g)

end IntervalMap

namespace Extension

variable {D : RatioInterval}

/-- The value of an interval extension at `[x, x]` is a single rational number. The function that it
extends takes this value at `x`. -/
theorem same_point (F : Extension D) {x : FiniteRatio} (h : Inside (point x) D) :
    Same (F.map.toFun (point x)) (point (F.map.toFun (point x)).lower) :=
  let J := F.map.toFun (point x)
  have o : Ordered (point x) := FiniteRatio.le_refl x
  have small (ε : FiniteRatio) (hε : Lt zero ε) : Le J.width ε :=
    F.narrow ε (point x) hε o h (FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (FiniteRatio.sub_self x))
      (FiniteRatio.le_of_lt (F.precision_pos ε hε)))
  And.intro (equivalent_refl _) (FiniteRatio.le_antisymm
    (FiniteRatio.le_of_forall_dyadic (K := one) (fun k => FiniteRatio.sub_le_iff_le_add.mp
      (FiniteRatio.le_trans (small _ (FiniteRatio.dyadic_pos k))
        (FiniteRatio.ge_of_equivalent (FiniteRatio.one_mul _)))))
    (F.map.ordered (point x) o h))

/-- If `M ≥ 0`, `ε > 0` and `w ≤ ε / (M + 1)`, then `M w ≤ ε`. -/
theorem mul_share_le {M w ε : FiniteRatio} (hM : Le zero M) (hε : Lt zero ε)
    (h : Le w (ε.mul (M.add one).inv)) : Le (M.mul w) ε :=
  have pos : Lt zero (M.add one) := FiniteRatio.lt_of_le_of_lt hM
    (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one M)
  have part : Le zero (ε.mul (M.add one).inv) :=
    FiniteRatio.mul_nonneg (FiniteRatio.le_of_lt hε)
      (FiniteRatio.inv_nonneg (FiniteRatio.le_of_lt pos))
  FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left hM h)
    (FiniteRatio.le_trans
      (FiniteRatio.mul_le_mul_of_nonneg_right part
        (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one M)))
      (FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.mul_comm _ _)
        (FiniteRatio.inv_mul_cancel_right (FiniteRatio.ne_zero_of_pos pos) ε))))

/-- For `M ≥ 0` and `ε > 0` the ratio `ε / (M + 1)` is positive. -/
theorem share_pos {M ε : FiniteRatio} (hM : Le zero M) (hε : Lt zero ε) :
    Lt zero (ε.mul (M.add one).inv) :=
  FiniteRatio.mul_pos hε (FiniteRatio.inv_pos_iff.mpr (FiniteRatio.lt_of_le_of_lt hM
    (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one M)))

/-- A monotone interval map whose values are at most `M` times as wide as the inputs is an interval
extension with the rate `ε / (M + 1)`. -/
def ofFactor (F : IntervalMap D) (M : FiniteRatio) (hM : Le zero M)
    (h : ∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) : Extension D where
  map := F
  precision ε := ε.mul (M.add one).inv
  precision_pos _ hε := share_pos hM hε
  narrow _ I hε o i l := FiniteRatio.le_trans (h I o i) (mul_share_le hM hε l)

/-- The sum of two interval extensions, with the smaller of the two rates at `ε / 2`. -/
def add (F G : Extension D) : Extension D where
  map := F.map.add G.map
  precision ε := FiniteRatio.min (F.precision ε.half) (G.precision ε.half)
  precision_pos ε hε := FiniteRatio.min_elim (Lt zero)
    (F.precision_pos ε.half (FiniteRatio.half_pos hε))
    (G.precision_pos ε.half (FiniteRatio.half_pos hε))
  narrow ε I hε o i l :=
    have hh := FiniteRatio.half_pos hε
    FiniteRatio.le_congr (equivalent_symm (RatioInterval.width_add _ _))
      (FiniteRatio.half_add_half ε)
      (FiniteRatio.add_le_add
        (F.narrow ε.half I hh o i (FiniteRatio.le_trans l (FiniteRatio.min_le_left _ _)))
        (G.narrow ε.half I hh o i (FiniteRatio.le_trans l (FiniteRatio.min_le_right _ _))))

/-- The multiple of an interval extension by a number `c` of either sign, with the rate at
`ε / (|c| + 1)`. -/
def smul (c : FiniteRatio) (F : Extension D) : Extension D where
  map := F.map.smul c
  precision ε := F.precision (ε.mul (c.abs.add one).inv)
  precision_pos _ hε := F.precision_pos _ (share_pos (FiniteRatio.abs_nonneg c) hε)
  narrow _ I hε o i l :=
    let J := F.map.toFun I
    have nonneg : Le zero J.width := FiniteRatio.sub_nonneg_iff.mpr (F.map.ordered I o i)
    have size : Le (point c).magnitude c.abs :=
      FiniteRatio.max_le (FiniteRatio.le_refl _) (FiniteRatio.le_refl _)
    have bound : Le ((point c).mul J).width.abs (c.abs.mul J.width) :=
      FiniteRatio.le_trans (RatioInterval.abs_width_mul_le (point c) J)
        (FiniteRatio.le_congr (equivalent_symm (RatioPolynomial.ratiosLaws.add_of_right_zero _
            (RatioPolynomial.ratiosLaws.mul_of_right_zero _ (FiniteRatio.abs_sub_self c))))
          (equivalent_refl _)
          (FiniteRatio.mul_le_mul size (FiniteRatio.le_of_equivalent
            (FiniteRatio.abs_of_nonneg nonneg)) (FiniteRatio.abs_nonneg _)
            (FiniteRatio.abs_nonneg c)))
    FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_trans bound
      (mul_share_le (FiniteRatio.abs_nonneg c) hε
        (F.narrow _ I (share_pos (FiniteRatio.abs_nonneg c) hε) o i l)))

end Extension

end Omega.Integral
