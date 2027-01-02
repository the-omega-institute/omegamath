/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Exponential.Trigonometric
public import OmegaMath.Calculus.Functions.SquareRootIntegral
public import OmegaMath.Calculus.Integral.Stream.Between

/-!
Omega original.

Arguments and endpoints given by interval sequences. The addition formulas of the exponential
function, the cosine and the sine hold for intervals: if `K` overlaps `I + J`, the value at `K`
overlaps the formula in the values at `I` and `J`. Applied to every level of three interval
sequences, this gives the formulas for arguments that need not be rational.

The closed values of the integrals hold for endpoints given by interval sequences. Let the endpoints
of the domain `D` be in order, and let `x` and `y` be ordered nested sequences with widths at most
`2 ^ -k`. An endpoint outside `D` is first moved to the nearest point of `D` (`clamped`), on both
sides of every formula. For endpoints in `D` the formulas are the usual ones. For example, with
`D = [0, 1]`, `x = 0` and `y = 2` the integral of the exponential function is `e - 1` and not
`e ^ 2 - 1`.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteRatio (Le zero one)
open RatioInterval (Inside Ordered Overlap point inside_trans)
open RatioInterval.Sequence (IsDyadic overlap_mono)
open Integral (StreamExtension)

/-- The value at a point of an interval lies in the value at the interval, at every level. -/
private theorem at_point {D : RatioInterval} (F : StreamExtension D) {I : RatioInterval}
    {p : FiniteRatio} (hp : Inside (point p) I) (i : Inside I D) (n : Nat) :
    Inside (F.value p n) ((F.map n).toFun I) :=
  (F.map n).inside _ I (RatioInterval.ordered_point p) hp i

namespace PowerSeries

section Formulas

variable {D E F I J K : RatioInterval}

/-- `exp(x + y) = exp(x) exp(y)` on intervals: if `K` overlaps `I + J`, the value at `K` overlaps
the product of the values at `I` and `J` at every level, whatever the three domains are. -/
theorem exp_add_of_overlap (oI : Ordered I) (oJ : Ordered J) (oK : Ordered K) (i : Inside I D)
    (j : Inside J E) (k : Inside K F) (h : Overlap K (I.add J)) (n : Nat) :
    Overlap (((exp F).map n).toFun K) ((((exp D).map n).toFun I).mul (((exp E).map n).toFun J)) :=
  (RatioInterval.exists_add_of_overlap oI oJ oK h).elim (fun _ hp => hp.elim (fun _ hq =>
    have hD := inside_trans hq.left.left i
    have hE := inside_trans hq.left.right j
    overlap_mono (exp_add hD hE (inside_trans hq.right k) n) (at_point (exp F) hq.right k n)
      (RatioInterval.mul_inside ((exp D).ordered_value hD n) ((exp E).ordered_value hE n)
        (at_point (exp D) hq.left.left i n) (at_point (exp E) hq.left.right j n))))

/-- `cos(x + y) = cos(x) cos(y) - sin(x) sin(y)` on intervals: if `K` overlaps `I + J`, the two
sides overlap at every level, whatever the three domains are. -/
theorem cos_add_of_overlap (oI : Ordered I) (oJ : Ordered J) (oK : Ordered K) (i : Inside I D)
    (j : Inside J E) (k : Inside K F) (h : Overlap K (I.add J)) (n : Nat) :
    Overlap (((cos F).map n).toFun K)
      (((((cos D).map n).toFun I).mul (((cos E).map n).toFun J)).add
        ((((sin D).map n).toFun I).mul (((sin E).map n).toFun J)).neg) :=
  (RatioInterval.exists_add_of_overlap oI oJ oK h).elim (fun _ hp => hp.elim (fun _ hq =>
    have hD := inside_trans hq.left.left i
    have hE := inside_trans hq.left.right j
    overlap_mono (cos_add hD hE (inside_trans hq.right k) n) (at_point (cos F) hq.right k n)
      (RatioInterval.inside_add
        (RatioInterval.mul_inside ((cos D).ordered_value hD n) ((cos E).ordered_value hE n)
          (at_point (cos D) hq.left.left i n) (at_point (cos E) hq.left.right j n))
        (RatioInterval.inside_neg_iff.mpr
          (RatioInterval.mul_inside ((sin D).ordered_value hD n) ((sin E).ordered_value hE n)
            (at_point (sin D) hq.left.left i n) (at_point (sin E) hq.left.right j n))))))

/-- `sin(x + y) = sin(x) cos(y) + cos(x) sin(y)` on intervals: if `K` overlaps `I + J`, the two
sides overlap at every level, whatever the three domains are. -/
theorem sin_add_of_overlap (oI : Ordered I) (oJ : Ordered J) (oK : Ordered K) (i : Inside I D)
    (j : Inside J E) (k : Inside K F) (h : Overlap K (I.add J)) (n : Nat) :
    Overlap (((sin F).map n).toFun K)
      (((((sin D).map n).toFun I).mul (((cos E).map n).toFun J)).add
        ((((cos D).map n).toFun I).mul (((sin E).map n).toFun J))) :=
  (RatioInterval.exists_add_of_overlap oI oJ oK h).elim (fun _ hp => hp.elim (fun _ hq =>
    have hD := inside_trans hq.left.left i
    have hE := inside_trans hq.left.right j
    overlap_mono (sin_add hD hE (inside_trans hq.right k) n) (at_point (sin F) hq.right k n)
      (RatioInterval.inside_add
        (RatioInterval.mul_inside ((sin D).ordered_value hD n) ((cos E).ordered_value hE n)
          (at_point (sin D) hq.left.left i n) (at_point (cos E) hq.left.right j n))
        (RatioInterval.mul_inside ((cos D).ordered_value hD n) ((sin E).ordered_value hE n)
          (at_point (cos D) hq.left.left i n) (at_point (sin E) hq.left.right j n)))))

/-- `cos(x)² + sin(x)² = 1` on intervals: for overlapping intervals `I` and `J` the sum of the
square of the cosine at `I` and the square of the sine at `J` contains one at every level. -/
theorem cos_sin_square_of_overlap (oI : Ordered I) (oJ : Ordered J) (i : Inside I D)
    (j : Inside J E) (h : Overlap I J) (n : Nat) :
    Overlap (point one)
      (((((cos D).map n).toFun I).mul (((cos D).map n).toFun I)).add
        ((((sin E).map n).toFun J).mul (((sin E).map n).toFun J))) :=
  (RatioInterval.Sequence.common_inside oI oJ h).elim (fun _ hp =>
    have hD := inside_trans hp.left i
    have hE := inside_trans hp.right j
    have c := at_point (cos D) hp.left i n
    have s := at_point (sin E) hp.right j n
    have oc := (cos D).ordered_value hD n
    have os := (sin E).ordered_value hE n
    overlap_mono (cos_mul_self_add_sin_mul_self hD hE n) (RatioInterval.inside_refl _)
      (RatioInterval.inside_add (RatioInterval.mul_inside oc oc c c)
        (RatioInterval.mul_inside os os s s)))

end Formulas

end PowerSeries

/-! ### Integrals between interval sequences -/

variable {D : RatioInterval} {x y : Nat → RatioInterval}

/-- Let the endpoints of `D` be in order and let `x` and `y` be ordered nested sequences with widths
at most `2 ^ -k`. The integral of the exponential function from `x` to `y` overlaps `exp y - exp x`,
in whichever order `x` and `y` lie, where an endpoint outside `D` is first moved to the nearest
point of `D`. For example, `D = [0, 1]`, `x = 0` and `y = 2` give `e - 1` and not `e ^ 2 - 1`. -/
theorem PowerSeries.integralBetween_exp (oD : Ordered D) (cx : IsDyadic x) (cy : IsDyadic y) :
    RatioInterval.Sequence.Overlap ((exp D).integralBetween x y)
      ((exp D).differenceBetween y x) :=
  ((exp D).integralBetween_primitive (exp D) oD (primitive_exp D D) cx cy).right

/-- Let the endpoints of `D` be in order and let `x` and `y` be ordered nested sequences with widths
at most `2 ^ -k`. The integral of the cosine from `x` to `y` overlaps `sin y - sin x`, in whichever
order `x` and `y` lie, where an endpoint outside `D` is first moved to the nearest point of `D`. For
example, `D = [0, 1]`, `x = 0` and `y = 2` give `sin 1` and not `sin 2`. -/
theorem PowerSeries.integralBetween_cos (oD : Ordered D) (cx : IsDyadic x) (cy : IsDyadic y) :
    RatioInterval.Sequence.Overlap ((cos D).integralBetween x y)
      ((sin D).differenceBetween y x) :=
  ((cos D).integralBetween_primitive (sin D) oD (primitive_sin D D) cx cy).right

/-- Let the endpoints of `D` be in order and let `x` and `y` be ordered nested sequences with widths
at most `2 ^ -k`. The integral of the sine from `x` to `y` overlaps `cos x - cos y`, in whichever
order `x` and `y` lie, where an endpoint outside `D` is first moved to the nearest point of `D`. For
example, `D = [0, 1]`, `x = 0` and `y = 2` give `1 - cos 1` and not `1 - cos 2`. -/
theorem PowerSeries.integralBetween_sin (oD : Ordered D) (cx : IsDyadic x) (cy : IsDyadic y) :
    RatioInterval.Sequence.Overlap ((sin D).integralBetween x y)
      ((cos D).differenceBetween x y) :=
  fun k => RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.same_trans (RatioInterval.add_comm _ _)
      (RatioInterval.add_congr (RatioInterval.neg_neg _) (RatioInterval.same_refl _)))
    (((sin D).integralBetween_primitive (cos D).neg oD (primitive_neg_cos D D) cx cy).right k)

/-- Let `D` be an interval of nonnegative numbers with its endpoints in order, and let `x` and `y`
be ordered nested sequences with widths at most `2 ^ -k`. The integral of the square root from `x`
to `y` overlaps `(2 / 3) (y √y - x √x)`, in whichever order `x` and `y` lie, where an endpoint
outside `D` is first moved to the nearest point of `D`. For example, `D = [0, 1]`, `x = 0` and
`y = 2` give `2 / 3` and not `(2 / 3) 2 √2`. -/
theorem SquareRoot.integralBetween_sqrt (h : Le zero D.lower) (oD : Ordered D) (cx : IsDyadic x)
    (cy : IsDyadic y) :
    RatioInterval.Sequence.Overlap ((sqrt D h).integralBetween x y)
      ((sqrtPrimitive D h).differenceBetween y x) :=
  ((sqrt D h).integralBetween_primitive (sqrtPrimitive D h) oD (primitive_sqrt D h) cx cy).right

end Omega
