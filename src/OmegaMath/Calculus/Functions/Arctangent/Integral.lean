/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Root
public import OmegaMath.Calculus.Functions.Logarithm.Laws

/-!
Omega original.

Closed integrals of the logarithm and of the arctangent. The function `x log x - x` is a primitive
of `log x` on every interval of positive numbers, and `x arctan x - log(1 + x²) / 2` is a primitive
of `arctan x` on every interval. The integrals are given between rational bounds and between bounds
that are interval sequences.
-/

noncomputable section

@[expose] public section

namespace Omega.Arctangent

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Ordered AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (IsDyadic)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity reciprocal)
open Logarithm (log primitive_log)

variable {D : RatioInterval}

/-! ### The logarithm -/

/-- The function `x log x - x` on an interval of positive numbers. -/
def logPrimitive (D : RatioInterval) (h : Lt zero D.lower) : StreamExtension D :=
  ((identity D).mul (log D h)).add (identity D).neg

/-- The derivative of `x log x - x` is `log x`. -/
theorem primitive_logPrimitive (h : Lt zero D.lower) (o : Ordered D) :
    (log D h).Primitive (logPrimitive D h).value D :=
  have i := inside_refl D
  have a : AvoidsZero D := Logarithm.avoidsZero_of_pos h o
  have raw : ((((constant D one).mul (log D h)).add ((identity D).mul (reciprocal D a))).add
      (constant D one).neg).Primitive (logPrimitive D h).value D :=
    StreamExtension.Primitive.add i
      (StreamExtension.Primitive.mul i (StreamExtension.primitive_identity D) (primitive_log h a))
      (StreamExtension.primitive_identity D).neg
  raw.of_agree i i (fun _ hx => (logPrimitive D h).convergent_value hx) fun x hx =>
    let L : ConvergentSequence := (log D h).element hx
    let Q : ConvergentSequence := (reciprocal D a).element hx
    let X : ConvergentSequence := constantSequence x
    have unit : convergentRing.eqv (convergentRing.mul X Q) convergentRing.one :=
      ((StreamExtension.hasValue_identity x).mul
        (StreamExtension.hasValue_reciprocal a x)).congr
        (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
          (FiniteRatio.lt_of_lt_of_le h hx.left)))
    proveOf convergentRingLaws (.cons L (.cons Q (.cons X (.nil convergentRing))))
      (((Expr.one.mul e0).add (e2.mul e1)).add Expr.one.neg) e0 .one (e2.mul e1) .one unit rfl

/-- The integral of `log x` from `a` to `b` is the difference of the values of `x log x - x`, for
rational `a ≤ b` in an interval of positive numbers. -/
theorem integral_log (h : Lt zero D.lower) {a b : FiniteRatio} (l : Le a b)
    (g : Inside ⟨a, b⟩ D) : RatioInterval.Sequence.Overlap ((log D h).integral a b)
      ((logPrimitive D h).difference b a) :=
  (primitive_logPrimitive h (FiniteRatio.le_trans g.left (FiniteRatio.le_trans l g.right))
    ).overlap_integral l g

/-- Let `D` be an interval of positive numbers with its endpoints in order, and let `x` and `y` be
ordered nested sequences with widths at most `2 ^ -k`. The integral of `log t` from `x` to `y` is
the difference of the values of `t log t - t` at `y` and at `x`, in whichever order `x` and `y` lie,
where an endpoint outside `D` is first moved to the nearest point of `D`. For example, `D = [1, 2]`,
`x = 1` and `y = 3` give the integral from `1` to `2`. -/
theorem integralBetween_log (h : Lt zero D.lower) (o : Ordered D) {x y : Nat → RatioInterval}
    (cx : IsDyadic x) (cy : IsDyadic y) :
    RatioInterval.Sequence.Overlap ((log D h).integralBetween x y)
      ((logPrimitive D h).differenceBetween y x) :=
  (StreamExtension.integralBetween_primitive (log D h) (logPrimitive D h) o
    (primitive_logPrimitive h o) cx cy).right

/-! ### The arctangent -/

/-- The function `log(1 + x²)`. -/
def logDenominator (D : RatioInterval) : StreamExtension D :=
  (log (denominatorRange D) FiniteRatio.zero_lt_one).compose (denominator D)
    (fun _ => ordered_denominatorRange D)

/-- The function `x arctan x - log(1 + x²) / 2`. -/
def arctanPrimitive (D : RatioInterval) : StreamExtension D :=
  ((identity D).mul (arctan D)).add ((logDenominator D).smul one.half).neg

/-- The value of `log(1 + x²)` at a rational number `x` is the logarithm of `1 + x²`, computed on
any interval of positive numbers that contains `1 + x²`. -/
theorem overlap_logDenominator {E : RatioInterval} (h : Lt zero E.lower) {x : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point (onePlus x)) E) :
    RatioInterval.Sequence.Overlap ((logDenominator D).value x) ((log E h).value (onePlus x)) :=
  have i := inside_denominatorRange hx
  RatioInterval.Sequence.overlap_trans_of_convergent ((logDenominator D).nested_value hx)
    ((log (denominatorRange D) FiniteRatio.zero_lt_one).convergent_value i)
    ((log E h).nested_value hy)
    ((hasValue_denominator x).overlap_compose (inside_refl D) (staysIn_denominatorRange D) hx i)
    (fun n => Logarithm.overlap_log FiniteRatio.zero_lt_one h (RatioInterval.ordered_point _)
      (RatioInterval.ordered_point _) i hy ((RatioInterval.overlap_self_iff _).mpr
        (RatioInterval.ordered_point _)) n n)

/-- The derivative of `log(1 + x²)` is `(x + x) / (1 + x²)`. -/
theorem primitive_logDenominator (D : RatioInterval) :
    ((slope D).mul ((identity D).add (identity D))).Primitive (logDenominator D).value D :=
  (primitive_log FiniteRatio.zero_lt_one (avoidsZero_denominatorRange D)).compose
    (primitive_denominator D) (inside_refl D) (staysIn_denominatorRange D)
    (fun _ => ordered_denominatorRange D)

/-- The derivative of `x arctan x - log(1 + x²) / 2` is `arctan x`. -/
theorem primitive_arctanPrimitive (D : RatioInterval) :
    (arctan D).Primitive (arctanPrimitive D).value D :=
  have i := inside_refl D
  have half : ((((slope D).mul ((identity D).add (identity D))).smul one.half).neg).Primitive
      ((logDenominator D).smul one.half).neg.value D :=
    ((primitive_logDenominator D).smul one.half
      (fun _ hx => (logDenominator D).ordered_value hx)).neg
  have raw : ((((constant D one).mul (arctan D)).add ((identity D).mul (slope D))).add
      (((slope D).mul ((identity D).add (identity D))).smul one.half).neg).Primitive
      (arctanPrimitive D).value D :=
    StreamExtension.Primitive.add i (StreamExtension.Primitive.mul i
      (StreamExtension.primitive_identity D) (primitive_arctan D)) half
  raw.of_agree i i (fun _ hx => (arctanPrimitive D).convergent_value hx) fun x hx =>
    let A : ConvergentSequence := (arctan D).element hx
    let Q : ConvergentSequence := (slope D).element hx
    let X : ConvergentSequence := constantSequence x
    let H : ConvergentSequence := constantSequence one.half
    have halves : convergentRing.eqv (convergentRing.add H H) convergentRing.one :=
      RatioInterval.Sequence.overlap_const (FiniteRatio.half_add_half one)
    proveOf convergentRingLaws (.cons A (.cons Q (.cons X (.cons H (.nil convergentRing)))))
      (((Expr.one.mul e0).add (e2.mul e1)).add (e3.mul (e1.mul (e2.add e2))).neg) e0
      (e1.mul e2).neg (e3.add e3) .one halves rfl

/-- The integral of `arctan x` from `a` to `b` is the difference of the values of
`x arctan x - log(1 + x²) / 2`, for rational `a ≤ b`. -/
theorem integral_arctan {a b : FiniteRatio} (l : Le a b) (g : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((arctan D).integral a b)
      ((arctanPrimitive D).difference b a) :=
  (primitive_arctanPrimitive D).overlap_integral l g

/-- Let the endpoints of `D` be in order and let `x` and `y` be ordered nested sequences with widths
at most `2 ^ -k`. The integral of `arctan t` from `x` to `y` is the difference of the values of
`t arctan t - log(1 + t²) / 2` at `y` and at `x`, in whichever order `x` and `y` lie, where an
endpoint outside `D` is first moved to the nearest point of `D`. For example, `D = [0, 1]`, `x = 0`
and `y = 2` give the integral from `0` to `1`. -/
theorem integralBetween_arctan (o : Ordered D) {x y : Nat → RatioInterval} (cx : IsDyadic x)
    (cy : IsDyadic y) : RatioInterval.Sequence.Overlap ((arctan D).integralBetween x y)
      ((arctanPrimitive D).differenceBetween y x) :=
  (StreamExtension.integralBetween_primitive (arctan D) (arctanPrimitive D) o
    (primitive_arctanPrimitive D) cx cy).right

/-- The integral of `1 / (1 + x²)` from `a` to `b` is `arctan b - arctan a`, for rational
`a ≤ b`. -/
theorem integral_slope {a b : FiniteRatio} (l : Le a b) (g : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((slope D).integral a b) ((arctan D).difference b a) :=
  (primitive_arctan D).overlap_integral l g

end Omega.Arctangent
