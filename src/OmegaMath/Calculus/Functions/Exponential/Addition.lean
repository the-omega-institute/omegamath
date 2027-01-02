/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Exponential.Basic

/-!
Omega original.

Values at zero and the addition formula of the exponential function, at all rational arguments. Two
values are compared by the overlap of their intervals at every level.

With `c = x + y` the function `t ↦ exp(t) exp(c - t)` is a primitive of
`exp(t) exp(c - t) - exp(t) exp(c - t)`, which is zero at every rational point. It is therefore
constant, and its values at `t = 0` and `t = x` give the formula.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Variables prove e0 e1)
open FiniteRatio (Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_trans)
open RatioInterval (Inside Overlap Mem point inside_refl)
open RatioInterval.Sequence (Nested Convergent)
open RatioPolynomial (ratiosLaws)
open Integral (StreamExtension)

/-! ### Values at zero -/

private theorem first_coefficient {s : Nat → FiniteRatio} (c : FiniteRatio)
    (h : Equivalent (s Nat.zero) c) : Equivalent (divided s Nat.zero) c :=
  equivalent_trans (FiniteRatio.mul_congr h (equivalent_refl one)) (ratiosLaws.mul_one c)

private theorem mem_at_zero {s : Nat → FiniteRatio} (h : Bounded s) {c : FiniteRatio}
    (e : Equivalent (s Nat.zero) c) {D : RatioInterval} (h0 : Inside (point zero) D) (n : Nat) :
    Mem c ((dividedExtension h D).value zero n) :=
  RatioInterval.mem_congr (equivalent_trans (partialSum_zero (divided s) n) (first_coefficient c e))
    (partialSum_mem_dividedExtension h (RatioInterval.ordered_point zero) h0
      (RatioInterval.mem_point zero) (Nat.le_refl n))

/-- `exp 0 = 1`: every level of the value at zero contains one. -/
theorem one_mem_exp_zero {D : RatioInterval} (h : Inside (point zero) D) (n : Nat) :
    Mem one ((exp D).value zero n) := mem_at_zero bounded_ones (equivalent_refl one) h n

/-- `cos 0 = 1`: every level of the value at zero contains one. -/
theorem one_mem_cos_zero {D : RatioInterval} (h : Inside (point zero) D) (n : Nat) :
    Mem one ((cos D).value zero n) := mem_at_zero bounded_cosSigns (equivalent_refl one) h n

/-- `sin 0 = 0`: every level of the value at zero contains zero. -/
theorem zero_mem_sin_zero {D : RatioInterval} (h : Inside (point zero) D) (n : Nat) :
    Mem zero ((sin D).value zero n) := mem_at_zero bounded_sinSigns (equivalent_refl zero) h n

/-! ### Functions with derivative zero -/

/-- Let the stream extension `W` be a primitive of a function that is zero at every rational point.
A sequence that overlaps `W` at one point overlaps every sequence that overlaps `W` at another
point. -/
theorem overlap_of_constant {E : RatioInterval} {F W : StreamExtension E}
    (h : F.Primitive W.value E) (z : ∀ t, Inside (point t) E → ∀ n, Mem zero (F.value t n))
    {s t : FiniteRatio} (hs : Inside (point s) E) (ht : Inside (point t) E)
    {A B : Nat → RatioInterval} (nA : Nested A) (nB : Nested B)
    (a : RatioInterval.Sequence.Overlap A (W.value s))
    (b : RatioInterval.Sequence.Overlap (W.value t) B) : RatioInterval.Sequence.Overlap A B :=
  have conv : ∀ u, Inside (point u) E → Convergent (W.value u) := fun _ hu =>
    W.convergent_value hu
  RatioInterval.Sequence.overlap_trans_of_convergent nA (conv t ht) nB
    (RatioInterval.Sequence.overlap_trans_of_convergent nA (conv s hs) (conv t ht).nested a
      (h.constant (inside_refl E) conv z hs ht)) b

/-- The interval `[-|x|, |x|]`. -/
def around (x : FiniteRatio) : RatioInterval := RatioInterval.ball x.abs

/-- The interval `[-|x|, |x|]` contains zero. -/
theorem zero_inside_around (x : FiniteRatio) : Inside (point zero) (around x) :=
  And.intro (FiniteRatio.neg_nonpos (FiniteRatio.abs_nonneg x)) (FiniteRatio.abs_nonneg x)

/-- The interval `[-|x|, |x|]` contains `x`. -/
theorem self_inside_around (x : FiniteRatio) : Inside (point x) (around x) :=
  FiniteRatio.abs_le_iff.mp (FiniteRatio.le_refl x.abs)

/-- The intervals for `x + y` and `(x + y) - 0` overlap. -/
theorem reflected_zero (x y : FiniteRatio) :
    Overlap (point (x.add y)) ((point (x.add y)).add (point zero).neg) :=
  have e : Equivalent ((x.add y).add zero.neg) (x.add y) :=
    equivalent_trans (FiniteRatio.add_congr (equivalent_refl _) FiniteRatio.neg_zero)
      (ratiosLaws.add_zero _)
  And.intro (FiniteRatio.ge_of_equivalent e) (FiniteRatio.le_of_equivalent e)

/-- The intervals for `(x + y) - x` and `y` overlap. -/
theorem reflected_self (x y : FiniteRatio) :
    Overlap ((point (x.add y)).add (point x).neg) (point y) :=
  have e : Equivalent ((x.add y).add x.neg) y := FiniteRatio.add_sub_cancel_left x y
  And.intro (FiniteRatio.le_of_equivalent e) (FiniteRatio.ge_of_equivalent e)

/-! ### The exponential function -/

/-- The product `exp(x) exp(y)` of the values at two rational points is a convergent sequence. -/
theorem convergent_exp_mul {D E : RatioInterval} {x y : FiniteRatio} (hx : Inside (point x) D)
    (hy : Inside (point y) E) :
    Convergent (RatioInterval.Sequence.mul ((exp D).value x) ((exp E).value y)) :=
  ((exp D).convergent_value hx).mul ((exp E).convergent_value hy)

/-- `exp(x + y) = exp(x) exp(y)`: the value at `x + y` overlaps the product of the values at `x` and
`y` at every level, for all rational `x` and `y` and whatever the three domains are. -/
theorem exp_add {D E F : RatioInterval} {x y : FiniteRatio} (hx : Inside (point x) D)
    (hy : Inside (point y) E) (h : Inside (point (x.add y)) F) :
    RatioInterval.Sequence.Overlap ((exp F).value (x.add y))
      (RatioInterval.Sequence.mul ((exp D).value x) ((exp E).value y)) :=
  let c := x.add y
  let A := around x
  let B := (point c).add A.neg
  let U := exp A
  let V := (exp B).reflect c (E := A) (inside_refl B)
  have hV : V.neg.Primitive V.value A := (primitive_exp B B).reflect c (inside_refl B)
  have derivative : ((U.mul V).add (U.mul V.neg)).Primitive (U.mul V).value A :=
    (primitive_exp A A).mul (inside_refl A) hV
  have vanish : ∀ t, Inside (point t) A → ∀ n,
      Mem zero (((U.mul V).add (U.mul V.neg)).value t n) := fun t _ n =>
    let p := (U.value t n).lower
    let q := (V.value t n).lower
    have hp : Mem p (U.value t n) := RatioInterval.mem_lower _
    have hq : Mem q (V.value t n) := RatioInterval.mem_lower _
    RatioInterval.mem_congr
      (prove rationalRing rationalRingLaws (.cons p (.cons q (Variables.nil rationalRing)))
        (.add (.mul e0 e1) (.mul e0 (.neg e1))) .zero rfl)
      (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_mul _ _)
        (RatioInterval.ordered_mul _ _) (RatioInterval.mem_mul hp hq)
        (RatioInterval.mem_mul hp (RatioInterval.mem_neg_iff.mpr hq)))
  have h0 := zero_inside_around x
  have hc : Inside (point c) F := h
  overlap_of_constant derivative vanish h0 (self_inside_around x) ((exp F).nested_value hc)
    (convergent_exp_mul hx hy).nested
    (fun n =>
      (RatioInterval.common_point (overlap_exp F B (reflected_zero x y) n)).elim (fun p hp =>
        RatioInterval.overlap_of_mem ((exp F).ordered_value hc n) (RatioInterval.ordered_mul _ _)
          hp.left (RatioInterval.mem_congr (FiniteRatio.one_mul p)
            (RatioInterval.mem_mul (one_mem_exp_zero h0 n) hp.right))))
    (fun n => RatioInterval.overlap_mul
      (overlap_exp A D ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x)) n)
      (overlap_exp B E (reflected_self x y) n))

/-- `exp(x) exp(-x) = 1`: the product of the values at `x` and `-x` contains one at every level. -/
theorem exp_mul_exp_neg {D E : RatioInterval} {x : FiniteRatio} (hx : Inside (point x) D)
    (hy : Inside (point x.neg) E) :
    RatioInterval.Sequence.Overlap (RatioInterval.Sequence.const one)
      (RatioInterval.Sequence.mul ((exp D).value x) ((exp E).value x.neg)) :=
  let s := x.add x.neg
  have e : Equivalent s zero := FiniteRatio.sub_self x
  have hs : Inside (point s) (point s) := inside_refl _
  have at_zero : RatioInterval.Sequence.Overlap (RatioInterval.Sequence.const one)
      ((exp (point s)).value s) := fun n =>
    (RatioInterval.overlap_symm (RatioInterval.overlap_of_mem ((exp (point s)).ordered_value hs n)
      (RatioInterval.ordered_point one)
      (RatioInterval.mem_congr (equivalent_trans (RatioPolynomial.value_congr _ e)
          (equivalent_trans (partialSum_zero (divided ones) n)
            (first_coefficient one (equivalent_refl one))))
        (partialSum_mem_dividedExtension bounded_ones (RatioInterval.ordered_point s) hs
          (RatioInterval.mem_point s) (Nat.le_refl n)))
      (RatioInterval.mem_point one)))
  RatioInterval.Sequence.overlap_trans_of_convergent
    (RatioInterval.Sequence.convergent_const one).nested ((exp (point s)).convergent_value hs)
    (convergent_exp_mul hx hy).nested at_zero (exp_add hx hy hs)

end Omega.PowerSeries
