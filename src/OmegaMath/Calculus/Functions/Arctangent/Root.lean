/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Order
public import OmegaMath.Calculus.Functions.Elementary.RootDerivative

/-!
Omega original.

The functions `√(1 + x²)` and `1 / √(1 + x²)` on an interval `D`, with their derivatives
`x / √(1 + x²)` and `-x / ((1 + x²) √(1 + x²))`. If the derivative of a function `A` is
`x / (1 + x²) A`, the quotient `A / √(1 + x²)` is constant.
-/

noncomputable section

@[expose] public section

namespace Omega.Arctangent

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const convergent_const overlap_trans_of_convergent)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity)

variable {D : RatioInterval}

/-- The function `√(1 + x²)` on `D`. -/
def root (D : RatioInterval) : StreamExtension D :=
  (denominator D).sqrtOf (denominatorRange D) (ordered_denominatorRange D)
    (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one)

/-- An interval of positive numbers that contains the values of `√(1 + x²)` on `D`. -/
def rootRange (D : RatioInterval) : RatioInterval := SquareRoot.rootRange (denominatorRange D)

/-- The range of `√(1 + x²)` contains positive numbers only. -/
theorem avoidsZero_rootRange (D : RatioInterval) : AvoidsZero (rootRange D) :=
  SquareRoot.avoidsZero_of_pos (SquareRoot.ordered_rootRange (denominatorRange D))
    (SquareRoot.rootRange_pos (D := denominatorRange D) FiniteRatio.zero_lt_one)

/-- The function `1 / √(1 + x²)` on `D`. -/
def inverseRoot (D : RatioInterval) : StreamExtension D :=
  (root D).reciprocalOf (rootRange D) (SquareRoot.ordered_rootRange (denominatorRange D))
    (avoidsZero_rootRange D)

/-- The values of `√(1 + x²)` lie in its range. -/
theorem staysIn_rootRange (D : RatioInterval) : (root D).StaysIn D (rootRange D) :=
  StreamExtension.staysIn_sqrtOf (denominator D) (ordered_denominatorRange D)
    FiniteRatio.zero_lt_one (inside_refl D)

/-! ### Relations between the values -/

/-- The square of `√(1 + x²)` is `1 + x²`. -/
theorem root_mul_self {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul ((root D).value x) ((root D).value x))
      (RatioInterval.Sequence.add (const one) (RatioInterval.Sequence.mul (const x) (const x))) :=
  StreamExtension.sqrtOf_mul_self (denominator D) (ordered_denominatorRange D)
    (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one) (inside_refl D) (staysIn_denominatorRange D) x hx

/-- No value of `√(1 + x²)` lies below zero. -/
theorem root_nonneg {x : FiniteRatio} (hx : Inside (point x) D) (n : Nat) :
    Le zero ((root D).value x n).lower :=
  StreamExtension.sqrtOf_nonneg (denominator D) (ordered_denominatorRange D)
    (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one) (inside_refl D) hx n

/-- The product of `√(1 + x²)` and `1 / √(1 + x²)` is one. -/
theorem root_mul_inverseRoot {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul ((root D).value x) ((inverseRoot D).value x)) (const one) :=
  fun n => (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul _ _)).mp
    (StreamExtension.mul_reciprocalOf (root D)
      (SquareRoot.ordered_rootRange (denominatorRange D)) (avoidsZero_rootRange D) (inside_refl D)
      (staysIn_rootRange D) hx n)

/-- The product of `1 / (1 + x²)` and `1 + x²` is one. -/
theorem slope_mul_denominator {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul ((slope D).value x)
        (RatioInterval.Sequence.add (const one) (RatioInterval.Sequence.mul (const x) (const x))))
      (const one) :=
  ((hasValue_slope hx).mul (hasValue_denominator x)).congr
    (equivalent_trans (rationalRingLaws.mul_comm _ _) (onePlus_mul_inv x))

/-- The square of `1 / √(1 + x²)` is `1 / (1 + x²)`. -/
theorem inverseRoot_mul_self {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul ((inverseRoot D).value x) ((inverseRoot D).value x))
      ((slope D).value x) :=
  let r : ConvergentSequence := (root D).element hx
  let p : ConvergentSequence := (inverseRoot D).element hx
  let w : ConvergentSequence := (slope D).element hx
  let X : ConvergentSequence := constantSequence x
  let vars := Variables.cons r (.cons p (.cons w (.cons X (.nil convergentRing))))
  have square : convergentRing.eqv (convergentRing.mul (convergentRing.mul p p)
      (convergentRing.add convergentRing.one (convergentRing.mul X X))) convergentRing.one :=
    proveOf₂ convergentRingLaws vars ((e1.mul e1).mul (.add .one (e3.mul e3))) .one
      (e1.mul e1).neg (e0.mul e0) (.add .one (e3.mul e3))
      ((e0.mul e1).add .one) (e0.mul e1) .one (root_mul_self hx) (root_mul_inverseRoot hx) rfl
  proveOf₂ convergentRingLaws vars (e1.mul e1) e2
    (e1.mul e1).neg (e2.mul (.add .one (e3.mul e3))) .one
    e2 ((e1.mul e1).mul (.add .one (e3.mul e3))) .one (slope_mul_denominator hx) square rfl

/-! ### Derivatives -/

/-- The derivative of `1 + x²` is `x + x`. -/
theorem primitive_denominator (D : RatioInterval) :
    ((identity D).add (identity D)).Primitive (denominator D).value D :=
  have i := inside_refl D
  have inner : (((constant D one).mul (identity D)).add
      ((identity D).mul (constant D one))).Primitive ((identity D).mul (identity D)).value D :=
    StreamExtension.Primitive.mul i (StreamExtension.primitive_identity D)
      (StreamExtension.primitive_identity D)
  have outer : ((constant D zero).add (((constant D one).mul (identity D)).add
      ((identity D).mul (constant D one)))).Primitive (denominator D).value D :=
    StreamExtension.Primitive.add i (StreamExtension.primitive_constant D one) inner
  have X (x : FiniteRatio) : (identity D).HasValue x x := StreamExtension.hasValue_identity x
  have c (a x : FiniteRatio) : (constant D a).HasValue x a := StreamExtension.hasValue_constant a x
  outer.of_hasValue i i (fun _ hx => (denominator D).convergent_value hx)
    (fun x _ => (c zero x).add (((c one x).mul (X x)).add ((X x).mul (c one x))))
    (fun x _ => (X x).add (X x))
    (fun x _ => prove rationalRing rationalRingLaws (.cons x (.nil rationalRing))
      (Expr.zero.add ((Expr.one.mul e0).add (e0.mul .one))) (e0.add e0) rfl)

/-- The derivative of `√(1 + x²)` is `x / √(1 + x²)`. -/
theorem primitive_root (D : RatioInterval) :
    ((identity D).mul (inverseRoot D)).Primitive (root D).value D :=
  have i := inside_refl D
  have raw : (((inverseRoot D).smul one.half).mul ((identity D).add (identity D))).Primitive
      (root D).value D :=
    (primitive_denominator D).sqrtOf i (ordered_denominatorRange D) FiniteRatio.zero_lt_one
      (staysIn_denominatorRange D)
  have same : (((inverseRoot D).smul one.half).mul ((identity D).add (identity D))).Agree
      ((identity D).mul (inverseRoot D)) D := fun x hx =>
    let p : ConvergentSequence := (inverseRoot D).element hx
    let X : ConvergentSequence := constantSequence x
    let H : ConvergentSequence := constantSequence one.half
    have halves : convergentRing.eqv (convergentRing.add H H) convergentRing.one :=
      RatioInterval.Sequence.overlap_const (FiniteRatio.half_add_half one)
    proveOf convergentRingLaws (.cons p (.cons X (.cons H (.nil convergentRing))))
      ((e2.mul e0).mul (e1.add e1)) (e1.mul e0) (e0.mul e1) (e2.add e2) .one halves rfl
  raw.of_agree i i (fun _ hx => (root D).convergent_value hx) same

/-- The derivative of `1 / √(1 + x²)` is `-x / (1 + x²) · 1 / √(1 + x²)`. -/
theorem primitive_inverseRoot (D : RatioInterval) :
    (((identity D).mul (slope D)).mul (inverseRoot D)).neg.Primitive (inverseRoot D).value D :=
  have i := inside_refl D
  have raw : (((inverseRoot D).mul (inverseRoot D)).neg.mul
      ((identity D).mul (inverseRoot D))).Primitive (inverseRoot D).value D :=
    (primitive_root D).reciprocalOf i (SquareRoot.ordered_rootRange (denominatorRange D))
      (avoidsZero_rootRange D) (staysIn_rootRange D)
  have same : (((inverseRoot D).mul (inverseRoot D)).neg.mul
      ((identity D).mul (inverseRoot D))).Agree
      (((identity D).mul (slope D)).mul (inverseRoot D)).neg D := fun x hx =>
    let p : ConvergentSequence := (inverseRoot D).element hx
    let X : ConvergentSequence := constantSequence x
    let w : ConvergentSequence := (slope D).element hx
    proveOf convergentRingLaws (.cons p (.cons X (.cons w (.nil convergentRing))))
      ((e0.mul e0).neg.mul (e1.mul e0)) ((e1.mul e2).mul e0).neg (e1.mul e0).neg (e0.mul e0) e2
      (inverseRoot_mul_self hx) rfl
  raw.of_agree i i (fun _ hx => (inverseRoot D).convergent_value hx) same

/-- If the derivative of `A` is `x / (1 + x²) A`, the product `A · 1 / √(1 + x²)` has the same value
at any two rational points of `D`. -/
theorem constant_quotient {a A : StreamExtension D} (h : a.Primitive A.value D)
    (e : a.Agree (((identity D).mul (slope D)).mul A) D) {x y : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point y) D) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul (A.value x) ((inverseRoot D).value x))
      (RatioInterval.Sequence.mul (A.value y) ((inverseRoot D).value y)) :=
  have i := inside_refl D
  let W : StreamExtension D := A.mul (inverseRoot D)
  let d : StreamExtension D := (a.mul (inverseRoot D)).add
    (A.mul (((identity D).mul (slope D)).mul (inverseRoot D)).neg)
  have raw : d.Primitive W.value D :=
    StreamExtension.Primitive.mul i h (primitive_inverseRoot D)
  have vanish : d.Agree (constant D zero) D := fun x hx =>
    let p : ConvergentSequence := (inverseRoot D).element hx
    let X : ConvergentSequence := constantSequence x
    let w : ConvergentSequence := (slope D).element hx
    let u : ConvergentSequence := a.element hx
    let v : ConvergentSequence := A.element hx
    proveOf convergentRingLaws
      (.cons p (.cons X (.cons w (.cons u (.cons v (.nil convergentRing))))))
      ((e3.mul e0).add (e4.mul ((e1.mul e2).mul e0).neg)) .zero e0 e3 ((e1.mul e2).mul e4)
      (e x hx) rfl
  StreamExtension.Primitive.constant i (fun _ ht => W.convergent_value ht) raw
    (fun _ ht n => (RatioInterval.mem_iff_of_ordered (d.ordered_value ht n)).mpr
      (vanish _ ht n)) hx hy

end Omega.Arctangent
