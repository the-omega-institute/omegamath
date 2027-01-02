/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Domain
public import OmegaMath.Calculus.Integral.Stream.Between

/-!
Omega original.

Integrals of derivatives of expressions. If an expression passes its check on `D`, the integral of
the value of its symbolic derivative is the difference of its values at the two endpoints, for
rational endpoints and for endpoints given by interval sequences. On an interval of positive length
every other derivative of its value agrees with the value of the symbolic derivative.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary.Library

open FiniteRatio (Le Lt)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (IsDyadic)
open Integral (StreamExtension)

variable {L : Library} {k k' : Nat} {D D' K : RatioInterval}

/-- The derivative is unique: on an interval `K` of positive length inside `D` a stream extension is
a derivative of the value of an expression exactly when it agrees there with the value of the
symbolic derivative. -/
theorem primitive_value_iff (o : Ordered D) {e : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) (G : StreamExtension D') (hK : Inside K D)
    (hK' : Inside K D') (positive : Lt K.lower K.upper) :
    Iff (G.Primitive (L.value k D e).value K) ((L.value k D (L.derivative e)).Agree G K) :=
  StreamExtension.primitive_iff_agree ((primitive_derivative o e h).restrict hK) hK hK'
    (fun _ hx => (L.value k D e).convergent_value (inside_trans hx hK)) positive

/-- For rational `a ≤ b` in `D` the integral of the value of the derivative expression from `a` to
`b` is the value at `b` minus the value at `a`. -/
theorem integral_derivative (o : Ordered D) {e : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) {a b : FiniteRatio} (hab : Le a b) (i : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((L.value k D (L.derivative e)).integral a b)
      ((L.value k D e).difference b a) :=
  (primitive_derivative o e h).overlap_integral hab i

/-- Let `x` and `y` be ordered nested sequences with widths at most `2 ^ -n`, in any order. The
integral of the value of the derivative expression from `x` to `y` is the difference of the values
at `y` and `x`, where an endpoint outside `D` is first moved to the nearest point of `D`. The
difference is an ordered nested sequence with widths at most `2 ^ -n`. -/
theorem integralBetween_derivative (o : Ordered D) {e : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) {x y : Nat → RatioInterval} (cx : IsDyadic x)
    (cy : IsDyadic y) :
    And (IsDyadic ((L.value k D e).differenceBetween y x))
      (RatioInterval.Sequence.Overlap ((L.value k D (L.derivative e)).integralBetween x y)
        ((L.value k D e).differenceBetween y x)) :=
  (L.value k D (L.derivative e)).integralBetween_primitive (L.value k D e) o
    (primitive_derivative o e h) cx cy

/-- Two expressions with derivatives of equal values on `D` differ by a constant: the differences of
their values between two rational points `x ≤ y` of `D` overlap at every level. -/
theorem difference_of_agree (o : Ordered D) {e f : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) (g : Eq (L.check k' D f) Bool.true)
    (a : (L.value k D (L.derivative e)).Agree (L.value k' D (L.derivative f)) D)
    {x y : FiniteRatio} (l : Le x y) (i : Inside ⟨x, y⟩ D) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add ((L.value k D e).value y)
        (RatioInterval.Sequence.neg ((L.value k D e).value x)))
      (RatioInterval.Sequence.add ((L.value k' D f).value y)
        (RatioInterval.Sequence.neg ((L.value k' D f).value x))) :=
  StreamExtension.Primitive.unique (inside_refl D)
    (fun _ hx => (L.value k D e).convergent_value hx)
    (fun _ hx => (L.value k' D f).convergent_value hx) (primitive_derivative o e h)
    ((primitive_derivative o f g).of_agree (inside_refl D) (inside_refl D)
      (fun _ hx => (L.value k' D f).convergent_value hx) a.symm) l i

end Omega.Elementary.Library
