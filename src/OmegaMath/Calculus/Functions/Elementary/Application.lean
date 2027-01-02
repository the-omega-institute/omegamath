/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Domain

/-!
Omega original.

The value of an expression `s(q)` is the function `s` at the value of `q`. The interval on which
the library evaluates the function `s` is computed and may be large; its choice has no influence on
the result: every interval that passes the test and contains the value of `q` gives the same value.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary.Library

open RatioInterval (Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent)
open Integral (StreamExtension)

variable {L : Library} {k : Nat} {D E E' : RatioInterval}

/-- A function of a library has the same value at two sequences of intervals that overlap at every
level, also if the sequences lie in different intervals. -/
theorem overlap_along (s : L.Symbol) (h : Eq (L.test s E) Bool.true)
    (h' : Eq (L.test s E') Bool.true) {y y' : Nat → RatioInterval}
    (o : RatioInterval.Sequence.Ordered y) (o' : RatioInterval.Sequence.Ordered y')
    (i : ∀ n, Inside (y n) E) (i' : ∀ n, Inside (y' n) E')
    (e : RatioInterval.Sequence.Overlap y y') :
    RatioInterval.Sequence.Overlap ((L.extension s E h).along y) ((L.extension s E' h').along y') :=
  fun n => (RatioInterval.Sequence.common_inside (o n) (o' n) (e n)).elim fun p hp =>
    RatioInterval.Sequence.overlap_mono
      (L.overlap s h h' p (inside_trans hp.left (i n)) (inside_trans hp.right (i' n)) n)
      (((L.extension s E h).map n).inside _ _ (RatioInterval.ordered_point p) hp.left (i n))
      (((L.extension s E' h').map n).inside _ _ (RatioInterval.ordered_point p) hp.right (i' n))

/-- The value of the expression `s(q)` at `x` is the value of the function `s` at the value of `q`
at `x`, computed on any interval `E` that passes the test of `s` and contains a sequence `y` that
overlaps the value of `q`. -/
theorem overlap_value_apply (oD : Ordered D) {s : L.Symbol} {q : Expression L.Symbol}
    (check : Eq (L.check k D (.apply s q)) Bool.true) (h : Eq (L.test s E) Bool.true)
    {x : FiniteRatio} (hx : Inside (point x) D) {y : Nat → RatioInterval} (cy : Convergent y)
    (i : ∀ n, Inside (y n) E) (e : RatioInterval.Sequence.Overlap ((L.value k D q).value x) y) :
    RatioInterval.Sequence.Overlap ((L.value k D (.apply s q)).value x)
      ((L.extension s E h).along y) :=
  let Q := L.value k D q
  have p := (Bool.and_parts check).right
  have oR := Q.ordered_range k oD
  have cQ := Q.convergent_value hx
  have cC : Convergent ((Q.confine (Q.range k)).value x) := (Q.confine _).convergent_value hx
  have near : RatioInterval.Sequence.Overlap ((Q.confine (Q.range k)).value x) y :=
    RatioInterval.Sequence.overlap_trans_of_convergent (J := Q.value x) cC.nested cQ cy.nested
      (Q.overlap_confine (inside_refl D) (Q.staysIn_range k oD) hx) e
  Eq.subst (motive := fun F : StreamExtension D =>
      RatioInterval.Sequence.Overlap (F.value x) ((L.extension s E h).along y))
    (value_apply p).symm
    (overlap_along s p h cC.ordered cy.ordered
      (fun n => Integral.confineInterval_inside oR (Q.value x n)) i near)

/-- The expression `s(x)` has on `D` the values of the function `s` on `D`. -/
theorem agree_apply_var (o : Ordered D) {s : L.Symbol}
    (check : Eq (L.check k D (.apply s .var)) Bool.true) (h : Eq (L.test s D) Bool.true) :
    (L.value k D (.apply s .var)).Agree (L.extension s D h) D :=
  fun x hx => overlap_value_apply o check h hx (y := RatioInterval.Sequence.const x)
    ((StreamExtension.identity D).convergent_value hx) (fun _ => hx)
    (RatioInterval.Sequence.overlap_self_iff.mpr (fun _ => RatioInterval.ordered_point x))

end Omega.Elementary.Library
