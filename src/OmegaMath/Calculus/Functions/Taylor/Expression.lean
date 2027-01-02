/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Domain
public import OmegaMath.Calculus.Functions.Taylor.Ordinary

/-!
Omega original.

The Taylor formula and the central second difference for expressions. The symbolic derivatives of an
expression that passes its check on an interval are successive derivatives of its value there, of
every order. The remainder of the Taylor polynomial and the bound for the second difference are
computed from the value of the symbolic derivative at an interval.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary.Library

open FiniteRatio (Le Lt Equivalent zero natDiv)
open RatioInterval (Inside Ordered Overlap Mem point ball inside_trans inside_refl)
open RatioPolynomial (ratios)
open JetSeq (factorial)
open Integral (StreamExtension)
open Integral.StreamExtension (Successive divided taylorError jet overlap_value_toFun)

variable (L : Library) {k : Nat} {D : RatioInterval}

/-- The values of an expression and of its symbolic derivatives of the orders `1, 2, …`. -/
def derivatives (k : Nat) (D : RatioInterval) (e : Expression L.Symbol) (j : Nat) :
    StreamExtension D := L.value k D (L.iterated e j)

variable {L}

/-- If an expression passes its check on `D`, then the values of its symbolic derivatives are
successive derivatives on `D` up to every order. -/
theorem successive_derivatives (o : Ordered D) (e : Expression L.Symbol)
    (h : Eq (L.check k D e) Bool.true) (n : Nat) : Successive (L.derivatives k D e) n D :=
  fun j _ => primitive_derivative o (L.iterated e j) (check_iterated h j)

private theorem overlap_between (F : StreamExtension D) {a b : FiniteRatio} {R : RatioInterval}
    (oR : Ordered R) (hR : Inside R D) (ha : Inside (point a) R) (hb : Inside (point b) R)
    (i : Nat) (y : FiniteRatio) (hy : Mem y ⟨a, b⟩) (j : Nat) :
    Overlap (F.value y j) ((F.map i).toFun R) :=
  overlap_value_toFun F ((RatioInterval.mem_iff_of_ordered oR).mp
    (RatioInterval.mem_of_between ((RatioInterval.mem_iff_of_ordered oR).mpr ha)
      ((RatioInterval.mem_iff_of_ordered oR).mpr hb) hy)) hR j i

/-- The Taylor formula for expressions. Let an expression pass its check on `D` and let the interval
`R` in `D` contain `x` and `x + h`. The value at `x + h` minus the Taylor polynomial with terms
below order `n`, whose coefficients are the values at `x` of the symbolic derivatives of order `j`
divided by `j!`, lies in `h ^ n / n!` times the computed value of the symbolic derivative of order
`n` at `R`, at every level `i`. -/
theorem overlap_taylorError (o : Ordered D) {e : Expression L.Symbol}
    (check : Eq (L.check k D e) Bool.true) (n : Nat) {x h : FiniteRatio} {R : RatioInterval}
    (oR : Ordered R) (hR : Inside R D) (hx : Inside (point x) R) (hh : Inside (point (x.add h)) R)
    (i m : Nat) :
    Overlap (taylorError (divided (L.derivatives k D e)) n x h m)
      ((point ((ratios.pow h n).mul (natDiv Nat.one (factorial n)))).mul
        (((L.value k D (L.iterated e n)).map i).toFun R)) :=
  (successive_derivatives o e check n).overlap_taylorError n (inside_refl D) (inside_trans hx hR)
    (inside_trans hh hR)
    (overlap_between (L.value k D (L.iterated e n)) oR hR hx hh i) m

/-- The jet of second order of an expression. The value at `x + h` minus
`f(x) + f'(x) h + f''(x) h² / 2` lies in `h³ / 3!` times the computed value of the symbolic third
derivative at an interval `R` in `D` that contains `x` and `x + h`. -/
theorem overlap_sub_jet (o : Ordered D) {e : Expression L.Symbol}
    (check : Eq (L.check k D e) Bool.true) {x h : FiniteRatio} {R : RatioInterval}
    (oR : Ordered R) (hR : Inside R D) (hx : Inside (point x) R) (hh : Inside (point (x.add h)) R)
    (i m : Nat) :
    let three := Nat.zero.succ.succ.succ
    Overlap (((L.value k D e).value (x.add h) m).add (jet (L.derivatives k D e) x h m).neg)
      ((point ((h.mul (h.mul h)).mul (natDiv Nat.one (factorial three)))).mul
        (((L.value k D (L.iterated e three)).map i).toFun R)) :=
  (successive_derivatives o e check Nat.zero.succ.succ.succ).overlap_sub_jet (inside_refl D)
    (inside_trans hx hR) (inside_trans hh hR)
    (overlap_between (L.value k D (L.iterated e Nat.zero.succ.succ.succ)) oR hR hx hh i) m

/-- The central second difference of an expression. Let an expression pass its check on `D` and let
the interval `R` in `D` contain `x - h` and `x + h`, with `h ≠ 0`. Then
`(f(x + h) + f(x - h) - 2 f(x)) / h²` differs from the value at `x` of the symbolic second
derivative by at most `h² M / 12`, where `M` is the greatest absolute value of a number in the
computed value of the symbolic fourth derivative at `R`. -/
theorem secondDifference_explicit (o : Ordered D) {e : Expression L.Symbol}
    (check : Eq (L.check k D e) Bool.true) {x h : FiniteRatio} (hh : Not (Equivalent h zero))
    {R : RatioInterval} (hR : Inside R D) (hl : Inside (point (x.sub h)) R)
    (hu : Inside (point (x.add h)) R) (i m : Nat) :
    let two := Nat.zero.succ.succ
    let four := two.succ.succ
    let M := (((L.value k D (L.iterated e four)).map i).toFun R).magnitude
    Overlap (((point (h.mul h).inv).mul ((L.value k D e).secondDifference x h m)).add
        ((L.value k D (L.iterated e two)).value x m).neg)
      (ball (((h.mul h).mul (natDiv two (factorial four))).mul M)) :=
  (successive_derivatives o e check Nat.zero.succ.succ.succ.succ).secondDifference_explicit
    (inside_refl D) hh hR hl hu i m

end Omega.Elementary.Library
