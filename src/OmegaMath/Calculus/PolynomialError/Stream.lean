/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Enclosure
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic

/-!
Omega original.

Polynomials, their divided-power derivatives and their difference quotients on sequences of
nested rational intervals. If the intervals have width at most `2 ^ -k` at level `k`, so have the
interval values of the polynomial after a shift of levels computed from the coefficients and the
first interval.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Equivalent zero one abs dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (hasse)
open RatioInterval (Mem magnitude)
open RatioInterval.Sequence (IsDyadic sample shift magnitude_antitone)

/-- The number of levels by which a sequence of intervals is read later when `p` is evaluated on
it: an exponent `s` with `2 ^ s` at least the first derivative, at the magnitude of the first
interval, of the polynomial with the absolute values of the coefficients. -/
def evaluationShift (p : List FiniteRatio) (I : Nat → RatioInterval) : Nat :=
  (derivative Nat.zero.succ (absolute p) (magnitude (I Nat.zero))).num.natAbs

/-- If the first derivative of the polynomial with the absolute values of the coefficients is at
most `2 ^ s` at a bound `X` of the first interval, Horner's interval values of `p` at the levels
`k + s` of an ordered nested sequence at the dyadic rate are again ordered, nested and of width at
most `2 ^ -k`. -/
theorem isDyadic_horner (p : List FiniteRatio) {I : Nat → RatioInterval} (hI : IsDyadic I)
    {X : FiniteRatio} {s : Nat} (hX : Le (magnitude (I Nat.zero)) X)
    (hs : Le (derivative Nat.zero.succ (absolute p) X) (twoPow s)) :
    IsDyadic (fun k => horner p (sample (shift s) I k)) :=
  IsDyadic.mk (fun k => ordered_horner p (I (k.add s)))
    (fun k m l => horner_inside p (hI.ordered (m.add s))
      (hI.nested (k.add s) (m.add s) (Nat.add_le_add_right l s)))
    (fun k =>
      let J := I (k.add s)
      have small : Le (magnitude J) X := FiniteRatio.le_trans
        (magnitude_antitone hI.ordered hI.nested (Nat.zero_le (k.add s))) hX
      FiniteRatio.le_trans (abs_width_horner_le p small)
        (FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg J.width) hs)
          (FiniteRatio.le_trans
            (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt
              (FiniteRatio.twoPow_pos s)) (hI.rate (k.add s)))
            (FiniteRatio.le_of_equivalent (equivalent_trans
              (FiniteRatio.mul_comm (dyadic (k.add s)) (twoPow s))
              (FiniteRatio.twoPow_mul_dyadic s k))))))

/-- Horner's interval values of `p` on an ordered nested sequence at the dyadic rate are again
such a sequence after the shift read off the coefficients and the first interval. -/
theorem isDyadic_horner_evaluationShift (p : List FiniteRatio) {I : Nat → RatioInterval}
    (hI : IsDyadic I) :
    IsDyadic (fun k => horner p (sample (shift (evaluationShift p I)) I k)) :=
  isDyadic_horner p hI (FiniteRatio.le_refl _)
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.abs_le_twoPow _))

/-- All coordinates of a jet on a sequence of intervals: for every order `n`, the interval values
of the divided-power derivative of order `n` are ordered, nested and of width at most `2 ^ -k`
after a computed shift, and at a point of all intervals they contain the derivative there. -/
theorem isDyadic_derivative (n : Nat) (p : List FiniteRatio) {I : Nat → RatioInterval}
    (hI : IsDyadic I) :
    let q := hasse ratios n p
    let values := fun k => horner q (sample (shift (evaluationShift q I)) I k)
    And (IsDyadic values)
      (∀ x, (∀ k, Mem x (I k)) → ∀ k, Mem (derivative n p x) (values k)) :=
  let q := hasse ratios n p
  And.intro (isDyadic_horner_evaluationShift q hI)
    (fun _ hx k => value_mem_horner q (hx (k.add (evaluationShift q I))))

/-- At level `k` the interval values of the derivative of order `n` contain the Taylor quotient of
order `n` for every pair `x`, `x + h` in the interval that is read there. For `n = 1` and
`h ≠ 0` these are the difference quotients `(p(x + h) - p(x)) / h`. -/
theorem quotient_mem_derivative_values (n : Nat) (p : List FiniteRatio)
    (I : Nat → RatioInterval) (k : Nat) {x h : FiniteRatio} :
    let q := hasse ratios n p
    let level := sample (shift (evaluationShift q I)) I k
    Mem x level → Mem (x.add h) level → Mem (quotient n p x h) (horner q level) :=
  fun hx hh => quotient_mem n p (fun _ hy => value_mem_horner _ (mem_of_between hx hh hy))

/-- For `h ≠ 0` the Taylor quotient of order one is the difference quotient
`(p(x + h) - p(x)) / h`. -/
theorem quotient_one_eq (p : List FiniteRatio) (x : FiniteRatio) {h : FiniteRatio}
    (hh : Not (Equivalent h zero)) :
    Equivalent (quotient Nat.zero.succ p x h)
      (h.inv.mul ((value p (x.add h)).sub (value p x))) :=
  equivalent_symm (equivalent_trans
    (FiniteRatio.mul_congr (equivalent_refl h.inv) (increment_eq p x h))
    (FiniteRatio.inv_mul_cancel_left hh _))

end Omega.RatioPolynomial
