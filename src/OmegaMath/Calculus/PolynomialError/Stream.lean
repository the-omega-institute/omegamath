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

Polynomials with exact rational coefficients, their divided-power derivatives and their Taylor
expansions on sequences of rational intervals. Overlapping sequences have overlapping values, so
the evaluation respects the equality of interval streams. If the intervals are nested and have width
at most `2 ^ -k` at level `k`, so have the values after a shift of levels computed from the
coefficients and the first interval. For a point and a step that are themselves given by sequences,
the value at their sum overlaps the interval Taylor polynomial with its error term at every level.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Equivalent zero one abs dyadic twoPow leastExponent)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open CoeffList (hasse)
open RatioInterval (Mem magnitude point Inside)
open RatioInterval.Sequence (IsDyadic Ordered Nested Overlap sample shift magnitude_antitone)

/-- Horner's interval values of `p` along a sequence of intervals, level by level. -/
def evaluate (p : List FiniteRatio) (I : Nat → RatioInterval) : Nat → RatioInterval :=
  fun k => horner p (I k)

/-- The least number `s` of levels with `2 ^ s` at least the slope bound of `p` on the first
interval. -/
def evaluationShift (p : List FiniteRatio) (I : Nat → RatioInterval) : Nat :=
  leastExponent (slopeBound p (I Nat.zero))

/-- The values of a polynomial along sequences that overlap at every level overlap at every
level. -/
theorem overlap_evaluate (p : List FiniteRatio) {I J : Nat → RatioInterval} (h : Overlap I J) :
    Overlap (evaluate p I) (evaluate p J) := fun k => overlap_horner p (h k)

/-- The values along an ordered nested sequence form an ordered nested sequence. -/
theorem nested_evaluate (p : List FiniteRatio) {I : Nat → RatioInterval} (o : Ordered I)
    (n : Nested I) : Nested (evaluate p I) :=
  fun k m l => horner_inside p (o m) (n k m l)

/-- Along ordered nested sequences that overlap at every level, the values of a polynomial still
overlap when either sequence is read at arbitrary levels of its own. -/
theorem overlap_sample_evaluate (p : List FiniteRatio) {I J : Nat → RatioInterval}
    (nI : Nested I) (nJ : Nested J) (h : Overlap I J) (f g : Nat → Nat) :
    Overlap (sample f (evaluate p I)) (sample g (evaluate p J)) :=
  overlap_evaluate p (RatioInterval.Sequence.overlap_sample nI nJ h f g)

/-- If the slope bound of `p` on the first interval is at most `2 ^ s`, the values at the levels
`k + s` of an ordered nested sequence at the dyadic rate are again ordered, nested and of width at
most `2 ^ -k`. -/
theorem isDyadic_horner (p : List FiniteRatio) {I : Nat → RatioInterval} (hI : IsDyadic I)
    {s : Nat} (hs : Le (slopeBound p (I Nat.zero)) (twoPow s)) :
    IsDyadic (sample (shift s) (evaluate p I)) :=
  IsDyadic.mk (fun k => ordered_horner p (I (k.add s)))
    (fun k m l => nested_evaluate p hI.ordered hI.nested (k.add s) (m.add s)
      (Nat.add_le_add_right l s))
    (fun k =>
      let J := I (k.add s)
      FiniteRatio.le_trans
        (abs_width_horner_le p (hI.ordered (k.add s))
          (hI.nested Nat.zero (k.add s) (Nat.zero_le _)))
        (FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul hs (hI.rate (k.add s)) (FiniteRatio.abs_nonneg J.width)
            (FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos s)))
          (FiniteRatio.le_of_equivalent (FiniteRatio.twoPow_mul_dyadic s k))))

/-- The values of `p` along an ordered nested sequence at the dyadic rate are again such a sequence
after the shift computed from the coefficients and the first interval. -/
theorem isDyadic_horner_evaluationShift (p : List FiniteRatio) {I : Nat → RatioInterval}
    (hI : IsDyadic I) : IsDyadic (sample (shift (evaluationShift p I)) (evaluate p I)) :=
  isDyadic_horner p hI (FiniteRatio.le_twoPow_leastExponent _)

/-- A polynomial with rational coefficients is a function on interval streams: for ordered nested
sequences `I` and `J` at the dyadic rate that overlap at every level, the values read at the
computed levels are again such sequences, and they overlap at every level. -/
theorem evaluate_respects_overlap (p : List FiniteRatio) {I J : Nat → RatioInterval}
    (hI : IsDyadic I) (hJ : IsDyadic J) (h : Overlap I J) :
    let U := sample (shift (evaluationShift p I)) (evaluate p I)
    let V := sample (shift (evaluationShift p J)) (evaluate p J)
    And (IsDyadic U) (And (IsDyadic V) (Overlap U V)) :=
  And.intro (isDyadic_horner_evaluationShift p hI)
    (And.intro (isDyadic_horner_evaluationShift p hJ)
      (overlap_sample_evaluate p hI.nested hJ.nested h _ _))

/-- For every order `n`, the interval values of the divided-power derivative of order `n` along an
ordered nested sequence at the dyadic rate are again such a sequence after a shift computed for
that order, and at each level they contain the derivative at every rational point of the interval
that is read there. -/
theorem isDyadic_derivativeAt (n : Nat) (p : List FiniteRatio) {I : Nat → RatioInterval}
    (hI : IsDyadic I) :
    let q := hasse ratios n p
    let read := sample (shift (evaluationShift q I)) I
    And (IsDyadic (evaluate q read))
      (∀ k x, Mem x (read k) → Mem (derivativeAt n p x) (evaluate q read k)) :=
  let q := hasse ratios n p
  And.intro (isDyadic_horner_evaluationShift q hI) (fun _ _ hx => value_mem_horner q hx)

/-- At level `k` the interval values of the derivative of order `n` contain the Taylor quotient of
order `n` for every pair `x`, `x + h` in the interval that is read there. For `n = 1` and
`h ≠ 0` these are the difference quotients `(p(x + h) - p(x)) / h`. -/
theorem quotient_mem_derivativeAt_values (n : Nat) (p : List FiniteRatio)
    (I : Nat → RatioInterval) (k : Nat) {x h : FiniteRatio} :
    let q := hasse ratios n p
    let level := sample (shift (evaluationShift q I)) I k
    Mem x level → Mem (x.add h) level → Mem (quotient n p x h) (horner q level) :=
  fun hx hh => quotient_mem n p
    (fun _ hy => value_mem_horner _ (RatioInterval.mem_of_between hx hh hy))

/-- For `h ≠ 0` the Taylor quotient of order one is the difference quotient
`(p(x + h) - p(x)) / h`. -/
theorem quotient_one_eq (p : List FiniteRatio) (x : FiniteRatio) {h : FiniteRatio}
    (hh : Not (Equivalent h zero)) :
    Equivalent (quotient Nat.zero.succ p x h)
      (h.inv.mul ((value p (x.add h)).sub (value p x))) :=
  equivalent_symm (equivalent_trans
    (FiniteRatio.mul_congr (equivalent_refl h.inv) (increment_eq p x h))
    (FiniteRatio.inv_mul_cancel_left hh _))

/-! ### Points and steps given by intervals -/

/-- The interval power `H ^ n`. -/
def intervalPow (H : RatioInterval) (n : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) (point one) (fun _ power => H.mul power) n

/-- The interval value of the Taylor polynomial with terms below degree `n`, at the points of `I`
and the steps in `H`. -/
def intervalTaylorSum (n : Nat) (p : List FiniteRatio) (I H : RatioInterval) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) (point zero)
    (fun k sum => sum.add ((horner (hasse ratios k p) I).mul (intervalPow H k))) n

private theorem pow_mem {H : RatioInterval} {h : FiniteRatio} (hh : Mem h H) (n : Nat) :
    Mem (ratios.pow h n) (intervalPow H n) :=
  Nat.rec (motive := fun n => Mem (ratios.pow h n) (intervalPow H n))
    (RatioInterval.mem_point one) (fun _ ih => RatioInterval.mem_mul hh ih) n

private theorem ordered_taylorSum (n : Nat) (p : List FiniteRatio) (I H : RatioInterval) :
    RatioInterval.Ordered (intervalTaylorSum n p I H) :=
  Nat.rec (motive := fun n => RatioInterval.Ordered (intervalTaylorSum n p I H))
    (RatioInterval.ordered_point zero)
    (fun _ ih => RatioInterval.ordered_add ih (RatioInterval.ordered_mul _ _)) n

/-- For a point `x` in `I` and a step `h` in `H` with `x` and `x + h` in `L`, the value `p(x + h)`
lies in the interval Taylor polynomial with terms below degree `n` plus `H ^ n` times the interval
value of the derivative of order `n` at `L`. -/
theorem value_mem_intervalTaylor (n : Nat) (p : List FiniteRatio) {I H L : RatioInterval}
    {x h : FiniteRatio} (hx : Mem x I) (hh : Mem h H) (hL : Mem x L) (hs : Mem (x.add h) L) :
    Mem (value p (x.add h)) ((intervalTaylorSum n p I H).add
      ((intervalPow H n).mul (horner (hasse ratios n p) L))) :=
  have sum : Mem (taylorSum n p x h) (intervalTaylorSum n p I H) :=
    Nat.rec (motive := fun n => Mem (taylorSum n p x h) (intervalTaylorSum n p I H))
      (RatioInterval.mem_point zero)
      (fun k ih => RatioInterval.mem_add_of_ordered (ordered_taylorSum k p I H)
        (RatioInterval.ordered_mul _ _) ih
        (RatioInterval.mem_mul (value_mem_horner (hasse ratios k p) hx) (pow_mem hh k))) n
  RatioInterval.mem_congr (equivalent_symm (value_add_eq n p x h))
    (RatioInterval.mem_add_of_ordered (ordered_taylorSum n p I H) (RatioInterval.ordered_mul _ _)
      sum (RatioInterval.mem_mul (pow_mem hh n) (quotient_mem n p
        (fun _ hy => value_mem_horner _ (RatioInterval.mem_of_between hL hs hy)))))

/-- The Taylor formula with error term for a point and a step given by ordered sequences `I` and
`H`. If at every level `L` contains the interval of the point and that of the sum, then at every
level the value of `p` along `I + H` overlaps the interval Taylor polynomial with terms below
degree `n` plus `H ^ n` times the interval value of the derivative of order `n` at `L`. For
`n = 3` this is the second-order jet with its error. -/
theorem overlap_evaluate_add (n : Nat) (p : List FiniteRatio) {I H L : Nat → RatioInterval}
    (oI : Ordered I) (oH : Ordered H) (hI : ∀ k, Inside (I k) (L k))
    (hs : ∀ k, Inside ((I k).add (H k)) (L k)) :
    Overlap (evaluate p (RatioInterval.Sequence.add I H))
      (fun k => (intervalTaylorSum n p (I k) (H k)).add
        ((intervalPow (H k) n).mul (horner (hasse ratios n p) (L k)))) :=
  fun k =>
    let S := (I k).add (H k)
    let T := (intervalTaylorSum n p (I k) (H k)).add
      ((intervalPow (H k) n).mul (horner (hasse ratios n p) (L k)))
    let v := value p S.lower
    have oS : RatioInterval.Ordered S := RatioInterval.ordered_add (oI k) (oH k)
    have left := (RatioInterval.mem_iff_of_ordered (ordered_horner p S)).mp
      (value_mem_horner p (RatioInterval.mem_lower S))
    have right : Mem v T := value_mem_intervalTaylor n p
      (RatioInterval.mem_lower (I k)) (RatioInterval.mem_lower (H k))
      (RatioInterval.mem_of_inside (oI k) (hI k) (RatioInterval.mem_lower (I k)))
      (RatioInterval.mem_of_inside oS (hs k) (RatioInterval.mem_lower S))
    have bounds := (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_add
      (ordered_taylorSum n p (I k) (H k)) (RatioInterval.ordered_mul _ _))).mp right
    And.intro (FiniteRatio.le_trans left.left bounds.right)
      (FiniteRatio.le_trans bounds.left left.right)

end Omega.RatioPolynomial
