/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Polynomial

/-!
Omega original.

Enclosures of a zero of a polynomial with exact rational coefficients by sequences of rational
intervals. An enclosure is a sign change across each interval; no real number is involved. The
interval values of the polynomial along such a sequence meet zero, and where the derivative does
not vanish, all enclosures overlap each other.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow polyEval derivative)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

/-- If a polynomial changes sign across an interval, its interval value contains zero. The
endpoints need not be in order. -/
theorem zero_mem_polyValue {p : List FiniteRatio} {I : RatioInterval}
    (h : SignChange (polyEval p) I) : Mem zero (polyValue p I) :=
  have l := mem_polyValue p (mem_lower I)
  have u := mem_polyValue p (mem_upper I)
  h.elim (fun r => mem_of_between l u r.left r.right)
    (fun r => mem_of_between u l r.right r.left)

/-- If a polynomial changes sign across an ordered interval inside `K`, then at every point of the
interval its absolute value is at most the slope bound on `K` times the width of the interval. -/
theorem abs_polyEval_le {p : List FiniteRatio} {I K : RatioInterval} (o : Ordered I)
    (i : Inside I K) (h : SignChange (polyEval p) I) {x : FiniteRatio} (hx : Mem x I) :
    Le (polyEval p x).abs ((slopeBound p K).mul I.width.abs) :=
  let J := polyValue p I
  have z := (mem_iff_of_ordered (ordered_polyValue p I)).mp (zero_mem_polyValue h)
  have v := (mem_iff_of_ordered (ordered_polyValue p I)).mp (mem_polyValue p hx)
  have high : Le (polyEval p x) J.width := FiniteRatio.le_congr
    (rationalRingLaws.add_zero _) (equivalent_refl _)
    (FiniteRatio.add_le_add v.right (FiniteRatio.neg_nonneg z.left))
  have low : Le J.width.neg (polyEval p x) := FiniteRatio.le_congr
    (equivalent_symm (FiniteRatio.neg_sub J.upper J.lower)) (rationalRingLaws.add_zero _)
    (FiniteRatio.add_le_add v.left (FiniteRatio.neg_nonpos z.right))
  FiniteRatio.le_trans (FiniteRatio.abs_le_iff.mpr (And.intro low high))
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (abs_width_polyValue_le p o i))

/-- Let the interval value of the derivative of `p` on `K` avoid zero. Then any two ordered
intervals inside `K` across which `p` changes sign overlap. -/
theorem overlap_of_derivative_avoidsZero (p : List FiniteRatio) {I J K : RatioInterval}
    (h : AvoidsZero (polyValue (derivative p) K)) (oI : Ordered I) (oJ : Ordered J)
    (iI : Inside I K) (iJ : Inside J K) (hI : SignChange (polyEval p) I)
    (hJ : SignChange (polyEval p) J) : Overlap I J :=
  overlap_of_strictlyMonotone (strictlyMonotone_of_avoidsZero p h) oI oJ iI iJ hI hJ

/-- If the derivative of `p` has one strict sign at all ratios of `K`, then `p` is strictly
monotone on `K`. An interval value of the derivative that avoids zero is not needed. -/
theorem strictlyMonotone_of_derivative_sign (p : List FiniteRatio) {K : RatioInterval}
    (h : Or (∀ z, Mem z K → Lt zero (polyEval (derivative p) z))
      (∀ z, Mem z K → Lt (polyEval (derivative p) z) zero)) :
    Or (StrictlyIncreasing (polyEval p) K) (StrictlyDecreasing (polyEval p) K) :=
  h.elim
    (fun g => Or.inl (strictlyIncreasing_of_derivative_pos (hasDerivative_polyEval p K) g))
    (fun g => Or.inr (strictlyDecreasing_of_derivative_neg (hasDerivative_polyEval p K) g))

/-- Without a condition on the derivative, enclosures need not overlap: `x² - 1` changes sign, in
the sense that includes the value zero, across `[-1, -1]` and across `[1, 1]`, both inside
`[-1, 1]`. -/
theorem overlap_needs_derivative :
    let p := List.cons one.neg (List.cons zero (List.cons one List.nil))
    And (And (SignChange (polyEval p) (point one.neg)) (SignChange (polyEval p) (point one)))
      (And (And (Inside (point one.neg) ⟨one.neg, one⟩) (Inside (point one) ⟨one.neg, one⟩))
        (Not (Overlap (point one.neg) (point one)))) :=
  let p := List.cons one.neg (List.cons zero (List.cons one List.nil))
  have v : Equivalent (polyEval p one.neg) zero := rfl
  have w : Equivalent (polyEval p one) zero := rfl
  have l : Lt one.neg one := FiniteRatio.lt_of_lt_of_le
    (FiniteRatio.neg_of_neg_pos (x := one.neg) FiniteRatio.zero_lt_one) FiniteRatio.zero_le_one
  And.intro
    (And.intro
      (Or.inl (And.intro (FiniteRatio.le_of_equivalent v) (FiniteRatio.ge_of_equivalent v)))
      (Or.inl (And.intro (FiniteRatio.le_of_equivalent w) (FiniteRatio.ge_of_equivalent w))))
    (And.intro (And.intro (And.intro (FiniteRatio.le_refl _) l.left)
        (And.intro l.left (FiniteRatio.le_refl _)))
      (fun h => lt_iff_not_le.mp l h.right))

namespace Sequence

/-- The interval values of a polynomial along a sequence of intervals. -/
def evaluate (p : List FiniteRatio) (I : Nat → RatioInterval) : Nat → RatioInterval :=
  fun k => polyValue p (I k)

/-- The interval values along an ordered nested sequence are ordered and nested. -/
theorem evaluate_nested (p : List FiniteRatio) {I : Nat → RatioInterval} (o : Ordered I)
    (n : Nested I) : And (Ordered (evaluate p I)) (Nested (evaluate p I)) :=
  And.intro (fun k => ordered_polyValue p (I k))
    (fun k m l => polyValue_inside p (o m) (n k m l))

/-- The interval values of a polynomial along an enclosure of a zero contain zero at every
level. -/
theorem overlap_evaluate_zero {p : List FiniteRatio} {I : Nat → RatioInterval}
    (h : ∀ k, SignChange (polyEval p) (I k)) : Overlap (evaluate p I) (const zero) :=
  fun k => (mem_iff_of_ordered (ordered_polyValue p (I k))).mp (zero_mem_polyValue (h k))

/-- A polynomial of an ordered nested sequence at the dyadic rate is again such a sequence once it
is read `s` levels later, where `2^s` is at least the slope bound on the first interval. -/
theorem isDyadic_evaluate (p : List FiniteRatio) {I : Nat → RatioInterval} (h : IsDyadic I)
    {s : Nat} (hs : Le (slopeBound p (I Nat.zero)) (twoPow s)) :
    IsDyadic (sample (shift s) (evaluate p I)) :=
  have e := evaluate_nested p h.ordered h.nested
  IsDyadic.mk (ordered_sample e.left _) (nested_sample e.right (shift_monotone s))
    (fun k => FiniteRatio.le_trans
      (abs_width_polyValue_le p (h.ordered (k.add s))
        (h.nested Nat.zero (k.add s) (Nat.zero_le _)))
      (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.twoPow_mul_dyadic s k)
        (FiniteRatio.mul_le_mul hs (h.rate (k.add s)) (FiniteRatio.abs_nonneg _)
          (FiniteRatio.twoPow_pos s).left)))

/-- Bisection of a polynomial with `p l ≤ 0 ≤ p r` and `l ≤ r`: the intervals are ordered and
nested, level `k` has width exactly `(r - l) / 2^k`, `p` is at most zero at every lower endpoint
and at least zero at every upper one, and the interval value of `p` contains zero at every
level. -/
theorem polynomial_enclosure (p : List FiniteRatio) {l r : FiniteRatio} (o : Le l r)
    (hl : Le (polyEval p l) zero) (hr : Le zero (polyEval p r)) :
    let I := bisect (polyEval p) ⟨l, r⟩
    And (And (Ordered I) (Nested I))
      (And (∀ k, Equivalent (I k).width ((r.sub l).mul (dyadic k)))
        (And (∀ k, Rises (polyEval p) (I k)) (∀ k, Mem zero (polyValue p (I k))))) :=
  have rises := rises_bisect (f := polyEval p) (I := ⟨l, r⟩) (And.intro hl hr)
  And.intro (And.intro (ordered_bisect _ o) (nested_bisect _ o))
    (And.intro (width_bisect _ ⟨l, r⟩)
      (And.intro rises (fun k => zero_mem_polyValue (Or.inl (rises k)))))

/-- Let the interval value of the derivative of `p` on `K` avoid zero. Then two sequences of
ordered intervals inside `K` across which `p` changes sign overlap at every pair of levels. -/
theorem enclosures_overlap (p : List FiniteRatio) {K : RatioInterval}
    (h : RatioInterval.AvoidsZero (polyValue (derivative p) K)) {I J : Nat → RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (iI : ∀ k, Inside (I k) K) (iJ : ∀ k, Inside (J k) K)
    (hI : ∀ k, SignChange (polyEval p) (I k)) (hJ : ∀ k, SignChange (polyEval p) (J k))
    (k m : Nat) : RatioInterval.Overlap (I k) (J m) :=
  overlap_of_derivative_avoidsZero p h (oI k) (oJ m) (iI k) (iJ m) (hI k) (hJ m)

end Sequence

/-- Where `p` is strictly monotone, a rational zero of `p` lies in every ordered interval across
which `p` changes sign. -/
theorem root_mem (p : List FiniteRatio) {I K : RatioInterval} {c : FiniteRatio}
    (h : Or (StrictlyIncreasing (polyEval p) K) (StrictlyDecreasing (polyEval p) K))
    (o : Ordered I) (i : Inside I K) (hI : SignChange (polyEval p) I) (hc : Mem c K)
    (ok : Ordered K) (z : Equivalent (polyEval p c) zero) : Mem c I :=
  have v := overlap_of_strictlyMonotone h (J := point c) o (FiniteRatio.le_refl c) i
    ((mem_iff_of_ordered ok).mp hc) hI
    (Or.inl (And.intro (FiniteRatio.le_of_equivalent z) (FiniteRatio.ge_of_equivalent z)))
  (mem_iff_of_ordered o).mpr v

end Omega.RatioInterval
