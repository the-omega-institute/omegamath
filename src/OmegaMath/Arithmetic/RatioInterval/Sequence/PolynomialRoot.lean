/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Calculus.PolynomialError.StrictlyMonotone
public import OmegaMath.Calculus.PolynomialError.Stream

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

open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open RatioPolynomial (value horner ratios)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

/-- If a polynomial changes sign across an interval, its interval value contains zero. The
endpoints need not be in order. -/
theorem zero_mem_horner {p : List FiniteRatio} {I : RatioInterval}
    (h : SignChange (value p) I) : Mem zero (horner p I) :=
  have l := RatioPolynomial.value_mem_horner p (mem_lower I)
  have u := RatioPolynomial.value_mem_horner p (mem_upper I)
  h.elim (fun r => mem_of_between l u (mem_iff.mpr (Or.inl r)))
    (fun r => mem_of_between l u (mem_iff.mpr (Or.inr (And.intro r.right r.left))))

/-- If a polynomial changes sign across an ordered interval inside `K`, then at every point of the
interval its absolute value is at most the slope bound on `K` times the width of the interval. -/
theorem abs_value_le_of_signChange {p : List FiniteRatio} {I K : RatioInterval} (o : Ordered I)
    (i : Inside I K) (h : SignChange (value p) I) {x : FiniteRatio} (hx : Mem x I) :
    Le (value p x).abs ((RatioPolynomial.slopeBound p K).mul I.width.abs) :=
  let J := horner p I
  have z := (mem_iff_of_ordered (RatioPolynomial.ordered_horner p I)).mp (zero_mem_horner h)
  have v := (mem_iff_of_ordered (RatioPolynomial.ordered_horner p I)).mp
    (RatioPolynomial.value_mem_horner p hx)
  have high : Le (value p x) J.width := FiniteRatio.le_congr
    (rationalRingLaws.add_zero _) (equivalent_refl _)
    (FiniteRatio.add_le_add v.right (FiniteRatio.neg_nonneg z.left))
  have low : Le J.width.neg (value p x) := FiniteRatio.le_congr
    (equivalent_symm (FiniteRatio.neg_sub J.upper J.lower)) (rationalRingLaws.add_zero _)
    (FiniteRatio.add_le_add v.left (FiniteRatio.neg_nonpos z.right))
  FiniteRatio.le_trans (FiniteRatio.abs_le_iff.mpr (And.intro low high))
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (RatioPolynomial.abs_width_horner_le p o i))

/-- Let the interval value of the derivative of `p` on `K` avoid zero. Then any two ordered
intervals inside `K` across which `p` changes sign overlap. -/
theorem overlap_of_derivative_avoidsZero (p : List FiniteRatio) {I J K : RatioInterval}
    (h : AvoidsZero (horner (CoeffList.hasse ratios Nat.one p) K)) (oI : Ordered I) (oJ : Ordered J)
    (iI : Inside I K) (iJ : Inside J K) (hI : SignChange (value p) I)
    (hJ : SignChange (value p) J) : Overlap I J :=
  overlap_of_strictlyMonotone (RatioPolynomial.strictlyMonotone_of_avoidsZero p h) oI oJ iI iJ hI hJ

/-- Without a condition on the derivative, enclosures need not overlap: `x² - 1` changes sign, in
the sense that includes the value zero, across `[-1, -1]` and across `[1, 1]`, both inside
`[-1, 1]`. -/
theorem overlap_needs_derivative :
    let p := List.cons one.neg (List.cons zero (List.cons one List.nil))
    And (And (SignChange (value p) (point one.neg)) (SignChange (value p) (point one)))
      (And (And (Inside (point one.neg) ⟨one.neg, one⟩) (Inside (point one) ⟨one.neg, one⟩))
        (Not (Overlap (point one.neg) (point one)))) :=
  let p := List.cons one.neg (List.cons zero (List.cons one List.nil))
  have v : Equivalent (value p one.neg) zero := rfl
  have w : Equivalent (value p one) zero := rfl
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

/-- The interval values of a polynomial along an enclosure of a zero contain zero at every
level. -/
theorem overlap_evaluate_zero {p : List FiniteRatio} {I : Nat → RatioInterval}
    (h : ∀ k, SignChange (value p) (I k)) : Overlap (RatioPolynomial.evaluate p I) (const zero) :=
  fun k => (mem_iff_of_ordered (RatioPolynomial.ordered_horner p (I k))).mp (zero_mem_horner (h k))

/-- Bisection of a polynomial with `p l ≤ 0 ≤ p r` and `l ≤ r`: the intervals are ordered and
nested, level `k` has width exactly `(r - l) / 2^k`, `p` is at most zero at every lower endpoint
and at least zero at every upper one, and the interval value of `p` contains zero at every
level. -/
theorem polynomial_enclosure (p : List FiniteRatio) {l r : FiniteRatio} (o : Le l r)
    (hl : Le (value p l) zero) (hr : Le zero (value p r)) :
    let I := bisect (value p) ⟨l, r⟩
    And (And (Ordered I) (Nested I))
      (And (∀ k, Equivalent (I k).width ((r.sub l).mul (dyadic k)))
        (And (∀ k, Rises (value p) (I k)) (∀ k, Mem zero (horner p (I k))))) :=
  have rises := rises_bisect (f := value p) (I := ⟨l, r⟩) (And.intro hl hr)
  And.intro (And.intro (ordered_bisect _ o) (nested_bisect _ o))
    (And.intro (width_bisect _ ⟨l, r⟩)
      (And.intro rises (fun k => zero_mem_horner (Or.inl (rises k)))))

/-- Let the interval value of the derivative of `p` on `K` avoid zero. Then two sequences of
ordered intervals inside `K` across which `p` changes sign overlap at every pair of levels. -/
theorem enclosures_overlap (p : List FiniteRatio) {K : RatioInterval}
    (h : RatioInterval.AvoidsZero (horner (CoeffList.hasse ratios Nat.one p) K))
    {I J : Nat → RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (iI : ∀ k, Inside (I k) K) (iJ : ∀ k, Inside (J k) K)
    (hI : ∀ k, SignChange (value p) (I k)) (hJ : ∀ k, SignChange (value p) (J k))
    (k m : Nat) : RatioInterval.Overlap (I k) (J m) :=
  overlap_of_derivative_avoidsZero p h (oI k) (oJ m) (iI k) (iJ m) (hI k) (hJ m)

/-- Let the derivative of `p` have one strict sign at every ratio in `K`; its interval value may
contain zero. Then two sequences of ordered intervals inside `K` across which `p` changes sign
overlap at every pair of levels. -/
theorem enclosures_overlap_of_derivativeAt (p : List FiniteRatio) {K : RatioInterval}
    (h : Or (∀ z, Mem z K → Lt zero (RatioPolynomial.derivativeAt Nat.one p z))
      (∀ z, Mem z K → Lt (RatioPolynomial.derivativeAt Nat.one p z) zero))
    {I J : Nat → RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (iI : ∀ k, Inside (I k) K) (iJ : ∀ k, Inside (J k) K)
    (hI : ∀ k, SignChange (value p) (I k)) (hJ : ∀ k, SignChange (value p) (J k))
    (k m : Nat) : RatioInterval.Overlap (I k) (J m) :=
  overlap_of_strictlyMonotone
    (h.elim (fun g => Or.inl (RatioPolynomial.strictlyIncreasing_of_derivativeAt_pos p g))
      (fun g => Or.inr (RatioPolynomial.strictlyDecreasing_of_derivativeAt_neg p g)))
    (oI k) (oJ m) (iI k) (iJ m) (hI k) (hJ m)

end Sequence

/-- Where `p` is strictly monotone, a rational zero of `p` lies in every ordered interval across
which `p` changes sign. -/
theorem root_mem (p : List FiniteRatio) {I K : RatioInterval} {c : FiniteRatio}
    (h : Or (StrictlyIncreasing (value p) K) (StrictlyDecreasing (value p) K))
    (o : Ordered I) (i : Inside I K) (hI : SignChange (value p) I) (hc : Mem c K)
    (z : Equivalent (value p c) zero) : Mem c I :=
  have ok : Ordered K := FiniteRatio.le_trans i.left (FiniteRatio.le_trans o i.right)
  have v := overlap_of_strictlyMonotone h (J := point c) o (FiniteRatio.le_refl c) i
    ((mem_iff_of_ordered ok).mp hc) hI
    (Or.inl (And.intro (FiniteRatio.le_of_equivalent z) (FiniteRatio.ge_of_equivalent z)))
  (mem_iff_of_ordered o).mpr v

end Omega.RatioInterval
