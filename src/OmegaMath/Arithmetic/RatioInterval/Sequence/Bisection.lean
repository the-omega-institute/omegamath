/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic

/-!
Omega original.

Bisection of an interval of exact ratios for an arbitrary function `f` on ratios. A sign change
of `f` across the interval is kept at every level and the width is halved exactly. When `f` is
strictly monotone, any two ordered intervals across which it changes sign overlap.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

/-! ### One halving step -/

/-- The point halfway between the two endpoints. -/
def midpoint (I : RatioInterval) : FiniteRatio := (I.lower.add I.upper).half

/-- The part from the lower endpoint to the midpoint. -/
def lowerHalf (I : RatioInterval) : RatioInterval := ⟨I.lower, I.midpoint⟩

/-- The part from the midpoint to the upper endpoint. -/
def upperHalf (I : RatioInterval) : RatioInterval := ⟨I.midpoint, I.upper⟩

/-- `f` is at most zero at the lower endpoint and at least zero at the upper one. -/
def Rises (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : Prop :=
  And (Le (f I.lower) zero) (Le zero (f I.upper))

/-- Between the two endpoints `f` passes from one side of zero to the other, in either direction;
the value zero belongs to both sides. -/
def SignChange (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : Prop :=
  Or (Rises f I) (And (Le zero (f I.lower)) (Le (f I.upper) zero))

/-- The lower half when `f` is at least zero at the midpoint, and the upper half when it is
negative there. -/
def halve (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : RatioInterval :=
  Int.rec (motive := fun _ => RatioInterval) (fun _ => I.lowerHalf) (fun _ => I.upperHalf)
    (f I.midpoint).num

/-- A property of the chosen half may be checked on both halves, each under the sign of `f` at the
midpoint that leads to it. -/
theorem halve_elim {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (P : RatioInterval → Prop)
    (h : Le zero (f I.midpoint) → P I.lowerHalf) (g : Lt (f I.midpoint) zero → P I.upperHalf) :
    P (halve f I) :=
  have order := FiniteRatio.zero_le_iff_num_nonneg (x := f I.midpoint)
  Int.rec (motive := fun t => (Int.NonNeg t → Le zero (f I.midpoint)) →
      (Le zero (f I.midpoint) → Int.NonNeg t) →
      P (Int.rec (motive := fun _ => RatioInterval) (fun _ => I.lowerHalf)
        (fun _ => I.upperHalf) t))
    (fun n l _ => h (l (Int.NonNeg.mk n)))
    (fun n _ r => g (lt_iff_not_le.mpr (fun l => Int.not_nonneg_negSucc n (r l))))
    (f I.midpoint).num order.mpr order.mp

/-- At a midpoint where `f` is at least zero the lower half is chosen. -/
theorem halve_of_nonneg {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : Le zero (f I.midpoint)) : Eq (halve f I) I.lowerHalf :=
  halve_elim (fun J => Eq J I.lowerHalf) (fun _ => rfl)
    (fun g => False.elim (lt_iff_not_le.mp g h))

/-- At a midpoint where `f` is negative the upper half is chosen. -/
theorem halve_of_neg {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : Lt (f I.midpoint) zero) : Eq (halve f I) I.upperHalf :=
  halve_elim (fun J => Eq J I.upperHalf) (fun g => False.elim (lt_iff_not_le.mp h g))
    (fun _ => rfl)

private abbrev h2 : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩

private abbrev three (a b c : FiniteRatio) : Variables FiniteRatio :=
  .cons a (.cons b (.cons c (Variables.nil rationalRing)))

/-- The lower half has half the width. -/
theorem width_lowerHalf (I : RatioInterval) :
    Equivalent I.lowerHalf.width I.width.half :=
  equivalent_trans (FiniteRatio.add_congr (equivalent_refl I.midpoint)
      (FiniteRatio.neg_congr (equivalent_symm (FiniteRatio.half_add_half I.lower))))
    (prove rationalRing rationalRingLaws (three I.lower I.upper h2)
      (.sub (.mul (.add e0 e1) e2) (.add (.mul e0 e2) (.mul e0 e2))) (.mul (.sub e1 e0) e2) rfl)

/-- The upper half has half the width. -/
theorem width_upperHalf (I : RatioInterval) :
    Equivalent I.upperHalf.width I.width.half :=
  equivalent_trans (FiniteRatio.add_congr (equivalent_symm (FiniteRatio.half_add_half I.upper))
      (equivalent_refl I.midpoint.neg))
    (prove rationalRing rationalRingLaws (three I.lower I.upper h2)
      (.sub (.add (.mul e1 e2) (.mul e1 e2)) (.mul (.add e0 e1) e2)) (.mul (.sub e1 e0) e2) rfl)

/-- The chosen half has half the width. -/
theorem width_halve (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    Equivalent (halve f I).width I.width.half :=
  halve_elim (fun J => Equivalent J.width I.width.half) (fun _ => width_lowerHalf I)
    (fun _ => width_upperHalf I)

private theorem half_nonneg {x : FiniteRatio} (h : Le zero x) : Le zero x.half :=
  FiniteRatio.mul_nonneg h (FiniteRatio.half_pos FiniteRatio.zero_lt_one).left

/-- The midpoint of an ordered interval lies between its endpoints. -/
theorem midpoint_between {I : RatioInterval} (o : Ordered I) :
    And (Le I.lower I.midpoint) (Le I.midpoint I.upper) :=
  have nn := half_nonneg (FiniteRatio.sub_nonneg_iff.mpr o)
  And.intro
    (FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (width_lowerHalf I)) nn))
    (FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (width_upperHalf I)) nn))

/-- The chosen half of an ordered interval is ordered. -/
theorem ordered_halve (f : FiniteRatio → FiniteRatio) {I : RatioInterval} (o : Ordered I) :
    Ordered (halve f I) :=
  halve_elim Ordered (fun _ => (midpoint_between o).left) (fun _ => (midpoint_between o).right)

/-- The chosen half of an ordered interval lies inside it. -/
theorem halve_inside (f : FiniteRatio → FiniteRatio) {I : RatioInterval} (o : Ordered I) :
    Inside (halve f I) I :=
  halve_elim (fun J => Inside J I)
    (fun _ => And.intro (FiniteRatio.le_refl _) (midpoint_between o).right)
    (fun _ => And.intro (midpoint_between o).left (FiniteRatio.le_refl _))

/-- The sign change is kept by the chosen half. -/
theorem rises_halve {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : Rises f I) :
    Rises f (halve f I) :=
  halve_elim (Rises f) (fun g => And.intro h.left g) (fun g => And.intro g.left h.right)

/-! ### Overlap of intervals with a sign change -/

/-- On the points of `K`, `f` preserves and reflects the order. In particular it is strictly
increasing there and depends only on the value of a ratio. -/
def StrictlyIncreasing (f : FiniteRatio → FiniteRatio) (K : RatioInterval) : Prop :=
  ∀ x y, Mem x K → Mem y K → Iff (Le x y) (Le (f x) (f y))

/-- On the points of `K`, `f` reverses the order and reflects the reversed order. -/
def StrictlyDecreasing (f : FiniteRatio → FiniteRatio) (K : RatioInterval) : Prop :=
  ∀ x y, Mem x K → Mem y K → Iff (Le x y) (Le (f y) (f x))

/-- The negative of a decreasing function is increasing. -/
theorem strictlyIncreasing_neg {f : FiniteRatio → FiniteRatio} {K : RatioInterval}
    (h : StrictlyDecreasing f K) : StrictlyIncreasing (fun x => (f x).neg) K :=
  fun x y hx hy => Iff.intro (fun l => FiniteRatio.neg_le_neg ((h x y hx hy).mp l))
    (fun l => (h x y hx hy).mpr (FiniteRatio.le_of_neg_le_neg l))

/-- A function and its negative change sign across the same intervals. -/
theorem signChange_neg {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : SignChange f I) : SignChange (fun x => (f x).neg) I :=
  h.elim
    (fun r => Or.inr (And.intro (FiniteRatio.neg_nonneg r.left) (FiniteRatio.neg_nonpos r.right)))
    (fun r => Or.inl (And.intro (FiniteRatio.neg_nonpos r.left) (FiniteRatio.neg_nonneg r.right)))

/-- If the negative of a function rises through zero across an interval, the function changes sign
across it. -/
theorem signChange_of_neg {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : Rises (fun x => (f x).neg) I) : SignChange f I :=
  have z := FiniteRatio.equivalent_symm FiniteRatio.neg_zero
  Or.inr (And.intro
    (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (FiniteRatio.equivalent_refl _) z h.left))
    (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr z (FiniteRatio.equivalent_refl _) h.right)))

/-- Across an ordered interval, a strictly increasing function that changes sign rises. -/
theorem rises_of_signChange {f : FiniteRatio → FiniteRatio} {I K : RatioInterval}
    (inc : StrictlyIncreasing f K) (o : Ordered I) (i : Inside I K) (h : SignChange f I) :
    Rises f I :=
  h.elim (fun r => r) (fun r =>
    have l := (inc I.lower I.upper (mem_of_inside o i (mem_lower I))
      (mem_of_inside o i (mem_upper I))).mp o
    And.intro (FiniteRatio.le_trans l r.right) (FiniteRatio.le_trans r.left l))

/-- Two ordered intervals inside `K` across which a strictly increasing function changes sign
overlap. -/
theorem overlap_of_strictlyIncreasing {f : FiniteRatio → FiniteRatio} {I J K : RatioInterval}
    (inc : StrictlyIncreasing f K) (oI : Ordered I) (oJ : Ordered J) (iI : Inside I K)
    (iJ : Inside J K) (hI : SignChange f I) (hJ : SignChange f J) : Overlap I J :=
  have rI := rises_of_signChange inc oI iI hI
  have rJ := rises_of_signChange inc oJ iJ hJ
  And.intro
    ((inc _ _ (mem_of_inside oI iI (mem_lower I)) (mem_of_inside oJ iJ (mem_upper J))).mpr
      (FiniteRatio.le_trans rI.left rJ.right))
    ((inc _ _ (mem_of_inside oJ iJ (mem_lower J)) (mem_of_inside oI iI (mem_upper I))).mpr
      (FiniteRatio.le_trans rJ.left rI.right))

/-- Two ordered intervals inside `K` across which a strictly monotone function changes sign
overlap. -/
theorem overlap_of_strictlyMonotone {f : FiniteRatio → FiniteRatio} {I J K : RatioInterval}
    (mono : Or (StrictlyIncreasing f K) (StrictlyDecreasing f K)) (oI : Ordered I)
    (oJ : Ordered J) (iI : Inside I K) (iJ : Inside J K) (hI : SignChange f I)
    (hJ : SignChange f J) : Overlap I J :=
  mono.elim (fun inc => overlap_of_strictlyIncreasing inc oI oJ iI iJ hI hJ)
    (fun dec => overlap_of_strictlyIncreasing (strictlyIncreasing_neg dec) oI oJ iI iJ
      (signChange_neg hI) (signChange_neg hJ))

/-! ### The sequence of halvings -/

namespace Sequence

/-- Start from `I` and replace the interval by its chosen half at every step. -/
def bisect (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : Nat → RatioInterval :=
  fun k => Nat.rec (motive := fun _ => RatioInterval) I (fun _ J => halve f J) k

variable {f : FiniteRatio → FiniteRatio} {I : RatioInterval}

/-- The width at level `k` is the starting width divided by `2^k`, for every function and every
pair of endpoints. -/
theorem width_bisect (f : FiniteRatio → FiniteRatio) (I : RatioInterval) (k : Nat) :
    Equivalent (bisect f I k).width (I.width.mul (dyadic k)) :=
  Nat.rec (motive := fun k => Equivalent (bisect f I k).width (I.width.mul (dyadic k)))
    (equivalent_symm (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
      FiniteRatio.dyadic_zero) (rationalRingLaws.mul_one I.width)))
    (fun k ih => equivalent_trans (width_halve f (bisect f I k))
      (equivalent_trans (FiniteRatio.half_congr ih)
        (equivalent_trans (rationalRingLaws.mul_assoc I.width (dyadic k) h2)
          (FiniteRatio.mul_congr (equivalent_refl I.width)
            (FiniteRatio.dyadic_mul k Nat.one))))) k

/-- Bisection of an ordered interval gives ordered intervals. -/
theorem ordered_bisect (f : FiniteRatio → FiniteRatio) (o : RatioInterval.Ordered I) :
    Ordered (bisect f I) :=
  fun k => Nat.rec (motive := fun k => RatioInterval.Ordered (bisect f I k)) o
    (fun _ ih => ordered_halve f ih) k

/-- Bisection of an ordered interval gives a nested sequence. -/
theorem nested_bisect (f : FiniteRatio → FiniteRatio) (o : RatioInterval.Ordered I) :
    Nested (bisect f I) :=
  nested_of_step (fun k => halve_inside f (ordered_bisect f o k))

/-- Every interval of the bisection lies inside the starting interval. -/
theorem bisect_inside (f : FiniteRatio → FiniteRatio) (o : RatioInterval.Ordered I) (k : Nat) :
    Inside (bisect f I k) I := nested_bisect f o Nat.zero k (Nat.zero_le k)

/-- If `f` is at most zero at the lower endpoint and at least zero at the upper one, this holds
for every interval of the bisection. -/
theorem rises_bisect (h : Rises f I) (k : Nat) : Rises f (bisect f I k) :=
  Nat.rec (motive := fun k => Rises f (bisect f I k)) h (fun _ ih => rises_halve ih) k

/-- An interval of width at most `2^s`, bisected and read from level `s` on, gives an ordered
nested sequence of width at most `2^-k` at level `k`. -/
theorem isDyadic_bisect (f : FiniteRatio → FiniteRatio) (o : RatioInterval.Ordered I) {s : Nat}
    (h : Le I.width (twoPow s)) : IsDyadic (sample (shift s) (bisect f I)) :=
  IsDyadic.mk (ordered_sample (ordered_bisect f o) _)
    (nested_sample (nested_bisect f o) (shift_monotone s))
    (fun k =>
      have w := width_bisect f I (k.add s)
      have nn : Le zero (I.width.mul (dyadic (k.add s))) :=
        FiniteRatio.mul_nonneg (FiniteRatio.sub_nonneg_iff.mpr o) (FiniteRatio.dyadic_pos _).left
      FiniteRatio.le_congr
        (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr w)
          (FiniteRatio.abs_of_nonneg nn))) (FiniteRatio.twoPow_mul_dyadic s k)
        (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.dyadic_pos _).left h))

/-- The absolute numerator of the starting width is a sufficient level shift. -/
theorem isDyadic_bisect_widthLevel (f : FiniteRatio → FiniteRatio)
    (o : RatioInterval.Ordered I) :
    IsDyadic (sample (shift I.width.num.natAbs) (bisect f I)) :=
  isDyadic_bisect f o (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
    (FiniteRatio.abs_le_twoPow I.width))

end Sequence

end Omega.RatioInterval
