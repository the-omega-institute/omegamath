/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.QuadraticRoots

/-!
Omega original.

The two zeros of `x² - t x + d` as sequences of rational intervals, for every pair `t`, `d` of
exact ratios with nonnegative discriminant. The starting intervals are given by a formula, so no
search and no square root is needed. The sequences separate from a computed level on exactly when
the discriminant is not zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Quadratic

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one min max dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open Sequence (bisect IsDyadic sample shift)

/-! ### Bisecting a pair of enclosures -/

section

variable {t d : FiniteRatio} {S U : RatioInterval} (h : Pair t d S U)
include h

/-- Bisecting both enclosures, each to any level, gives a pair of enclosures again. -/
theorem Pair.bisect (k m : Nat) : Pair t d
    (Sequence.bisect (fun x => (value t d x).neg) S k) (Sequence.bisect (value t d) U m) :=
  have i := Sequence.bisect_inside (fun x => (value t d x).neg) h.orderedLower k
  have j := Sequence.bisect_inside (value t d) h.orderedUpper m
  Pair.mk (Sequence.ordered_bisect _ h.orderedLower k) (Sequence.ordered_bisect _ h.orderedUpper m)
    (FiniteRatio.le_trans (FiniteRatio.add_le_add i.right i.right) h.below)
    (FiniteRatio.le_trans h.above (FiniteRatio.add_le_add j.left j.left))
    (Sequence.rises_bisect h.falls k) (Sequence.rises_bisect h.rises m)

omit h in
private theorem le_of_square_le {a g : FiniteRatio} (ha : Le zero a)
    (l : Le (g.mul g) (a.mul a)) : Le g a :=
  (FiniteRatio.lt_or_le a g).elim (fun s =>
    have pos : Lt zero g := FiniteRatio.lt_of_le_of_lt ha s
    False.elim (lt_iff_not_le.mp (FiniteRatio.mul_lt_mul_of_pos_left pos s)
      (FiniteRatio.le_trans l (FiniteRatio.mul_le_mul_of_nonneg_right ha s.left)))) (fun s => s)

/-- If `g² ≤ t² - 4 d` with `g ≥ 0` and the two widths have a sum below `g`, the enclosures are
apart. -/
theorem Pair.separated {g : FiniteRatio} (sq : Le (g.mul g) (discriminant t d))
    (w : Lt (S.width.add U.width) g) : Lt S.upper U.lower :=
  (FiniteRatio.lt_or_le S.upper U.lower).elim (fun l => l) (fun l =>
    have lowS := FiniteRatio.le_trans (FiniteRatio.add_le_add h.orderedLower h.orderedLower)
      h.below
    have highU := FiniteRatio.le_trans h.above
      (FiniteRatio.add_le_add h.orderedUpper h.orderedUpper)
    have vS : Le zero (value t d S.lower) := FiniteRatio.le_of_neg_le_neg
      (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm FiniteRatio.neg_zero)
        h.falls.left)
    have a : Le g ((U.upper.add U.upper).sub t) := le_of_square_le
      (FiniteRatio.sub_nonneg_iff.mpr highU)
      (FiniteRatio.le_trans sq (discriminant_le_square h.rises.right))
    have b : Le g (t.sub (S.lower.add S.lower)) := le_of_square_le
      (FiniteRatio.sub_nonneg_iff.mpr lowS)
      (FiniteRatio.le_trans sq (FiniteRatio.le_congr (equivalent_refl _)
        (prove rationalRing rationalRingLaws
          (.cons t (.cons S.lower (Variables.nil rationalRing)))
          (.mul (.sub (.add e1 e1) e0) (.sub (.add e1 e1) e0))
          (.mul (.sub e0 (.add e1 e1)) (.sub e0 (.add e1 e1))) rfl)
        (discriminant_le_square vS)))
    have gaps := FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.add_le_add l l)
    let W := S.width.add U.width
    have total : Le (g.add g) (W.add W) := FiniteRatio.le_congr
      (rationalRingLaws.add_zero _)
      (prove rationalRing rationalRingLaws
        (.cons t (.cons S.lower (.cons S.upper (.cons U.lower (.cons U.upper
          (Variables.nil rationalRing))))))
        (.add (.add (.sub (.add e4 e4) e0) (.sub e0 (.add e1 e1)))
          (.sub (.add e2 e2) (.add e3 e3)))
        (.add (.add (.sub e2 e1) (.sub e4 e3)) (.add (.sub e2 e1) (.sub e4 e3))) rfl)
      (FiniteRatio.add_le_add (FiniteRatio.add_le_add a b) gaps)
    False.elim (lt_iff_not_le.mp (FiniteRatio.add_lt_add_of_lt_of_le w w.left) total))

end

/-- The least of `1` and the discriminant. Its square is at most the discriminant. -/
def rootGap (t d : FiniteRatio) : FiniteRatio := FiniteRatio.min one (discriminant t d)

private theorem rootGap_square {t d : FiniteRatio} (h : Le zero (discriminant t d)) :
    Le ((rootGap t d).mul (rootGap t d)) (discriminant t d) :=
  FiniteRatio.le_trans (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_one _)
    (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_min FiniteRatio.zero_le_one h)
      (FiniteRatio.min_le_left _ _))) (FiniteRatio.min_le_right _ _)

/-- A level that suffices for separation, in general not the least one: one more than the least `s`
for which the total starting width `W` is at most `2^s` times the gap. -/
def separationLevel (t d W : FiniteRatio) : Nat :=
  Nat.one.add (FiniteRatio.leastExponent (W.mul (rootGap t d).inv))

private theorem small_at_level {g W : FiniteRatio} (hg : Lt zero g) :
    Lt (W.mul (dyadic (Nat.one.add (FiniteRatio.leastExponent (W.mul g.inv))))) g :=
  let q := W.mul g.inv
  let s := FiniteRatio.leastExponent q
  let δ := dyadic (Nat.one.add s)
  have a : Le (q.mul δ) (dyadic Nat.one) := FiniteRatio.le_congr (equivalent_refl _)
    (FiniteRatio.twoPow_mul_dyadic s Nat.one)
    (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.dyadic_pos _).left
      (FiniteRatio.le_twoPow_leastExponent q))
  have half : Lt (dyadic Nat.one) one := lt_iff_not_le.mpr (fun l =>
    Nat.not_le_of_lt (Nat.le_refl Nat.one) (FiniteRatio.dyadic_le_iff.mp l))
  FiniteRatio.lt_congr
    (equivalent_trans (prove rationalRing rationalRingLaws
        (.cons g (.cons q (.cons δ (Variables.nil rationalRing))))
        (.mul e0 (.mul e1 e2)) (.mul (.mul e1 e0) e2) rfl)
      (FiniteRatio.mul_congr (FiniteRatio.inv_mul_cancel_right (FiniteRatio.ne_zero_of_pos hg) W)
        (equivalent_refl δ)))
    (rationalRingLaws.mul_one g)
    (FiniteRatio.mul_lt_mul_of_pos_left hg (FiniteRatio.lt_of_le_of_lt a half))

/-- The bisected enclosures of a pair are apart at all levels from the separation level on exactly
when the discriminant is not zero. The two levels may differ. -/
theorem Pair.separated_iff {t d : FiniteRatio} {S U : RatioInterval} (h : Pair t d S U) :
    let N := separationLevel t d (S.width.add U.width)
    Iff (Not (Equivalent (discriminant t d) zero)) (∀ k m, Nat.le N k → Nat.le N m →
      Lt (Sequence.bisect (fun x => (value t d x).neg) S k).upper
        (Sequence.bisect (value t d) U m).lower) :=
  let W := S.width.add U.width
  let N := separationLevel t d W
  have nn := discriminant_nonneg_of_signChange (Or.inl h.rises)
  Iff.intro (fun ne k m hk hm =>
    have pos : Lt zero (discriminant t d) := (FiniteRatio.equivalent_or_lt_of_le nn).elim
      (fun e => False.elim (ne (equivalent_symm e))) (fun g => g)
    have gap : Lt zero (rootGap t d) :=
      FiniteRatio.min_elim (Lt zero) FiniteRatio.zero_lt_one pos
    have b := h.bisect N N
    have wS := Sequence.width_bisect (fun x => (value t d x).neg) S N
    have wU := Sequence.width_bisect (value t d) U N
    have small := FiniteRatio.lt_congr
      (equivalent_trans (rationalRingLaws.add_mul S.width U.width (dyadic N))
        (FiniteRatio.add_congr (equivalent_symm wS) (equivalent_symm wU))) (equivalent_refl _)
      (small_at_level gap)
    have l := b.separated (rootGap_square nn) small
    FiniteRatio.lt_of_le_of_lt
      (Sequence.nested_bisect (fun x => (value t d x).neg) h.orderedLower N k hk).right
      (FiniteRatio.lt_of_lt_of_le l
        (Sequence.nested_bisect (value t d) h.orderedUpper N m hm).left))
    (fun g e => FiniteRatio.ne_zero_of_pos ((h.bisect N N).discriminant_pos
      (g N N (Nat.le_refl N) (Nat.le_refl N))) e)

/-! ### Starting intervals for every nonnegative discriminant -/

/-- The interval from `t/2` to `(t + 1 + D)/2`, where `D` is the discriminant. -/
def upperStart (t d : FiniteRatio) : RatioInterval :=
  ⟨t.half, (t.add (one.add (discriminant t d))).half⟩

/-- The interval from `(t - 1 - D)/2` to `t/2`, where `D` is the discriminant. -/
def lowerStart (t d : FiniteRatio) : RatioInterval :=
  ⟨(t.sub (one.add (discriminant t d))).half, t.half⟩

private theorem nonneg_of_four {x : FiniteRatio} (h : Le zero ((x.add x).add (x.add x))) :
    Le zero x :=
  (FiniteRatio.lt_or_le x zero).elim (fun l =>
    have two := FiniteRatio.lt_congr (equivalent_refl _) (rationalRingLaws.add_zero zero)
      (FiniteRatio.add_lt_add_of_lt_of_le l l.left)
    False.elim (lt_iff_not_le.mp (FiniteRatio.lt_congr (equivalent_refl _)
      (rationalRingLaws.add_zero zero) (FiniteRatio.add_lt_add_of_lt_of_le two two.left)) h))
    (fun g => g)

/-- The value is at least zero where `(2 x - t)²` is at least the discriminant. -/
theorem value_nonneg_of_le_square {t d x : FiniteRatio}
    (h : Le (discriminant t d) (((x.add x).sub t).mul ((x.add x).sub t))) :
    Le zero (value t d x) :=
  nonneg_of_four (FiniteRatio.le_congr (equivalent_refl zero)
    (equivalent_symm (four_value t d x)) (FiniteRatio.sub_nonneg_iff.mpr h))

/-- The value is at most zero where `(2 x - t)²` is at most the discriminant. -/
theorem value_nonpos_of_square_le {t d x : FiniteRatio}
    (h : Le (((x.add x).sub t).mul ((x.add x).sub t)) (discriminant t d)) :
    Le (value t d x) zero :=
  let v := value t d x
  FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_symm FiniteRatio.neg_zero)
    (equivalent_refl _) (nonneg_of_four (FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_trans (equivalent_symm (FiniteRatio.neg_sub _ _))
        (equivalent_trans (FiniteRatio.neg_congr (equivalent_symm (four_value t d x)))
          (prove rationalRing rationalRingLaws (.cons v (Variables.nil rationalRing))
            (.neg (.add (.add e0 e0) (.add e0 e0)))
            (.add (.add (.neg e0) (.neg e0)) (.add (.neg e0) (.neg e0))) rfl)))
      (FiniteRatio.sub_nonneg_iff.mpr h))))

private theorem half_le_half {x y : FiniteRatio} (h : Le x y) : Le x.half y.half :=
  FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.half_pos FiniteRatio.zero_lt_one).left h

/-- For a nonnegative discriminant the two starting intervals enclose the two zeros. -/
theorem pair_start {t d : FiniteRatio} (h : Le zero (discriminant t d)) :
    Pair t d (lowerStart t d) (upperStart t d) :=
  let D := discriminant t d
  let r := one.add D
  have hr : Le zero r := FiniteRatio.le_trans h (FiniteRatio.le_congr
    (rationalRingLaws.zero_add D) (equivalent_refl _)
    (FiniteRatio.add_le_add_right FiniteRatio.zero_le_one D))
  have twice := FiniteRatio.half_add_half t
  have square : Le D (r.mul r) := FiniteRatio.le_congr (rationalRingLaws.add_zero D)
    (prove rationalRing rationalRingLaws (.cons D (Variables.nil rationalRing))
      (.add e0 (.add (.add .one e0) (.mul e0 e0))) (.mul (.add .one e0) (.add .one e0)) rfl)
    (FiniteRatio.add_le_add_left (FiniteRatio.le_trans hr (FiniteRatio.le_congr
      (rationalRingLaws.add_zero r) (equivalent_refl _)
      (FiniteRatio.add_le_add_left (FiniteRatio.mul_nonneg h h) r))) D)
  have centre : Le (value t d t.half) zero := value_nonpos_of_square_le
    (have z : Equivalent ((t.half.add t.half).sub t) zero :=
      equivalent_trans (FiniteRatio.add_congr twice (equivalent_refl _)) (FiniteRatio.sub_self t)
    FiniteRatio.le_congr (equivalent_symm (FiniteRatio.mul_eq_zero_iff.mpr (Or.inl z)))
      (equivalent_refl _) h)
  have high : Le zero (value t d (t.add r).half) := value_nonneg_of_le_square
    (have z : Equivalent (((t.add r).half.add (t.add r).half).sub t) r :=
      equivalent_trans (FiniteRatio.add_congr (FiniteRatio.half_add_half _) (equivalent_refl _))
        (FiniteRatio.add_sub_cancel_left t r)
    FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm (FiniteRatio.mul_congr z z)) square)
  have low : Le zero (value t d (t.sub r).half) := value_nonneg_of_le_square
    (have z : Equivalent (((t.sub r).half.add (t.sub r).half).sub t) r.neg :=
      equivalent_trans (FiniteRatio.add_congr (FiniteRatio.half_add_half _) (equivalent_refl _))
        (FiniteRatio.add_sub_cancel_left t r.neg)
    FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm (equivalent_trans
      (FiniteRatio.mul_congr z z) (prove rationalRing rationalRingLaws
        (.cons r (Variables.nil rationalRing)) (.mul (.neg e0) (.neg e0)) (.mul e0 e0) rfl)))
      square)
  Pair.mk
    (half_le_half (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero t)
      (FiniteRatio.add_le_add_left (FiniteRatio.neg_nonpos hr) t)))
    (half_le_half (FiniteRatio.le_congr (rationalRingLaws.add_zero t) (equivalent_refl _)
      (FiniteRatio.add_le_add_left hr t)))
    (FiniteRatio.le_of_equivalent twice) (FiniteRatio.ge_of_equivalent twice)
    (And.intro (FiniteRatio.neg_nonpos low) (FiniteRatio.neg_nonneg centre))
    (And.intro centre high)

/-- The discriminant is nonnegative exactly when `x² - t x + d` changes sign across some rational
interval. -/
theorem discriminant_nonneg_iff {t d : FiniteRatio} :
    Iff (Le zero (discriminant t d)) (Exists (SignChange (value t d))) :=
  Iff.intro (fun h => Exists.intro (upperStart t d) (Or.inl (pair_start h).rises))
    (fun h => h.elim (fun _ g => discriminant_nonneg_of_signChange g))

/-- The bisection from the interval at and above `t/2`. -/
def upperRoot (t d : FiniteRatio) : Nat → RatioInterval :=
  Sequence.bisect (value t d) (upperStart t d)

/-- The bisection from the interval at and below `t/2`. -/
def lowerRoot (t d : FiniteRatio) : Nat → RatioInterval :=
  Sequence.bisect (fun x => (value t d x).neg) (lowerStart t d)

/-- At every pair of levels the two sequences enclose the two zeros. -/
theorem pair_roots {t d : FiniteRatio} (h : Le zero (discriminant t d)) (k m : Nat) :
    Pair t d (lowerRoot t d k) (upperRoot t d m) := (pair_start h).bisect k m

/-- Both sequences have width `(1 + D)/2^(k+1)` at level `k`, where `D` is the discriminant. -/
theorem width_roots (t d : FiniteRatio) (k : Nat) :
    let w := (one.add (discriminant t d)).half.mul (dyadic k)
    And (Equivalent (lowerRoot t d k).width w) (Equivalent (upperRoot t d k).width w) :=
  let r := one.add (discriminant t d)
  let c : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
  let vars : Variables FiniteRatio := .cons t (.cons r (.cons c (Variables.nil rationalRing)))
  And.intro
    (equivalent_trans (Sequence.width_bisect _ (lowerStart t d) k) (FiniteRatio.mul_congr
      (prove rationalRing rationalRingLaws vars
        (.sub (.mul e0 e2) (.mul (.sub e0 e1) e2)) (.mul e1 e2) rfl) (equivalent_refl _)))
    (equivalent_trans (Sequence.width_bisect _ (upperStart t d) k) (FiniteRatio.mul_congr
      (prove rationalRing rationalRingLaws vars
        (.sub (.mul (.add e0 e1) e2) (.mul e0 e2)) (.mul e1 e2) rfl) (equivalent_refl _)))

/-- Two ordered intervals at or above `t/2` across which `x² - t x + d` changes sign overlap.
Zero slope at `t/2` is allowed. -/
theorem overlap_above {t d : FiniteRatio} {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    (aI : Le t (I.lower.add I.lower)) (aJ : Le t (J.lower.add J.lower))
    (hI : SignChange (value t d) I) (hJ : SignChange (value t d) J) : Overlap I J :=
  let K : RatioInterval := ⟨FiniteRatio.min I.lower J.lower, FiniteRatio.max I.upper J.upper⟩
  have iI : Inside I K :=
    And.intro (FiniteRatio.min_le_left _ _) (FiniteRatio.le_max_left _ _)
  have iJ : Inside J K :=
    And.intro (FiniteRatio.min_le_right _ _) (FiniteRatio.le_max_right _ _)
  overlap_of_strictlyIncreasing (K := K) (strictlyIncreasing_value t d
    (FiniteRatio.le_trans iI.left (FiniteRatio.le_trans oI iI.right))
    (FiniteRatio.min_elim (fun x => Le t (x.add x)) aI aJ)) oI oJ iI iJ hI hJ

/-- Replacing `x` by `-x` and `t` by `-t` changes nothing. -/
theorem value_neg (t d x : FiniteRatio) : Equivalent (value t.neg d x.neg) (value t d x) :=
  equivalent_trans (value_eq t.neg d x.neg) (equivalent_trans
    (prove rationalRing rationalRingLaws
      (.cons t (.cons d (.cons x (Variables.nil rationalRing))))
      (.add (.sub (.mul (.neg e2) (.neg e2)) (.mul (.neg e0) (.neg e2))) e1)
      (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1) rfl)
    (equivalent_symm (value_eq t d x)))

/-- Two ordered intervals at or below `t/2` across which `x² - t x + d` changes sign overlap.
Zero slope at `t/2` is allowed. -/
theorem overlap_below {t d : FiniteRatio} {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    (bI : Le (I.upper.add I.upper) t) (bJ : Le (J.upper.add J.upper) t)
    (hI : SignChange (value t d) I) (hJ : SignChange (value t d) J) : Overlap I J :=
  have flip : ∀ {T : RatioInterval}, SignChange (value t d) T →
      SignChange (value t.neg d) (neg T) := fun {T} g =>
    have l := equivalent_symm (value_neg t d T.lower)
    have u := equivalent_symm (value_neg t d T.upper)
    have z := equivalent_refl zero
    g.elim
      (fun r => Or.inr (And.intro (FiniteRatio.le_congr z u r.right)
        (FiniteRatio.le_congr l z r.left)))
      (fun r => Or.inl (And.intro (FiniteRatio.le_congr u z r.right)
        (FiniteRatio.le_congr z l r.left)))
  have side : ∀ {x : FiniteRatio}, Le (x.add x) t → Le t.neg (x.neg.add x.neg) := fun {x} g =>
    FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.neg_add x x)
      (FiniteRatio.neg_le_neg g)
  overlap_neg_iff.mp (overlap_above ((ordered_neg_iff I).mpr oI) ((ordered_neg_iff J).mpr oJ)
    (side bI) (side bJ) (flip hI) (flip hJ))

end Omega.RatioInterval.Quadratic
