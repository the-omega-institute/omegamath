/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Indefinite
public import OmegaMath.Calculus.Integral.Stream.Linear

/-!
Omega original.

Integrals of a stream extension `F` on `D` between endpoints that are themselves given by interval
sequences. The integral from `x` to `y` is the difference of the values of the indefinite integral.
Endpoints outside `D` are first moved to the nearest point of `D`, so the integral is defined for
every two sequences and `F` counts as zero outside `D`. If the endpoints of `D` are in order and the
given sequences are ordered and nested with widths at most `2 ^ -k`, the result has widths at most
`2 ^ -k`, respects overlap of the endpoints and is additive for three endpoints in any order. It
agrees with the integral between rational endpoints `a ≤ b` in `D`. A primitive of `F` on `D` gives
its value, as the difference between the endpoints after they have been moved into `D`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_symm)
open RatioInterval (Same Inside Ordered point inside_trans inside_refl inside_of_same)
open RatioInterval (same_refl same_symm same_trans)
open RatioInterval.Sequence (Convergent IsDyadic const sample shift)
open RatioInterval.Sequence (overlap_mono left_inside right_inside)

variable {D : RatioInterval}

/-! ### Differences of intervals -/

/-- The negative of `I - J` is `J - I`. -/
theorem neg_difference (I J : RatioInterval) : Same (I.add J.neg).neg (J.add I.neg) :=
  And.intro (FiniteRatio.neg_sub I.upper J.lower) (FiniteRatio.neg_sub I.lower J.upper)

/-- For an ordered interval `J` the difference `K - I` lies inside `(J - I) + (K - J)`. -/
theorem difference_inside_chain (I : RatioInterval) {J : RatioInterval} (K : RatioInterval)
    (o : Ordered J) : Inside (K.add I.neg) ((J.add I.neg).add (K.add J.neg)) :=
  let b := J.lower
  have hb : Inside (point b) J := left_inside o
  have split (i k : FiniteRatio) : Equivalent (k.add i.neg) ((b.add i.neg).add (k.add b.neg)) :=
    prove rationalRing rationalRingLaws (.cons i (.cons k (.cons b (Variables.nil rationalRing))))
      (.sub e1 e0) (.add (.sub e2 e0) (.sub e1 e2)) rfl
  have cut : Same (K.add I.neg) (((point b).add I.neg).add (K.add (point b).neg)) :=
    And.intro (split I.upper K.lower) (split I.lower K.upper)
  inside_trans (inside_of_same cut)
    (RatioInterval.inside_add (RatioInterval.inside_add hb (inside_refl _))
      (RatioInterval.inside_add (inside_refl _) (RatioInterval.inside_neg_iff.mpr hb)))

/-- The smallest interval that contains the intervals `I` and `J`. -/
def span (I J : RatioInterval) : RatioInterval :=
  ⟨FiniteRatio.min I.lower J.lower, FiniteRatio.max I.upper J.upper⟩

/-- The span contains both intervals, and lies inside every interval that contains both. -/
theorem span_inside_iff {I J K : RatioInterval} :
    Iff (Inside (span I J) K) (And (Inside I K) (Inside J K)) :=
  Iff.intro
    (fun h => And.intro
      (And.intro (FiniteRatio.le_trans h.left (FiniteRatio.min_le_left _ _))
        (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) h.right))
      (And.intro (FiniteRatio.le_trans h.left (FiniteRatio.min_le_right _ _))
        (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) h.right)))
    (fun h => And.intro (FiniteRatio.le_min h.left.left h.right.left)
      (FiniteRatio.max_le h.left.right h.right.right))

/-- The span of an ordered interval with any other interval is ordered. -/
theorem ordered_span {I : RatioInterval} (J : RatioInterval) (o : Ordered I) :
    Ordered (span I J) :=
  FiniteRatio.le_trans (FiniteRatio.min_le_left _ _)
    (FiniteRatio.le_trans o (FiniteRatio.le_max_left _ _))

namespace StreamExtension

/-! ### Differences of the indefinite integral -/

/-- The mean value property. For ordered intervals `I` and `J` inside `D` the difference of the
values of the indefinite integral at `J` and `I` overlaps `(J - I) F(H)` at every level, where `H`
is the smallest interval that contains `I` and `J`. -/
theorem overlap_indefinite_difference (F : StreamExtension D) (n : Nat) {I J : RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (hI : Inside I D) (hJ : Inside J D) :
    RatioInterval.Overlap
      (((F.indefinite.map n).toFun J).add ((F.indefinite.map n).toFun I).neg)
      ((J.add I.neg).mul ((F.map n).toFun (span I J))) :=
  let p := I.lower
  let q := J.lower
  let H := span I J
  have hp : Inside (point p) I := left_inside oI
  have hq : Inside (point q) J := left_inside oJ
  have whole : Inside H D := span_inside_iff.mpr (And.intro hI hJ)
  have parts := (span_inside_iff (I := I) (J := J)).mp (inside_refl H)
  have pH : Inside (point p) H := inside_trans hp parts.left
  have qH : Inside (point q) H := inside_trans hq parts.right
  have values : Inside ((F.indefinite.value q n).add (F.indefinite.value p n).neg)
      (((F.indefinite.map n).toFun J).add ((F.indefinite.map n).toFun I).neg) :=
    RatioInterval.inside_add
      ((F.indefinite.map n).inside _ _ (RatioInterval.ordered_point q) hq hJ)
      (RatioInterval.inside_neg_iff.mpr
        ((F.indefinite.map n).inside _ _ (RatioInterval.ordered_point p) hp hI))
  have step : Inside (point (q.sub p)) (J.add I.neg) :=
    RatioInterval.inside_add (J := point p.neg) hq (RatioInterval.inside_neg_iff.mpr hp)
  (FiniteRatio.le_total p q).elim
    (fun l =>
      have i : Inside ⟨p, q⟩ H := And.intro pH.left qH.right
      overlap_mono (F.primitive_indefinite p q l (inside_trans i whole) n) values
        (RatioInterval.mul_inside (RatioInterval.ordered_point _)
          ((F.map n).ordered _ l (inside_trans i whole)) step
          ((F.map n).inside _ _ l i whole)))
    (fun l =>
      have i : Inside ⟨q, p⟩ H := And.intro qH.left pH.right
      have turn : Same (RatioInterval.neg (point (p.sub q))) (point (q.sub p)) :=
        And.intro (FiniteRatio.neg_sub p q) (FiniteRatio.neg_sub p q)
      overlap_mono (RatioInterval.overlap_congr (neg_difference _ _)
          (same_trans (same_symm (RatioInterval.neg_mul _ _))
            (RatioInterval.mul_congr turn (same_refl _)))
          (RatioInterval.overlap_neg_iff.mpr
            (F.primitive_indefinite q p l (inside_trans i whole) n))) values
        (RatioInterval.mul_inside (RatioInterval.ordered_point _)
          ((F.map n).ordered _ l (inside_trans i whole)) step
          ((F.map n).inside _ _ l i whole)))

/-- The derivative of the indefinite integral of `F` is `F`, with the rate of `F`. For rational `x`
and `y` in `D` with `|x - y| ≤ precision ε`, from `stage ε` on, the difference of the values at `y`
and `x` overlaps `y - x` times an interval of width at most `ε` that contains the values of `F` at
`x` and at `y`. -/
theorem derivative_indefinite (F : StreamExtension D) {ε x y : FiniteRatio} (hε : Lt zero ε)
    (hx : Inside (point x) D) (hy : Inside (point y) D) (d : Le (x.sub y).abs (F.precision ε))
    {n : Nat} (hn : Nat.le (F.stage ε) n) :
    let K := (F.map n).toFun (span (point x) (point y))
    And (And (Le K.width ε) (And (Inside (F.value x n) K) (Inside (F.value y n) K)))
      (RatioInterval.Overlap ((F.indefinite.value y n).add (F.indefinite.value x n).neg)
        ((point (y.sub x)).mul K)) :=
  let H := span (point x) (point y)
  have ox := RatioInterval.ordered_point x
  have oy := RatioInterval.ordered_point y
  have whole : Inside H D := span_inside_iff.mpr (And.intro hx hy)
  have parts := (span_inside_iff (I := point x) (J := point y)).mp (inside_refl H)
  have short : Le H.width (F.precision ε) :=
    FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.max_le
      (FiniteRatio.min_elim (fun t => Le x (t.add (F.precision ε)))
        (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (FiniteRatio.sub_self x)) (F.precision_pos ε hε).left))
        (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) d)))
      (FiniteRatio.min_elim (fun t => Le y (t.add (F.precision ε)))
        (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_comm y x)) d)))
        (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (FiniteRatio.sub_self y)) (F.precision_pos ε hε).left))))
  And.intro
    (And.intro (F.narrow ε H n hε (ordered_span _ ox) whole short hn)
      (And.intro ((F.map n).inside _ _ ox parts.left whole)
        ((F.map n).inside _ _ oy parts.right whole)))
    (F.overlap_indefinite_difference n ox oy hx hy)

/-- If the values of `F` and `G` overlap at the rational points of `D`, so do the values of their
indefinite integrals. -/
theorem overlap_indefinite_of_value (F G : StreamExtension D)
    (h : ∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p))
    {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap (F.indefinite.value x) (G.indefinite.value x) :=
  have i : Inside ⟨D.lower, x⟩ D := And.intro (FiniteRatio.le_refl _) hx.right
  have cF := F.convergent_enclosure hx.left i
  have cG := G.convergent_enclosure hx.left i
  have nF := F.indefinite.nested_value hx
  RatioInterval.Sequence.overlap_trans_of_convergent nF cF (G.indefinite.nested_value hx)
    (RatioInterval.Sequence.overlap_symm (F.overlap_indefinite hx))
    (RatioInterval.Sequence.overlap_trans_of_convergent cF.nested cG
      (G.indefinite.nested_value hx)
      (fun n => F.overlap_enclosure G hx.left i i (fun p hp => h p (inside_trans hp i)) n n)
      (G.overlap_indefinite hx))

/-- Every primitive of `F` with convergent values has the same differences as the indefinite
integral, for two rational points of `D` in any order. -/
theorem overlap_indefinite_primitive (F : StreamExtension D)
    {G : FiniteRatio → Nat → RatioInterval}
    (c : ∀ x, Inside (point x) D → Convergent (G x)) (h : F.Primitive G D) {p q : FiniteRatio}
    (hp : Inside (point p) D) (hq : Inside (point q) D) : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add (F.indefinite.value q)
        (RatioInterval.Sequence.neg (F.indefinite.value p)))
      (RatioInterval.Sequence.add (G q) (RatioInterval.Sequence.neg (G p))) :=
  have up {p q : FiniteRatio} (hp : Inside (point p) D) (hq : Inside (point q) D) (l : Le p q) :
      RatioInterval.Sequence.Overlap
        (RatioInterval.Sequence.add (F.indefinite.value q)
          (RatioInterval.Sequence.neg (F.indefinite.value p)))
        (RatioInterval.Sequence.add (G q) (RatioInterval.Sequence.neg (G p))) :=
    have i : Inside ⟨p, q⟩ D := And.intro hp.left hq.right
    RatioInterval.Sequence.overlap_trans_of_convergent
      ((F.indefinite.convergent_value hq).add (F.indefinite.convergent_value hp).neg).nested
      (F.convergent_enclosure l i) ((c q hq).add (c p hp).neg).nested
      (RatioInterval.Sequence.overlap_symm (F.overlap_enclosure_indefinite l i))
      ((F.primitive_iff (inside_refl D) c).mp h p q l i)
  (FiniteRatio.le_total p q).elim (up hp hq)
    (fun l n => RatioInterval.overlap_congr (neg_difference _ _) (neg_difference _ _)
      (RatioInterval.overlap_neg_iff.mpr (up hq hp l n)))

/-! ### The integral between interval sequences -/

/-- The enclosures of the integral of `F` from `x` to `y`, where both endpoints are given by
interval sequences: the difference of the values of the indefinite integral. Endpoints outside `D`
are moved to the nearest point of `D`. -/
def between (F : StreamExtension D) (x y : Nat → RatioInterval) : Nat → RatioInterval :=
  RatioInterval.Sequence.add (F.indefinite.along (clamped D y))
    (RatioInterval.Sequence.neg (F.indefinite.along (clamped D x)))

/-- The levels at which the enclosures between two sequences with widths at most `2 ^ -k` have width
at most `2 ^ -k` themselves: the levels of the indefinite integral for `2 ^ -(k + 1)`. They do not
depend on the two sequences. For the function `2 x` on `[0, 1]` the levels at `k = 0, 1, 10` are
`4, 5, 14`. -/
def betweenLevel (F : StreamExtension D) (k : Nat) : Nat := F.indefinite.evalLevel k.succ

/-- The integral of `F` from `x` to `y`, where both endpoints are given by interval sequences. It is
read at computed levels, at which the width is at most `2 ^ -k` if the endpoints of `D` are in order
and `x` and `y` are ordered nested sequences with widths at most `2 ^ -k`. Endpoints outside `D` are
moved to the nearest point of `D`, so `F` counts as zero outside `D`; ordered sequences inside `D`
are not changed (`between_of_inside`). -/
def integralBetween (F : StreamExtension D) (x y : Nat → RatioInterval) : Nat → RatioInterval :=
  sample F.betweenLevel (F.between x y)

/-- If the endpoints of `D` are in order, the enclosures between two ordered nested sequences with
widths at most `2 ^ -k` are an ordered nested sequence whose widths become arbitrarily small. -/
theorem convergent_between (F : StreamExtension D) (oD : Ordered D) {x y : Nat → RatioInterval}
    (cx : IsDyadic x) (cy : IsDyadic y) : Convergent (F.between x y) :=
  (F.indefinite.convergent_along (isDyadic_clamped cy).convergent (clamped_inside oD y)).add
    (F.indefinite.convergent_along (isDyadic_clamped cx).convergent (clamped_inside oD x)).neg

/-- If the endpoints of `D` are in order, the integral between two ordered nested sequences with
widths at most `2 ^ -k` is again an ordered nested sequence with widths at most `2 ^ -k`. -/
theorem isDyadic_integralBetween (F : StreamExtension D) (oD : Ordered D)
    {x y : Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y) :
    IsDyadic (F.integralBetween x y) :=
  RatioInterval.Sequence.isDyadic_add
    (F.indefinite.isDyadic_eval (isDyadic_clamped cy) (clamped_inside oD y))
    (RatioInterval.Sequence.isDyadic_neg
      (F.indefinite.isDyadic_eval (isDyadic_clamped cx) (clamped_inside oD x)))

/-- The integral depends, up to overlap, only on the endpoints and on the values at the rational
points of `D`. Let the endpoints of `D` be in order, and let `x`, `x'`, `y` and `y'` be ordered
nested sequences with widths at most `2 ^ -k`. If the values of `F` and `G` overlap at the rational
points of `D`, `x` overlaps `x'` and `y` overlaps `y'`, then the integral of `F` from `x` to `y`
overlaps that of `G` from `x'` to `y'`. -/
theorem overlap_between (F G : StreamExtension D) (oD : Ordered D)
    (h : ∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p))
    {x x' y y' : Nat → RatioInterval} (cx : IsDyadic x) (cx' : IsDyadic x') (cy : IsDyadic y)
    (cy' : IsDyadic y') (ex : RatioInterval.Sequence.Overlap x x')
    (ey : RatioInterval.Sequence.Overlap y y') :
    RatioInterval.Sequence.Overlap (F.integralBetween x y) (G.integralBetween x' y') :=
  have part {u v : Nat → RatioInterval} (cu : IsDyadic u) (cv : IsDyadic v)
      (e : RatioInterval.Sequence.Overlap u v) : RatioInterval.Sequence.Overlap
        (F.indefinite.along (clamped D u)) (G.indefinite.along (clamped D v)) :=
    F.indefinite.overlap_along G.indefinite (fun _ hp => F.overlap_indefinite_of_value G h hp)
      (isDyadic_clamped cu).ordered (isDyadic_clamped cv).ordered (clamped_inside oD u)
      (clamped_inside oD v) (overlap_clamped e)
  RatioInterval.Sequence.overlap_sample (F.convergent_between oD cx cy).nested
    (G.convergent_between oD cx' cy').nested
    (RatioInterval.Sequence.overlap_add (part cy cy' ey)
      (RatioInterval.Sequence.overlap_neg (part cx cx' ex))) _ _

/-- Exchanging the endpoints changes the sign of the integral. The two sides have equal endpoints at
every level. Nothing is assumed about the two sequences. -/
theorem integralBetween_swap (F : StreamExtension D) (x y : Nat → RatioInterval) :
    RatioInterval.Sequence.Same (F.integralBetween y x)
      (RatioInterval.Sequence.neg (F.integralBetween x y)) :=
  fun _ => same_symm (neg_difference _ _)

/-- If the endpoints of `D` are in order, and `x` and `y` are overlapping ordered nested sequences
with widths at most `2 ^ -k`, the integral from `x` to `y` overlaps zero. -/
theorem overlap_integralBetween_zero (F : StreamExtension D) (oD : Ordered D)
    {x y : Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y)
    (e : RatioInterval.Sequence.Overlap x y) :
    RatioInterval.Sequence.Overlap (F.integralBetween x y) (const zero) :=
  RatioInterval.Sequence.overlap_sample (F.convergent_between oD cx cy).nested
    (RatioInterval.Sequence.isDyadic_const zero).nested
    (fun n => overlap_sub_zero_iff.mpr (F.indefinite.overlap_along F.indefinite
      (fun _ hp => RatioInterval.Sequence.overlap_self_iff.mpr (F.indefinite.ordered_value hp))
      (isDyadic_clamped cx).ordered (isDyadic_clamped cy).ordered (clamped_inside oD x)
      (clamped_inside oD y) (overlap_clamped e) n)) _ (fun n => n)

/-- Additivity for three endpoints `x`, `y` and `z` in any order. Let the endpoints of `D` be in
order, and let the three be ordered nested sequences with widths at most `2 ^ -k`. The integral from
`x` to `z` overlaps the sum of the integrals from `x` to `y` and from `y` to `z`, both read one
level later, and that sum is again an ordered nested sequence with widths at most `2 ^ -k`. -/
theorem integralBetween_add (F : StreamExtension D) (oD : Ordered D) {x y z : Nat → RatioInterval}
    (cx : IsDyadic x) (cy : IsDyadic y) (cz : IsDyadic z) :
    let total := RatioInterval.Sequence.add (sample (shift Nat.one) (F.integralBetween x y))
      (sample (shift Nat.one) (F.integralBetween y z))
    And (IsDyadic total) (RatioInterval.Sequence.Overlap (F.integralBetween x z) total) :=
  have cxz := F.convergent_between oD cx cz
  have both : Convergent (RatioInterval.Sequence.add (F.between x y) (F.between y z)) :=
    (F.convergent_between oD cx cy).add (F.convergent_between oD cy cz)
  And.intro (RatioInterval.Sequence.isDyadic_add (F.isDyadic_integralBetween oD cx cy)
      (F.isDyadic_integralBetween oD cy cz))
    (RatioInterval.Sequence.overlap_sample cxz.nested both.nested
      (RatioInterval.Sequence.overlap_of_contained cxz.ordered (fun n =>
        difference_inside_chain _ _ (F.indefinite.ordered_along (isDyadic_clamped cy).ordered
          (clamped_inside oD y) n)))
      F.betweenLevel (fun k => F.betweenLevel k.succ))

/-- At rational endpoints `a ≤ b` in `D`, given by constant sequences, the integral between interval
sequences overlaps the integral defined by interval sums over `[a, b]`. -/
theorem overlap_integralBetween_const (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : RatioInterval.Sequence.Overlap
      (F.integralBetween (const a) (const b)) (F.integral a b) :=
  have oD := domain_ordered (I := ⟨a, b⟩) hab hD
  have same {t : FiniteRatio} (h : Inside (point t) D) :
      RatioInterval.Sequence.Same (F.indefinite.value t) (F.indefinite.value (clamp D t)) :=
    F.indefinite.value_congr h (equivalent_symm (clamp_of_inside h))
  have ha : Inside (point a) D := inside_trans (left_inside hab) hD
  have hb : Inside (point b) D := inside_trans (right_inside hab) hD
  RatioInterval.Sequence.overlap_sample
    (F.convergent_between oD (RatioInterval.Sequence.isDyadic_const a)
      (RatioInterval.Sequence.isDyadic_const b)).nested (F.nested_enclosure hab hD)
    (RatioInterval.Sequence.overlap_symm (RatioInterval.Sequence.overlap_congr
      (fun _ => same_refl _)
      (fun n => RatioInterval.add_congr (same hb n) (RatioInterval.neg_congr (same ha n)))
      (F.overlap_enclosure_indefinite hab hD))) _ _

/-- For ordered sequences inside `D` no endpoint is moved: the enclosures are the differences of the
values of the indefinite integral at `y` and `x` themselves. -/
theorem between_of_inside (F : StreamExtension D) {x y : Nat → RatioInterval}
    (ox : RatioInterval.Sequence.Ordered x) (oy : RatioInterval.Sequence.Ordered y)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) D) :
    RatioInterval.Sequence.Same (F.between x y) (RatioInterval.Sequence.add (F.indefinite.along y)
      (RatioInterval.Sequence.neg (F.indefinite.along x))) :=
  have part {u : Nat → RatioInterval} (o : RatioInterval.Sequence.Ordered u)
      (h : ∀ n, Inside (u n) D) (n : Nat) :
      Same (F.indefinite.along (clamped D u) n) (F.indefinite.along u n) :=
    have e := clamped_same o h n
    RatioInterval.same_of_inside
      ((F.indefinite.map n).inside _ _ (clamp_mono D (o n)) (inside_of_same e) (h n))
      ((F.indefinite.map n).inside _ _ (o n) (inside_of_same (same_symm e))
        (inside_trans (inside_of_same e) (h n)))
  fun n => RatioInterval.add_congr (part oy hy n) (RatioInterval.neg_congr (part ox hx n))

/-- The mean value property for endpoints given by interval sequences inside `D`: at every level the
enclosure of the integral from `x` to `y` overlaps `(y - x) F(H)`, where `H` is the smallest
interval that contains the intervals of `x` and `y` at this level. -/
theorem overlap_between_mul (F : StreamExtension D) {x y : Nat → RatioInterval}
    (ox : RatioInterval.Sequence.Ordered x) (oy : RatioInterval.Sequence.Ordered y)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) D) (n : Nat) :
    RatioInterval.Overlap (F.between x y n)
      (((y n).add (x n).neg).mul ((F.map n).toFun (span (x n) (y n)))) :=
  RatioInterval.overlap_congr (same_symm (F.between_of_inside ox oy hx hy n)) (same_refl _)
    (F.overlap_indefinite_difference n (ox n) (oy n) (hx n) (hy n))

/-- The difference `G(y) - G(x)` of the values of a stream extension at two interval sequences, both
read one level later so that its width at level `k` is at most `2 ^ -k`. Intervals that leave the
domain are first replaced by the interval between the nearest points of the domain. -/
def differenceBetween (G : StreamExtension D) (y x : Nat → RatioInterval) : Nat → RatioInterval :=
  RatioInterval.Sequence.add (sample (shift Nat.one) (G.eval (clamped D y)))
    (sample (shift Nat.one) (RatioInterval.Sequence.neg (G.eval (clamped D x))))

/-- If the endpoints of `D` are in order, the difference of the values at two ordered nested
sequences with widths at most `2 ^ -k` is an ordered nested sequence with widths at most
`2 ^ -k`. -/
theorem isDyadic_differenceBetween (G : StreamExtension D) (oD : Ordered D)
    {x y : Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y) :
    IsDyadic (G.differenceBetween y x) :=
  RatioInterval.Sequence.isDyadic_add
    (G.isDyadic_eval (isDyadic_clamped cy) (clamped_inside oD y))
    (RatioInterval.Sequence.isDyadic_neg
      (G.isDyadic_eval (isDyadic_clamped cx) (clamped_inside oD x)))

/-- The fundamental theorem for endpoints given by interval sequences. Let the endpoints of `D` be
in order, let `x` and `y` be ordered nested sequences with widths at most `2 ^ -k`, and let the
values of the stream extension `G` be a primitive of `F` on `D`. Then the integral of `F` from `x`
to `y` overlaps the difference of the values of `G` at `y` and `x`, where an endpoint outside `D` is
first moved to the nearest point of `D` (`clamped`) and both values are read one level later. That
difference is an ordered nested sequence with widths at most `2 ^ -k`. For example, with
`D = [0, 2]`, `G = x ^ 2`, `x = 0` and `y = 3` the difference is `G 2 - G 0 = 4` and not `9`. -/
theorem integralBetween_primitive (F G : StreamExtension D) (oD : Ordered D)
    (h : F.Primitive G.value D) {x y : Nat → RatioInterval} (cx : IsDyadic x) (cy : IsDyadic y) :
    And (IsDyadic (G.differenceBetween y x))
      (RatioInterval.Sequence.Overlap (F.integralBetween x y) (G.differenceBetween y x)) :=
  let u := clamped D x
  let v := clamped D y
  have ou := (isDyadic_clamped (D := D) cx).ordered
  have ov := (isDyadic_clamped (D := D) cy).ordered
  have hu := clamped_inside oD x
  have hv := clamped_inside oD y
  have level (n : Nat) : RatioInterval.Overlap (F.between x y n)
      ((G.along v n).add (G.along u n).neg) :=
    let p := (u n).lower
    let q := (v n).lower
    have hp : Inside (point p) (u n) := left_inside (ou n)
    have hq : Inside (point q) (v n) := left_inside (ov n)
    have part (A : StreamExtension D) : Inside ((A.value q n).add (A.value p n).neg)
        ((A.along v n).add (A.along u n).neg) :=
      RatioInterval.inside_add ((A.map n).inside _ _ (RatioInterval.ordered_point q) hq (hv n))
        (RatioInterval.inside_neg_iff.mpr
          ((A.map n).inside _ _ (RatioInterval.ordered_point p) hp (hu n)))
    overlap_mono (F.overlap_indefinite_primitive (fun _ => G.convergent_value) h
      (inside_trans hp (hu n)) (inside_trans hq (hv n)) n) (part F.indefinite) (part G)
  And.intro (G.isDyadic_differenceBetween oD cx cy)
    (RatioInterval.Sequence.overlap_sample (F.convergent_between oD cx cy).nested
      ((G.convergent_along (isDyadic_clamped cy).convergent hv).add
        (G.convergent_along (isDyadic_clamped cx).convergent hu).neg).nested level F.betweenLevel
      (fun k => G.evalLevel k.succ))

end StreamExtension

end Omega.Integral
