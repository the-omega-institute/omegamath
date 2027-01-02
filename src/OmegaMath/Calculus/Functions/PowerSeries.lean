/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.OrderedRing.Instances
public import OmegaMath.Arithmetic.RatioInterval.Ball
public import OmegaMath.Arithmetic.RatioInterval.Common
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent
public import OmegaMath.Calculus.Integral.Stream.Extension
public import OmegaMath.Calculus.PolynomialError.Interval

/-!
Omega original.

Power series with rational coefficients as stream extensions. The first `n + 1` terms are evaluated
by Horner's rule on an interval, and a bound of the remaining terms is added in the innermost
bracket. With a tail bound that satisfies one inequality per coefficient, the values are nested,
they contain all later partial sums, and their width tends to zero with the width of the interval
and with the order.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point magnitude ball)
open RatioPolynomial (ratios ratiosLaws value)

/-! ### Partial sums and their enclosures -/

/-- The sequence without its first term. -/
def tail (a : Nat → FiniteRatio) : Nat → FiniteRatio := fun n => a n.succ

/-- The coefficients `a 0, ..., a n` as a list. -/
def coefficients (a : Nat → FiniteRatio) (n : Nat) : List FiniteRatio :=
  Nat.rec (motive := fun _ => (Nat → FiniteRatio) → List FiniteRatio)
    (fun a => List.cons (a Nat.zero) List.nil)
    (fun _ rest a => List.cons (a Nat.zero) (rest (tail a))) n a

/-- The partial sum `a 0 + a 1 x + ... + a n x ^ n`. -/
def partialSum (a : Nat → FiniteRatio) (n : Nat) (x : FiniteRatio) : FiniteRatio :=
  value (coefficients a n) x

/-- The interval `a 0 + I (a 1 + I (... (a n + [-e n, e n])))`. -/
def enclosure (a e : Nat → FiniteRatio) (I : RatioInterval) (n : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => (Nat → FiniteRatio) → (Nat → FiniteRatio) → RatioInterval)
    (fun a e => (point (a Nat.zero)).add (ball (e Nat.zero)))
    (fun _ inner a e => (point (a Nat.zero)).add (I.mul (inner (tail a) (tail e)))) n a e

/-- The bounds `e n` are nonnegative and satisfy `B (|a (n + 1)| + e (n + 1)) ≤ e n`. They then
bound the terms from degree `n + 1` on, divided by `x ^ n`, for `|x| ≤ B`. -/
structure Bounds (a e : Nat → FiniteRatio) (B : FiniteRatio) : Prop where
  nonneg : ∀ n, Le zero (e n)
  step : ∀ n, Le (B.mul ((a n.succ).abs.add (e n.succ))) (e n)

/-- Bounds of the tails of a series are bounds of the tails of the series without its first term. -/
theorem Bounds.tail {a e : Nat → FiniteRatio} {B : FiniteRatio} (h : Bounds a e B) :
    Bounds (tail a) (tail e) B :=
  Bounds.mk (fun n => h.nonneg n.succ) (fun n => h.step n.succ)

/-- The enclosures have their endpoints in order. -/
theorem ordered_enclosure {a e : Nat → FiniteRatio} (h : ∀ n, Le zero (e n)) (I : RatioInterval)
    (n : Nat) : Ordered (enclosure a e I n) :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Ordered (enclosure a e I n))
    (fun _ _ h => RatioInterval.ordered_add (RatioInterval.ordered_point _)
      (RatioInterval.ordered_ball (h Nat.zero)))
    (fun _ _ _ _ _ => RatioInterval.ordered_add (RatioInterval.ordered_point _)
      (RatioInterval.ordered_mul _ _)) n a e h

/-- The enclosure of order `n + 1` lies inside the enclosure of order `n`. -/
theorem enclosure_succ_inside {a e : Nat → FiniteRatio} {B : FiniteRatio} (h : Bounds a e B)
    {I : RatioInterval} (hI : Le (magnitude I) B) (n : Nat) :
    Inside (enclosure a e I n.succ) (enclosure a e I n) :=
  have hB : Le zero B := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg I) hI
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, Bounds a e B →
      Inside (enclosure a e I n.succ) (enclosure a e I n))
    (fun a _ h => RatioInterval.inside_add (RatioInterval.inside_refl _)
      (RatioInterval.inside_ball (FiniteRatio.le_trans
        (FiniteRatio.le_of_equivalent (RatioInterval.magnitude_mul I _))
        (FiniteRatio.le_trans (FiniteRatio.mul_le_mul hI
          (RatioInterval.magnitude_add_ball_le (a Nat.one) (h.nonneg Nat.one))
          (RatioInterval.magnitude_nonneg _) hB) (h.step Nat.zero)))))
    (fun n ih a e h => RatioInterval.inside_add (RatioInterval.inside_refl _)
      (RatioInterval.mul_inside_of_hull (fun _ m => m)
        (fun _ => RatioInterval.mem_of_inside (ordered_enclosure h.tail.nonneg I n.succ)
          (ih (tail a) (tail e) h.tail)))) n a e h

/-- On an interval of magnitude at most `B` the enclosures are nested. -/
theorem nested_enclosure {a e : Nat → FiniteRatio} {B : FiniteRatio} (h : Bounds a e B)
    {I : RatioInterval} (hI : Le (magnitude I) B) :
    RatioInterval.Sequence.Nested (enclosure a e I) :=
  RatioInterval.Sequence.nested_of_step (enclosure_succ_inside h hI)

/-- A smaller interval has smaller enclosures. -/
theorem enclosure_inside {a e : Nat → FiniteRatio} (h : ∀ n, Le zero (e n)) {I J : RatioInterval}
    (o : Ordered I) (g : Inside I J) (n : Nat) :
    Inside (enclosure a e I n) (enclosure a e J n) :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Inside (enclosure a e I n) (enclosure a e J n))
    (fun _ _ _ => RatioInterval.inside_refl _)
    (fun n ih a e h => RatioInterval.inside_add (RatioInterval.inside_refl _)
      (RatioInterval.mul_inside o (ordered_enclosure (fun k => h k.succ) I n) g
        (ih (tail a) (tail e) (fun k => h k.succ)))) n a e h

/-- The enclosures of the same order of one series at overlapping intervals overlap, whatever the
tail bounds used for each. -/
theorem overlap_enclosure (a : Nat → FiniteRatio) {e e' : Nat → FiniteRatio}
    (h : ∀ n, Le zero (e n)) (h' : ∀ n, Le zero (e' n)) {I J : RatioInterval} (g : Overlap I J)
    (n : Nat) : Overlap (enclosure a e I n) (enclosure a e' J n) :=
  Nat.rec (motive := fun n => ∀ a e e' : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      (∀ n, Le zero (e' n)) → Overlap (enclosure a e I n) (enclosure a e' J n))
    (fun a _ _ h h' => RatioInterval.overlap_add
      ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point (a Nat.zero)))
      (And.intro
        (FiniteRatio.le_trans (FiniteRatio.neg_nonpos (h Nat.zero)) (h' Nat.zero))
        (FiniteRatio.le_trans (FiniteRatio.neg_nonpos (h' Nat.zero)) (h Nat.zero))))
    (fun _ ih a e e' h h' => RatioInterval.overlap_add
      ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point (a Nat.zero)))
      (RatioInterval.overlap_mul g (ih (tail a) (tail e) (tail e') (fun k => h k.succ)
        (fun k => h' k.succ)))) n a e e' h h'

/-- The partial sum with the terms up to degree `n` at a point of `I` lies in the enclosure of order
`n` at `I`. -/
theorem partialSum_mem_enclosure (a : Nat → FiniteRatio) {e : Nat → FiniteRatio}
    (h : ∀ n, Le zero (e n)) {I : RatioInterval} {x : FiniteRatio} (hx : Mem x I) (n : Nat) :
    Mem (partialSum a n x) (enclosure a e I n) :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Mem (partialSum a n x) (enclosure a e I n))
    (fun _ _ h => RatioInterval.mem_add_of_ordered (RatioInterval.ordered_point _)
      (RatioInterval.ordered_ball (h Nat.zero)) (RatioInterval.mem_point _)
      (RatioInterval.mem_congr (equivalent_symm (FiniteRatio.mul_zero x))
        ((RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_ball (h Nat.zero))).mpr
          (And.intro (FiniteRatio.neg_nonpos (h Nat.zero)) (h Nat.zero)))))
    (fun _ ih a e h => RatioInterval.mem_add_of_ordered (RatioInterval.ordered_point _)
      (RatioInterval.ordered_mul _ _) (RatioInterval.mem_point _)
      (RatioInterval.mem_mul hx (ih (tail a) (tail e) (fun k => h k.succ)))) n a e h

/-- Every partial sum with at least the terms up to degree `n`, at a point of an interval `I` of
magnitude at most `B`, lies in the enclosure of order `n` at `I`. -/
theorem partialSum_mem_enclosure_of_le {a e : Nat → FiniteRatio} {B : FiniteRatio}
    (h : Bounds a e B) {I : RatioInterval} (hI : Le (magnitude I) B) {x : FiniteRatio}
    (hx : Mem x I) {n m : Nat} (l : Nat.le n m) : Mem (partialSum a m x) (enclosure a e I n) :=
  RatioInterval.mem_of_inside (ordered_enclosure h.nonneg I m) (nested_enclosure h hI n m l)
    (partialSum_mem_enclosure a h.nonneg hx m)

/-! ### Widths -/

/-- The sum `|a 0| + B (|a 1| + B (... (|a n| + e n)))`, a bound for the absolute values of the
enclosure of order `n`. -/
def majorant (a e : Nat → FiniteRatio) (B : FiniteRatio) (n : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => (Nat → FiniteRatio) → (Nat → FiniteRatio) → FiniteRatio)
    (fun a e => (a Nat.zero).abs.add (e Nat.zero))
    (fun _ rest a e => (a Nat.zero).abs.add (B.mul (rest (tail a) (tail e)))) n a e

/-- On an interval of magnitude at most `B` the enclosure of order `n` has magnitude at most
`|a 0| + B (|a 1| + B (... (|a n| + e n)))`. -/
theorem magnitude_enclosure_le (a : Nat → FiniteRatio) {e : Nat → FiniteRatio}
    (h : ∀ n, Le zero (e n)) {B : FiniteRatio} {I : RatioInterval} (hI : Le (magnitude I) B)
    (n : Nat) : Le (magnitude (enclosure a e I n)) (majorant a e B n) :=
  have hB : Le zero B := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg I) hI
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Le (magnitude (enclosure a e I n)) (majorant a e B n))
    (fun a _ h => RatioInterval.magnitude_add_ball_le (a Nat.zero) (h Nat.zero))
    (fun _ ih a e h => FiniteRatio.le_trans (RatioInterval.magnitude_add_le (point (a Nat.zero)) _)
      (FiniteRatio.add_le_add
        (FiniteRatio.max_le (FiniteRatio.le_refl _) (FiniteRatio.le_refl _))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (RatioInterval.magnitude_mul I _))
          (FiniteRatio.mul_le_mul hI (ih (tail a) (tail e) (fun k => h k.succ))
            (RatioInterval.magnitude_nonneg _) hB)))) n a e h

/-- The factor of the width of `I` in the width of the enclosure of order `n`: the sum of `B ^ k`
times the bound for the absolute values of the bracket after degree `k`, over `k < n`. -/
def slope (a e : Nat → FiniteRatio) (B : FiniteRatio) (n : Nat) : FiniteRatio :=
  Nat.rec (motive := fun _ => (Nat → FiniteRatio) → (Nat → FiniteRatio) → FiniteRatio)
    (fun _ _ => zero)
    (fun n rest a e => (B.mul (rest (tail a) (tail e))).add (majorant (tail a) (tail e) B n)) n a e

/-- The bound for the absolute values of an enclosure is nonnegative. -/
theorem majorant_nonneg (a : Nat → FiniteRatio) {e : Nat → FiniteRatio} {B : FiniteRatio}
    (hB : Le zero B) (h : ∀ n, Le zero (e n)) (n : Nat) : Le zero (majorant a e B n) :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Le zero (majorant a e B n))
    (fun _ _ h => ratioOrderedLaws.add_nonneg (FiniteRatio.abs_nonneg _) (h Nat.zero))
    (fun _ ih a e h => ratioOrderedLaws.add_nonneg (FiniteRatio.abs_nonneg _)
      (FiniteRatio.mul_nonneg hB (ih (tail a) (tail e) (fun k => h k.succ)))) n a e h

/-- The factor of the width is nonnegative. -/
theorem slope_nonneg (a : Nat → FiniteRatio) {e : Nat → FiniteRatio} {B : FiniteRatio}
    (hB : Le zero B) (h : ∀ n, Le zero (e n)) (n : Nat) : Le zero (slope a e B n) :=
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Le zero (slope a e B n))
    (fun _ _ _ => FiniteRatio.le_refl zero)
    (fun n ih a e h => ratioOrderedLaws.add_nonneg
      (FiniteRatio.mul_nonneg hB (ih (tail a) (tail e) (fun k => h k.succ)))
      (majorant_nonneg (tail a) hB (fun k => h k.succ) n)) n a e h

/-- The enclosure of order `n` at an ordered interval `I` of magnitude at most `B` has width at
most `S width(I) + 2 B ^ n e n` with the computed factor `S = slope a e B n`. -/
theorem width_enclosure_le (a : Nat → FiniteRatio) {e : Nat → FiniteRatio}
    (h : ∀ n, Le zero (e n)) {B : FiniteRatio} {I : RatioInterval} (o : Ordered I)
    (hI : Le (magnitude I) B) (n : Nat) :
    Le (enclosure a e I n).width
      (((slope a e B n).mul I.width).add ((ratios.pow B n).mul ((e n).add (e n)))) :=
  let w := I.width
  have hw : Le zero w := FiniteRatio.sub_nonneg_iff.mpr o
  have hB : Le zero B := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg I) hI
  Nat.rec (motive := fun n => ∀ a e : Nat → FiniteRatio, (∀ n, Le zero (e n)) →
      Le (enclosure a e I n).width
        (((slope a e B n).mul w).add ((ratios.pow B n).mul ((e n).add (e n)))))
    (fun a e _ => FiniteRatio.le_of_equivalent (equivalent_trans
      (RatioInterval.width_add_ball (a Nat.zero) (e Nat.zero))
      (prove rationalRing rationalRingLaws (.cons w (.cons (e Nat.zero)
        (Variables.nil rationalRing)))
        (.add e1 e1) (.add (.mul .zero e0) (.mul .one (.add e1 e1))) rfl)))
    (fun n ih a e h =>
      let J := enclosure (tail a) (tail e) I n
      let m := majorant (tail a) (tail e) B n
      let s := slope (tail a) (tail e) B n
      let p := ratios.pow B n
      let t := e n.succ
      have h' : ∀ k, Le zero (tail e k) := fun k => h k.succ
      have oJ : Ordered J := ordered_enclosure h' I n
      have size : Le (magnitude J) m := magnitude_enclosure_le (tail a) h' hI n
      have hJ : Le J.width.abs ((s.mul w).add (p.mul (t.add t))) :=
        FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
          (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr oJ)))
          (ih (tail a) (tail e) h')
      have product : Le (I.mul J).width
          ((B.mul ((s.mul w).add (p.mul (t.add t)))).add (m.mul w)) :=
        FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
          (FiniteRatio.le_trans (RatioInterval.abs_width_mul_le I J)
            (FiniteRatio.add_le_add
              (FiniteRatio.mul_le_mul hI hJ (FiniteRatio.abs_nonneg _) hB)
              (FiniteRatio.le_trans
                (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.abs_nonneg _) size)
                (FiniteRatio.mul_le_mul_of_nonneg_left
                  (FiniteRatio.le_trans (RatioInterval.magnitude_nonneg J) size)
                  (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg hw))))))
      FiniteRatio.le_congr
        (equivalent_symm (equivalent_trans (RatioInterval.width_add (point (a Nat.zero)) (I.mul J))
          (ratiosLaws.add_of_left_zero (FiniteRatio.sub_self (a Nat.zero)) _)))
        (equivalent_trans
          (prove rationalRing rationalRingLaws (.cons B (.cons s (.cons w
            (.cons (p.mul (t.add t)) (.cons m (Variables.nil rationalRing))))))
            (.add (.mul e0 (.add (.mul e1 e2) e3)) (.mul e4 e2))
            (.add (.mul (.add (.mul e0 e1) e4) e2) (.mul e0 e3)) rfl)
          (FiniteRatio.add_congr (equivalent_refl _)
            (equivalent_symm (rationalRingLaws.mul_assoc B p (t.add t)))))
        product) n a e h

/-! ### The stream extension -/

/-- A computable tail bound of the series with coefficients `a` on the numbers of absolute value at
most `B`: bounds `error n ≥ 0` with `B (|a (n + 1)| + error (n + 1)) ≤ error n`, and for every
`ε > 0` an order `stage ε` with `B ^ n error n ≤ ε` at `n = stage ε`. -/
structure TailBound (a : Nat → FiniteRatio) (B : FiniteRatio) where
  error : Nat → FiniteRatio
  bounds : Bounds a error B
  stage : FiniteRatio → Nat
  small : ∀ ε, Lt zero ε → Le ((ratios.pow B (stage ε)).mul (error (stage ε))) ε

namespace TailBound

variable {a : Nat → FiniteRatio} {B : FiniteRatio}

/-- The order at which the error term contributes at most `ε / 2` to the width. -/
def order (t : TailBound a B) (ε : FiniteRatio) : Nat := t.stage ε.half.half

/-- The width of the interval that makes the enclosure of every order from `order ε` on at most `ε`
wide. -/
def precision (t : TailBound a B) (ε : FiniteRatio) : FiniteRatio :=
  ε.half.mul ((slope a t.error B (t.order ε)).add one).inv

/-- From order `order ε` on, intervals of width at most `precision ε` have enclosures of width at
most `ε`. -/
theorem width_le (t : TailBound a B) {ε : FiniteRatio} (hε : Lt zero ε) {I : RatioInterval}
    (o : Ordered I) (hI : Le (magnitude I) B) (l : Le I.width (t.precision ε)) {n : Nat}
    (hn : Nat.le (t.order ε) n) : Le (enclosure a t.error I n).width ε :=
  let N := t.order ε
  have hB : Le zero B := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg I) hI
  have half := FiniteRatio.half_pos hε
  have last : Le ((ratios.pow B N).mul ((t.error N).add (t.error N))) ε.half :=
    have s := t.small ε.half.half (FiniteRatio.half_pos half)
    FiniteRatio.le_congr (equivalent_symm (rationalRingLaws.mul_add _ _ _))
      (FiniteRatio.half_add_half ε.half) (FiniteRatio.add_le_add s s)
  FiniteRatio.le_trans
    (RatioInterval.Sequence.width_le_of_inside (nested_enclosure t.bounds hI N n hn))
    (FiniteRatio.le_trans (width_enclosure_le a t.bounds.nonneg o hI N)
      (FiniteRatio.le_trans (FiniteRatio.add_le_add
        (Integral.Extension.mul_share_le (slope_nonneg a hB t.bounds.nonneg N) half l) last)
        (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε))))

end TailBound

/-- The enclosures of order `n` of a power series as a monotone interval map on `D`. -/
def enclosureMap (a : Nat → FiniteRatio) {e : Nat → FiniteRatio} (h : ∀ n, Le zero (e n))
    (D : RatioInterval) (n : Nat) : Integral.IntervalMap D where
  toFun I := enclosure a e I n
  ordered I _ _ := ordered_enclosure h I n
  inside _ _ o g _ := enclosure_inside h o g n

/-- A power series with a computable tail bound for `|x| ≤ B` as a stream extension on every
interval `D` inside `[-B, B]`. -/
def streamExtension {a : Nat → FiniteRatio} {B : FiniteRatio} (t : TailBound a B)
    (D : RatioInterval) (hD : Le (magnitude D) B) : Integral.StreamExtension D where
  map n := enclosureMap a t.bounds.nonneg D n
  nested n _ o h := enclosure_succ_inside t.bounds
    (FiniteRatio.le_trans (RatioInterval.magnitude_le_of_inside o h) hD) n
  precision := t.precision
  precision_pos _ hε := Integral.Extension.share_pos
    (slope_nonneg a (FiniteRatio.le_trans (RatioInterval.magnitude_nonneg D) hD)
      t.bounds.nonneg _) (FiniteRatio.half_pos hε)
  stage := t.order
  narrow _ _ _ hε o h l hn := t.width_le hε o
    (FiniteRatio.le_trans (RatioInterval.magnitude_le_of_inside o h) hD) l hn

/-- The partial sums of order at least `n` at a point of `I` lie in the value of order `n` at
`I`. -/
theorem partialSum_mem_streamExtension {a : Nat → FiniteRatio} {B : FiniteRatio}
    (t : TailBound a B) {D : RatioInterval} (hD : Le (magnitude D) B) {I : RatioInterval}
    (o : Ordered I) (h : Inside I D) {x : FiniteRatio} (hx : Mem x I) {n m : Nat}
    (l : Nat.le n m) :
    Mem (partialSum a m x) (((streamExtension t D hD).map n).toFun I) :=
  partialSum_mem_enclosure_of_le t.bounds
    (FiniteRatio.le_trans (RatioInterval.magnitude_le_of_inside o h) hD) hx l

/-- The values of one power series at overlapping intervals overlap at every order, whatever the
domains and the tail bounds. The function therefore depends only on the coefficients. -/
theorem overlap_streamExtension {a : Nat → FiniteRatio} {B B' : FiniteRatio} (t : TailBound a B)
    (t' : TailBound a B') {D D' : RatioInterval} (hD : Le (magnitude D) B)
    (hD' : Le (magnitude D') B') {I J : RatioInterval} (h : Overlap I J) (n : Nat) :
    Overlap (((streamExtension t D hD).map n).toFun I)
      (((streamExtension t' D' hD').map n).toFun J) :=
  overlap_enclosure a t.bounds.nonneg t'.bounds.nonneg h n

end Omega.PowerSeries
