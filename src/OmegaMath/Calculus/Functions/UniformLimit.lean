/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Derivative
public import OmegaMath.Calculus.Integral.Polynomial
public import OmegaMath.Calculus.Integral.Stream.Value

/-!
Omega original.

Uniform limits. A sequence of interval extensions on `D` whose values at the rational points of `D`
differ from all later values by at most a computable bound that becomes arbitrarily small has a
limit, and the limit is a stream extension. The maps of the limit are the common parts of the
widened maps of the sequence, so every one of them contains all later values.

For the partial sums of a power series this gives a stream extension on every interval on which the
remainders have a computable uniform bound. The series need not converge absolutely. It is a
primitive of its termwise derivative when that series has such a bound as well.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap ball meet point inside_trans inside_refl)
open RatioInterval (inside_meet_iff)

variable {D : RatioInterval}

/-- The rational value of an interval extension at a rational point. -/
def Extension.at (F : Extension D) (x : FiniteRatio) : FiniteRatio :=
  (F.map.toFun (point x)).lower

/-- The value at a point of an interval `I` lies in the value at `I`. -/
theorem Extension.at_inside (F : Extension D) {x : FiniteRatio} {I : RatioInterval}
    (hx : Inside (point x) I) (h : Inside I D) : Inside (point (F.at x)) (F.map.toFun I) :=
  inside_trans (RatioInterval.inside_of_same
      (RatioInterval.same_symm (F.same_point (inside_trans hx h))))
    (F.map.inside _ I (RatioInterval.ordered_point x) hx h)

/-- A computable uniform Cauchy condition for a sequence of interval extensions: at every rational
point of `D` all later values differ from the value number `n` by at most `bound n`, and for every
`ε > 0` there is a number `stage ε` at which the bound is at most `ε`. -/
structure UniformCauchy (P : Nat → Extension D) where
  bound : Nat → FiniteRatio
  near : ∀ x, Inside (point x) D → ∀ n m, Nat.le n m →
    Le (((P m).at x).sub ((P n).at x)).abs (bound n)
  stage : FiniteRatio → Nat
  small : ∀ ε, Lt zero ε → Le (bound (stage ε)) ε

namespace UniformCauchy

variable {P : Nat → Extension D}

/-- The value of the extension number `n`, widened by the bound on both sides. -/
def widened (c : UniformCauchy P) (I : RatioInterval) (n : Nat) : RatioInterval :=
  ((P n).map.toFun I).add (ball (c.bound n))

/-- The common part of the first `n + 1` widened values. -/
def enclosure (c : UniformCauchy P) (I : RatioInterval) (n : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) (c.widened I Nat.zero)
    (fun n J => meet J (c.widened I n.succ)) n

/-- Every widened value contains all later values at the points of the interval. -/
theorem at_inside_widened (c : UniformCauchy P) {x : FiniteRatio} {I : RatioInterval}
    (hx : Inside (point x) I) (h : Inside I D) {n m : Nat} (l : Nat.le n m) :
    Inside (point ((P m).at x)) (c.widened I n) :=
  have d : Inside (point (((P m).at x).sub ((P n).at x))) (ball (c.bound n)) :=
    FiniteRatio.abs_le_iff.mp (c.near x (inside_trans hx h) n m l)
  have e : Equivalent ((P m).at x) (((P n).at x).add (((P m).at x).sub ((P n).at x))) :=
    equivalent_symm (equivalent_trans (rationalRingLaws.add_comm _ _)
      (FiniteRatio.sub_add_cancel _ _))
  inside_trans (RatioInterval.inside_of_same (RatioInterval.Sequence.point_congr e))
    (RatioInterval.inside_add ((P n).at_inside hx h) d)

/-- The enclosure of order `n` contains the values of all extensions from number `n` on at the
points of the interval. -/
theorem at_inside_enclosure (c : UniformCauchy P) {x : FiniteRatio} {I : RatioInterval}
    (hx : Inside (point x) I) (h : Inside I D) {n m : Nat} (l : Nat.le n m) :
    Inside (point ((P m).at x)) (c.enclosure I n) :=
  Nat.rec (motive := fun n => Nat.le n m → Inside (point ((P m).at x)) (c.enclosure I n))
    (fun l => c.at_inside_widened hx h l)
    (fun _ ih l => inside_meet_iff.mpr (And.intro (ih (Nat.le_of_succ_le l))
      (c.at_inside_widened hx h l))) n l

/-- The enclosures are nested. -/
theorem nested_enclosure (c : UniformCauchy P) (I : RatioInterval) :
    RatioInterval.Sequence.Nested (c.enclosure I) :=
  RatioInterval.Sequence.nested_of_step (fun _ => (inside_meet_iff.mp (inside_refl _)).left)

/-- The enclosure of order `n` lies inside the widened value of the extension number `n`. -/
theorem enclosure_inside_widened (c : UniformCauchy P) (I : RatioInterval) (n : Nat) :
    Inside (c.enclosure I n) (c.widened I n) :=
  Nat.casesOn (motive := fun n => Inside (c.enclosure I n) (c.widened I n)) n (inside_refl _)
    (fun _ => (inside_meet_iff.mp (inside_refl _)).right)

/-- The uniform limit of a sequence of interval extensions as a stream extension. At `ε` it uses the
number at which the bound is at most `ε / 4`, and the rate of that extension at `ε / 2`. -/
def limit (c : UniformCauchy P) : StreamExtension D where
  map n := {
    toFun := fun I => c.enclosure I n
    ordered := fun _ o h =>
      have p := c.at_inside_enclosure (RatioInterval.Sequence.left_inside o) h (Nat.le_refl n)
      FiniteRatio.le_trans p.left p.right
    inside := fun I J o g h =>
      have wide (k : Nat) : Inside (c.widened I k) (c.widened J k) :=
        RatioInterval.inside_add ((P k).map.inside I J o g h) (inside_refl _)
      Nat.rec (motive := fun n => Inside (c.enclosure I n) (c.enclosure J n)) (wide Nat.zero)
        (fun k ih =>
          have parts := inside_meet_iff.mp (inside_refl (c.enclosure I k.succ))
          inside_meet_iff.mpr (And.intro (inside_trans parts.left ih)
            (inside_trans parts.right (wide k.succ)))) n }
  nested _ _ _ _ := (inside_meet_iff.mp (inside_refl _)).left
  precision ε := (P (c.stage ε.half.half)).precision ε.half
  precision_pos _ hε := (P _).precision_pos _ (FiniteRatio.half_pos hε)
  stage ε := c.stage ε.half.half
  narrow ε I n hε o h w l :=
    let N := c.stage ε.half.half
    have half := FiniteRatio.half_pos hε
    have t := c.small ε.half.half (FiniteRatio.half_pos half)
    have sides : Le (ball (c.bound N)).width ε.half :=
      FiniteRatio.le_trans (FiniteRatio.add_le_add t (FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent (FiniteRatio.neg_neg _)) t))
        (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε.half))
    FiniteRatio.le_trans (RatioInterval.Sequence.width_le_of_inside
        (inside_trans (c.nested_enclosure I N n l) (c.enclosure_inside_widened I N)))
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (RatioInterval.width_add _ _))
        (FiniteRatio.le_trans
          (FiniteRatio.add_le_add ((P N).narrow ε.half I half o h w) sides)
          (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε))))

/-- Every map of the limit contains all later values of the sequence, at the points of the
interval. -/
theorem at_inside_limit (c : UniformCauchy P) {x : FiniteRatio} {I : RatioInterval}
    (hx : Inside (point x) I) (h : Inside I D) {n m : Nat} (l : Nat.le n m) :
    Inside (point ((P m).at x)) ((c.limit.map n).toFun I) := c.at_inside_enclosure hx h l

/-- The limit agrees with the values of the sequence: an interval that contains one of the
values from number `n` on at a point of `I` overlaps the value of the limit of order `n` at `I`. -/
theorem overlap_limit (c : UniformCauchy P) {x : FiniteRatio} {I K : RatioInterval}
    (hx : Inside (point x) I) (h : Inside I D) {n m : Nat} (l : Nat.le n m)
    (g : Inside (point ((P m).at x)) K) : Overlap ((c.limit.map n).toFun I) K :=
  have p := c.at_inside_limit hx h l
  And.intro (FiniteRatio.le_trans p.left g.right) (FiniteRatio.le_trans g.left p.right)

end UniformCauchy

end Omega.Integral

namespace Omega.PowerSeries

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Mem Ordered Overlap point inside_trans magnitude)
open Integral (Extension StreamExtension UniformCauchy polynomialExtension)
open RatioPolynomial (value ratios)

/-- The value of the extension of a polynomial at a rational point is the value of the
polynomial. -/
theorem polynomialExtension_at (p : List FiniteRatio) {D : RatioInterval} {x : FiniteRatio}
    (h : Inside (point x) D) : Equivalent ((polynomialExtension p D).at x) (value p x) :=
  have m : Mem (value p x) ((polynomialExtension p D).map.toFun (point x)) :=
    RatioPolynomial.value_mem_horner p (RatioInterval.mem_point x)
  equivalent_symm (RatioInterval.mem_point_iff.mp
    (RatioInterval.mem_of_same ((polynomialExtension p D).same_point h) m))

/-- A computable uniform tail bound of the series with coefficients `a` on `D`: at every rational
point of `D` all later partial sums differ from the partial sum number `n` by at most `bound n`, and
for every `ε > 0` there is a number `stage ε` at which the bound is at most `ε`. -/
structure UniformTail (a : Nat → FiniteRatio) (D : RatioInterval) where
  bound : Nat → FiniteRatio
  near : ∀ x, Inside (point x) D → ∀ n m, Nat.le n m →
    Le ((partialSum a m x).sub (partialSum a n x)).abs (bound n)
  stage : FiniteRatio → Nat
  small : ∀ ε, Lt zero ε → Le (bound (stage ε)) ε

namespace UniformTail

variable {a : Nat → FiniteRatio} {D : RatioInterval}

/-- The partial sums as a uniformly convergent sequence of interval extensions. -/
def cauchy (t : UniformTail a D) :
    UniformCauchy (fun n => polynomialExtension (coefficients a n) D) where
  bound := t.bound
  near x h n m l := FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_congr
    (FiniteRatio.add_congr (polynomialExtension_at _ h)
      (FiniteRatio.neg_congr (polynomialExtension_at _ h))))) (t.near x h n m l)
  stage := t.stage
  small := t.small

/-- A power series with a computable uniform tail bound on `D` as a stream extension on `D`. -/
def streamExtension (t : UniformTail a D) : StreamExtension D := t.cauchy.limit

/-- The value of order `n` at an interval contains the partial sums from number `n` on at the points
of the interval. -/
theorem partialSum_inside (t : UniformTail a D) {x : FiniteRatio} {I : RatioInterval}
    (hx : Inside (point x) I) (h : Inside I D) {n m : Nat} (l : Nat.le n m) :
    Inside (point (partialSum a m x)) ((t.streamExtension.map n).toFun I) :=
  have e := polynomialExtension_at (coefficients a m) (inside_trans hx h)
  inside_trans (RatioInterval.inside_of_same
    (RatioInterval.Sequence.point_congr (equivalent_symm e))) (t.cauchy.at_inside_limit hx h l)

/-- The function depends only on the coefficients: for two uniform tail bounds of the same series,
also on different domains, the values at overlapping intervals overlap at all levels. -/
theorem overlap_streamExtension (t : UniformTail a D) {E : RatioInterval} (s : UniformTail a E)
    {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J) (i : Inside I D) (j : Inside J E)
    (g : Overlap I J) (n m : Nat) :
    Overlap ((t.streamExtension.map n).toFun I) ((s.streamExtension.map m).toFun J) :=
  (RatioInterval.Sequence.common_inside oI oJ g).elim (fun _ hx =>
    have p := t.partialSum_inside hx.left i (Nat.le_max_left n m)
    have q := s.partialSum_inside hx.right j (Nat.le_max_right n m)
    And.intro (FiniteRatio.le_trans p.left q.right) (FiniteRatio.le_trans q.left p.right))

end UniformTail

/-- A tail bound for `|x| ≤ B` is a uniform tail bound on every interval inside `[-B, B]`, so
uniform tail bounds cover at least as many series. -/
def TailBound.uniform {a : Nat → FiniteRatio} {B : FiniteRatio} (t : TailBound a B)
    (D : RatioInterval) (hD : Le (magnitude D) B) : UniformTail a D where
  bound n := (ratios.pow B n).mul ((t.error n).add (t.error n))
  near x h n _ l :=
    have o := RatioInterval.ordered_point x
    have size : Le (magnitude (point x)) B :=
      FiniteRatio.le_trans (RatioInterval.magnitude_le_of_inside o h) hD
    have oE := ordered_enclosure t.bounds.nonneg (point x) n
    have p := (RatioInterval.mem_iff_of_ordered oE).mp
      (partialSum_mem_enclosure_of_le t.bounds size (RatioInterval.mem_point x) l)
    have q := (RatioInterval.mem_iff_of_ordered oE).mp
      (partialSum_mem_enclosure a t.bounds.nonneg (RatioInterval.mem_point x) n)
    have w : Le (enclosure a t.error (point x) n).width
        ((ratios.pow B n).mul ((t.error n).add (t.error n))) :=
      FiniteRatio.le_trans (width_enclosure_le a t.bounds.nonneg o size n)
        (FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.add_congr
            (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.sub_self x))
              (FiniteRatio.mul_zero _)) (equivalent_refl _)) (rationalRingLaws.zero_add _)))
    have up {u v : FiniteRatio} (hu : Le u (enclosure a t.error (point x) n).upper)
        (hv : Le (enclosure a t.error (point x) n).lower v) :
        Le (u.sub v) ((ratios.pow B n).mul ((t.error n).add (t.error n))) :=
      FiniteRatio.le_trans (FiniteRatio.add_le_add hu (FiniteRatio.neg_le_neg hv)) w
    FiniteRatio.abs_le_iff.mpr (And.intro
      (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_sub _ _)
        (FiniteRatio.neg_le_neg (up q.right p.left)))
      (up p.right q.left))
  stage ε := t.stage ε.half
  small ε hε :=
    have s := t.small ε.half (FiniteRatio.half_pos hε)
    FiniteRatio.le_congr (equivalent_symm (rationalRingLaws.mul_add _ _ _))
      (FiniteRatio.half_add_half ε) (FiniteRatio.add_le_add s s)

/-- The two constructions from a tail bound give the same function: their values at overlapping
intervals overlap at all pairs of levels. -/
theorem overlap_streamExtension_uniform {a : Nat → FiniteRatio} {B : FiniteRatio}
    (t : TailBound a B) {D E : RatioInterval} (hD : Le (magnitude D) B) (s : UniformTail a E)
    {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J) (i : Inside I D) (j : Inside J E)
    (g : Overlap I J) (n m : Nat) :
    Overlap (((streamExtension t D hD).map n).toFun I) ((s.streamExtension.map m).toFun J) :=
  (RatioInterval.Sequence.common_inside oI oJ g).elim (fun _ hx =>
    have o := ((streamExtension t D hD).map n).ordered I oI i
    have p := (RatioInterval.mem_iff_of_ordered o).mp
      (partialSum_mem_streamExtension t hD oI i
        ((RatioInterval.mem_iff_of_ordered oI).mpr hx.left) (Nat.le_max_left n m))
    have q := s.partialSum_inside hx.right j (Nat.le_max_right n m)
    And.intro (FiniteRatio.le_trans p.left q.right) (FiniteRatio.le_trans q.left p.right))

/-- If `b` are the coefficients of the termwise derivative of the series `a` and both series have
uniform tail bounds on `D`, the series `a` is a primitive of the series `b` on `D`. -/
theorem UniformTail.primitive {a b : Nat → FiniteRatio} (d : IsDerivative b a) {D : RatioInterval}
    (t : UniformTail a D) (s : UniformTail b D) :
    s.streamExtension.Primitive t.streamExtension.value D :=
  fun x y l g n =>
    let J := (s.streamExtension.map n).toFun ⟨x, y⟩
    let p := coefficients a n.succ
    have hx : Inside (point x) D := And.intro g.left (FiniteRatio.le_trans l g.right)
    have hy : Inside (point y) D := And.intro (FiniteRatio.le_trans g.left l) g.right
    have oJ : Ordered J := (s.streamExtension.map n).ordered ⟨x, y⟩ l g
    have back : Equivalent (x.add (y.sub x)) y :=
      equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_cancel y x)
    have between {z : FiniteRatio} (hz : Mem z ⟨x, x.add (y.sub x)⟩) :
        Inside (point z) ⟨x, y⟩ :=
      have m := RatioInterval.mem_of_same (And.intro (equivalent_refl x) back) hz
      (RatioInterval.mem_iff_of_ordered (I := ⟨x, y⟩) l).mp m
    have increment : Mem ((partialSum a n.succ y).sub (partialSum a n.succ x))
        ((point (y.sub x)).mul J) :=
      RatioInterval.mem_congr
        (FiniteRatio.add_congr (RatioPolynomial.value_congr p back) (equivalent_refl _))
        (RatioPolynomial.increment_mem p (fun z hz =>
          RatioInterval.mem_congr (equivalent_symm (derivativeAt_coefficients d n z))
            ((RatioInterval.mem_iff_of_ordered oJ).mpr
              (s.partialSum_inside (between hz) g (Nat.le_refl n)))))
    have inside {z : FiniteRatio} (hz : Inside (point z) D) :
        Inside (point (partialSum a n.succ z)) (t.streamExtension.value z n) :=
      t.partialSum_inside (RatioInterval.inside_refl _) hz (Nat.le_succ n)
    have left := RatioInterval.inside_add (inside hy)
      (RatioInterval.inside_neg_iff.mpr (inside hx))
    have right := (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul _ _)).mp increment
    And.intro (FiniteRatio.le_trans left.left right.right)
      (FiniteRatio.le_trans right.left left.right)

/-- The integral of a power series with a uniform tail bound from `x` to `y` overlaps the difference
of the values of every series with that termwise derivative and a uniform tail bound. -/
theorem UniformTail.integral {a b : Nat → FiniteRatio} (d : IsDerivative b a) {D : RatioInterval}
    (t : UniformTail a D) (s : UniformTail b D) {x y : FiniteRatio} (l : Le x y)
    (g : Inside ⟨x, y⟩ D) :
    RatioInterval.Sequence.Overlap (s.streamExtension.integral x y)
      (t.streamExtension.difference y x) :=
  (UniformTail.primitive d t s).overlap_integral l g

end Omega.PowerSeries
