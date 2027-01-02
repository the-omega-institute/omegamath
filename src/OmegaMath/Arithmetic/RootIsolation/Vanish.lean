/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Basic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.PolynomialRoot
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Overlap
public import OmegaMath.Data.FiniteRatio.CeilLog

/-!
Omega original.

A real number is a root of a polynomial with rational coefficients exactly when the values of the
polynomial at the rational points of its enclosures become arbitrarily small. Hence the property
depends only on the real number, and on an interval where the polynomial is strictly monotone at
the rational points any two roots agree. A strict change of sign across a rational interval gives
a root inside it by bisection.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero one dyadic ceilLog2 bySign)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Mem Inside point Rises SignChange StrictlyIncreasing StrictlyDecreasing
  mem_iff_of_ordered mem_of_inside mem_lower mem_upper inside_trans)
open RatioInterval.Sequence (IsDyadic Ordered Nested Overlap sample shift bisect)

/-! ### Small values -/

/-- A ratio that is at most every positive ratio is at most zero. -/
theorem le_zero_of_forall_pos {c : FiniteRatio} (h : ∀ ε, Lt zero ε → Le c ε) : Le c zero :=
  (FiniteRatio.lt_or_le zero c).elim
    (fun l => False.elim (lt_iff_not_le.mp (FiniteRatio.half_pos l)
      (FiniteRatio.le_of_add_le_add_left (z := c.half) (FiniteRatio.le_congr
        (equivalent_symm (FiniteRatio.half_add_half c))
        (equivalent_symm (rationalRingLaws.add_zero c.half)) (h c.half (FiniteRatio.half_pos l))))))
    (fun l => l)

/-- The sum of two nonnegative ratios is nonnegative. -/
theorem add_nonneg {a b : FiniteRatio} (ha : Le zero a) (hb : Le zero b) : Le zero (a.add b) :=
  FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
    (FiniteRatio.add_le_add ha hb)

/-- The function `f` tends to zero along `x`: for every positive `ε`, from some level on, `|f|` is
at most `ε` at every rational point of the interval. -/
def Vanishes (f : FiniteRatio → FiniteRatio) (x : Nat → RatioInterval) : Prop :=
  ∀ ε, Lt zero ε → Exists (fun N => ∀ k, Nat.le N k → ∀ y, Mem y (x k) → Le (f y).abs ε)

/-- A function and its negative tend to zero along the same sequences. -/
theorem Vanishes.neg {f : FiniteRatio → FiniteRatio} {x : Nat → RatioInterval}
    (h : Vanishes f x) : Vanishes (fun y => (f y).neg) x :=
  fun ε hε => (h ε hε).elim (fun N hN => Exists.intro N (fun k hk y hy =>
    FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_neg (f y))) (equivalent_refl ε)
      (hN k hk y hy)))

/-- In an interval that contains zero, the absolute value of every point is at most the width. -/
theorem abs_le_of_zero_mem {I : RatioInterval} {v ε : FiniteRatio}
    (hv : And (Le I.lower v) (Le v I.upper)) (hz : And (Le I.lower zero) (Le zero I.upper))
    (w : Le I.width.abs ε) : Le v.abs ε :=
  have wide : Le (I.upper.sub I.lower) ε := FiniteRatio.le_trans (FiniteRatio.le_abs_self _) w
  FiniteRatio.abs_le_iff.mpr (And.intro
    (FiniteRatio.le_trans (FiniteRatio.neg_le_neg wide)
      (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.neg_sub I.upper I.lower))
        (rationalRingLaws.add_zero v)
        (FiniteRatio.add_le_add hv.left (FiniteRatio.neg_nonpos hz.right))))
    (FiniteRatio.le_trans (FiniteRatio.le_congr (rationalRingLaws.add_zero v) (equivalent_refl _)
      (FiniteRatio.add_le_add hv.right (FiniteRatio.neg_nonneg hz.left))) wide))

/-- Along a real root of `p` the values of `p` at rational points tend to zero. -/
theorem IsRoot.vanishes {p : List FiniteRatio} {x : Nat → RatioInterval} (h : IsRoot p x) :
    Vanishes (value p) x := fun ε hε =>
  let s := evaluationShift p x
  let N := ε.denPred.add s
  have o : Ordered (evaluate p x) := fun k => ordered_horner p (x k)
  have n := nested_evaluate p h.isDyadic.ordered h.isDyadic.nested
  have rate := (isDyadic_horner_evaluationShift p h.isDyadic).rate ε.denPred
  Exists.intro N (fun k hk _ hy =>
    abs_le_of_zero_mem ((mem_iff_of_ordered (o k)).mp (value_mem_horner p hy)) (h.zero k)
      (FiniteRatio.le_trans (RatioInterval.Sequence.abs_width_antitone o n hk)
        (FiniteRatio.le_trans rate (FiniteRatio.dyadic_le_of_pos hε))))

/-- At a rational point of an enclosure of a real root of `p`, the absolute value of `p` is at most
the width of the interval value of `p`, which tends to zero at the dyadic rate after the computed
shift. -/
theorem IsRoot.abs_value_le_width {p : List FiniteRatio} {x : Nat → RatioInterval} (h : IsRoot p x)
    (k : Nat) {y : FiniteRatio} (hy : Mem y (x k)) :
    And (Le (value p y).abs (evaluate p x k).width.abs)
      (Le (evaluate p x (k.add (evaluationShift p x))).width.abs (dyadic k)) :=
  And.intro (abs_le_of_zero_mem ((mem_iff_of_ordered (ordered_horner p (x k))).mp
      (value_mem_horner p hy)) (h.zero k) (FiniteRatio.le_refl _))
    ((isDyadic_horner_evaluationShift p h.isDyadic).rate k)

/-- If beyond every level there is a lower endpoint at which `|p|` is as small as desired, the
sequence is a real root of `p`. -/
theorem isRoot_of_small {p : List FiniteRatio} {x : Nat → RatioInterval} (hx : IsDyadic x)
    (h : ∀ ε, Lt zero ε → ∀ N, Exists (fun k => And (Nat.le N k)
      (Le (value p (x k).lower).abs ε))) : IsRoot p x :=
  have inside : ∀ k m, Nat.le k m → And (Le (horner p (x k)).lower (value p (x m).lower))
      (Le (value p (x m).lower) (horner p (x k)).upper) := fun k m l =>
    (mem_iff_of_ordered (ordered_horner p (x k))).mp (value_mem_horner p
      (mem_of_inside (hx.ordered m) (hx.nested k m l) (mem_lower (x m))))
  IsRoot.mk hx (fun k => And.intro
    (le_zero_of_forall_pos (fun ε hε => (h ε hε k).elim (fun m hm =>
      FiniteRatio.le_trans (inside k m hm.left).left
        (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) hm.right))))
    (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm FiniteRatio.neg_zero)
      (le_zero_of_forall_pos (fun ε hε => (h ε hε k).elim (fun m hm =>
        FiniteRatio.le_trans (FiniteRatio.neg_le_neg (inside k m hm.left).right)
          (FiniteRatio.le_trans (FiniteRatio.neg_le_abs _) hm.right)))))))

/-- The real roots of `p` are the ordered nested sequences at the dyadic rate along which the values
of `p` at rational points tend to zero. -/
theorem isRoot_iff_vanishes {p : List FiniteRatio} {x : Nat → RatioInterval} :
    Iff (IsRoot p x) (And (IsDyadic x) (Vanishes (value p) x)) :=
  Iff.intro (fun h => And.intro h.isDyadic h.vanishes)
    (fun h => isRoot_of_small h.left (fun ε hε N => (h.right ε hε).elim (fun M hM =>
      Exists.intro (Nat.max N M) (And.intro (Nat.le_max_left N M)
        (hM _ (Nat.le_max_right N M) _ (mem_lower _))))))

/-- Whether a sequence is a real root of `p` depends only on the real number: a sequence at the
dyadic rate that overlaps a real root at every level is a real root. -/
theorem IsRoot.congr {p : List FiniteRatio} {x y : Nat → RatioInterval} (hx : IsRoot p x)
    (hy : IsDyadic y) (h : Overlap x y) : IsRoot p y :=
  let s := evaluationShift p x
  have nx := nested_evaluate p hx.isDyadic.ordered hx.isDyadic.nested
  have ny := nested_evaluate p hy.ordered hy.nested
  have nz := (RatioInterval.Sequence.isDyadic_const FiniteRatio.zero).nested
  IsRoot.mk hy (RatioInterval.Sequence.overlap_trans ny
    (isDyadic_horner_evaluationShift p hx.isDyadic).rate nz
    (RatioInterval.Sequence.overlap_sample ny nx
      (RatioInterval.Sequence.overlap_symm (overlap_evaluate p h)) (fun k => k) (shift s))
    (RatioInterval.Sequence.overlap_sample nx nz hx.zero (shift s) (fun k => k)))

/-! ### At most one root where the polynomial is strictly monotone -/

private theorem lower_le_upper {f : FiniteRatio → FiniteRatio} {x y : Nat → RatioInterval}
    {K : RatioInterval} {N : Nat} (inc : StrictlyIncreasing f K) (ox : Ordered x) (nx : Nested x)
    (oy : Ordered y) (ny : Nested y) (ix : Inside (x N) K) (iy : Inside (y N) K)
    (vx : Vanishes f x) (vy : Vanishes f y) (k : Nat) : Le (x k).lower (y k).upper :=
  let m := Nat.max k N
  let a := (y m).upper
  let b := (x m).lower
  have insideX : ∀ j, Nat.le N j → Mem (x j).lower K := fun j hj =>
    mem_of_inside (ox j) (inside_trans (nx N j hj) ix) (mem_lower _)
  have insideY : ∀ j, Nat.le N j → Mem (y j).upper K := fun j hj =>
    mem_of_inside (oy j) (inside_trans (ny N j hj) iy) (mem_upper _)
  have hN : Nat.le N m := Nat.le_max_right k N
  have flat : Le (f b) (f a) := FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_of_neg_le_neg
    (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.neg_sub (f a) (f b)))
      (equivalent_symm FiniteRatio.neg_zero)
      (le_zero_of_forall_pos (fun ε hε =>
        (vx ε.half (FiniteRatio.half_pos hε)).elim (fun P hP =>
          (vy ε.half (FiniteRatio.half_pos hε)).elim (fun Q hQ =>
            let j := Nat.max (Nat.max P Q) m
            have hm : Nat.le m j := Nat.le_max_right _ _
            have hj : Nat.le N j := Nat.le_trans hN hm
            have up : Le (f b) ε.half := FiniteRatio.le_trans
              ((inc b (x j).lower (insideX m hN) (insideX j hj)).mp (nx m j hm).left)
              (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
                (hP j (Nat.le_trans (Nat.le_max_left P Q) (Nat.le_max_left _ m)) _ (mem_lower _)))
            have down : Le (f a).neg ε.half := FiniteRatio.le_trans
              (FiniteRatio.neg_le_neg
                ((inc (y j).upper a (insideY j hj) (insideY m hN)).mp (ny m j hm).right))
              (FiniteRatio.le_trans (FiniteRatio.neg_le_abs _)
                (hQ j (Nat.le_trans (Nat.le_max_right P Q) (Nat.le_max_left _ m)) _ (mem_upper _)))
            FiniteRatio.le_trans (FiniteRatio.add_le_add up down)
              (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε))))))))
  have hk : Nat.le k m := Nat.le_max_left k N
  FiniteRatio.le_trans (nx k m hk).left (FiniteRatio.le_trans
    ((inc b a (insideX m hN) (insideY m hN)).mpr flat) (ny k m hk).right)

/-- Let `f` be strictly monotone at the rational points of `K` and tend to zero along two ordered
nested sequences that enter `K`. Then the sequences overlap at every level. No lower bound for the
slope of `f` is needed. -/
theorem overlap_of_vanishes {f : FiniteRatio → FiniteRatio} {x y : Nat → RatioInterval}
    {K : RatioInterval} {M N : Nat} (mono : Or (StrictlyIncreasing f K) (StrictlyDecreasing f K))
    (ox : Ordered x) (nx : Nested x) (oy : Ordered y) (ny : Nested y) (ix : Inside (x M) K)
    (iy : Inside (y N) K) (vx : Vanishes f x) (vy : Vanishes f y) : Overlap x y :=
  let L := Nat.max M N
  have jx : Inside (x L) K := inside_trans (nx M L (Nat.le_max_left M N)) ix
  have jy : Inside (y L) K := inside_trans (ny N L (Nat.le_max_right M N)) iy
  mono.elim
    (fun inc k => And.intro (lower_le_upper inc ox nx oy ny jx jy vx vy k)
      (lower_le_upper inc oy ny ox nx jy jx vy vx k))
    (fun dec k =>
      have inc := RatioInterval.strictlyIncreasing_neg dec
      And.intro (lower_le_upper inc ox nx oy ny jx jy vx.neg vy.neg k)
        (lower_le_upper inc oy ny ox nx jy jx vy.neg vx.neg k))

/-- Two real roots of `p` whose enclosures enter an interval on which `p` is strictly monotone at
the rational points are equal as real numbers. -/
theorem IsRoot.overlap_of_strictlyMonotone {p : List FiniteRatio} {x y : Nat → RatioInterval}
    {K : RatioInterval} {M N : Nat}
    (mono : Or (StrictlyIncreasing (value p) K) (StrictlyDecreasing (value p) K))
    (hx : IsRoot p x) (hy : IsRoot p y) (ix : Inside (x M) K) (iy : Inside (y N) K) :
    Overlap x y :=
  overlap_of_vanishes mono hx.isDyadic.ordered hx.isDyadic.nested hy.isDyadic.ordered
    hy.isDyadic.nested ix iy hx.vanishes hy.vanishes

/-! ### The root in an interval with a strict change of sign -/

/-- Between the two endpoints `f` passes from strictly negative to strictly positive or from
strictly positive to strictly negative. -/
def StrictSignChange (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : Prop :=
  Or (And (Lt (f I.lower) zero) (Lt zero (f I.upper)))
    (And (Lt zero (f I.lower)) (Lt (f I.upper) zero))

/-- A strict change of sign is a change of sign. -/
theorem StrictSignChange.signChange {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : StrictSignChange f I) : SignChange f I :=
  h.elim (fun g => Or.inl (And.intro g.left.left g.right.left))
    (fun g => Or.inr (And.intro g.left.left g.right.left))

/-- The function `f`, or its negative when `f` is at least zero at the lower endpoint of `I`. -/
def orient (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : FiniteRatio → FiniteRatio :=
  fun y => bySign (f I.lower).num (f y).neg (f y)

private theorem orient_cases (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    Or (And (Le zero (f I.lower)) (Eq (orient f I) (fun y => (f y).neg)))
      (And (Lt (f I.lower) zero) (Eq (orient f I) f)) :=
  have order := FiniteRatio.zero_le_iff_num_nonneg (x := f I.lower)
  Int.rec (motive := fun t => (Int.NonNeg t → Le zero (f I.lower)) →
      (Le zero (f I.lower) → Int.NonNeg t) →
      Or (And (Le zero (f I.lower)) (Eq (fun y => bySign t (f y).neg (f y)) (fun y => (f y).neg)))
        (And (Lt (f I.lower) zero) (Eq (fun y => bySign t (f y).neg (f y)) f)))
    (fun n l _ => Or.inl (And.intro (l (Int.NonNeg.mk n)) rfl))
    (fun n _ r => Or.inr (And.intro
      (lt_iff_not_le.mpr (fun l => Int.not_nonneg_negSucc n (r l))) rfl))
    (f I.lower).num order.mpr order.mp

/-- After orientation, a strict change of sign is a passage from below zero to above zero. -/
theorem rises_orient {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : StrictSignChange f I) : Rises (orient f I) I :=
  (orient_cases f I).elim
    (fun g => Eq.subst (motive := fun u => Rises u I) g.right.symm (h.elim
      (fun s => False.elim (lt_iff_not_le.mp s.left g.left))
      (fun s => And.intro (FiniteRatio.neg_nonpos s.left.left)
        (FiniteRatio.neg_nonneg s.right.left))))
    (fun g => Eq.subst (motive := fun u => Rises u I) g.right.symm (h.elim
      (fun s => And.intro s.left.left s.right.left)
      (fun s => False.elim (lt_iff_not_le.mp g.left s.left.left))))

private theorem signChange_of_orient {f : FiniteRatio → FiniteRatio} {I J : RatioInterval}
    (h : Rises (orient f I) J) : SignChange f J :=
  (orient_cases f I).elim
    (fun g => RatioInterval.signChange_of_neg
      (Eq.subst (motive := fun u => Rises u J) g.right h))
    (fun g => Or.inl (Eq.subst (motive := fun u => Rises u J) g.right h))

/-- The real number in `I` found by bisection of the change of sign of `p` across `I`, read from the
least level at which the width is at most one. That level is computed from the width with one
division and one binary logarithm. -/
def rootIn (p : List FiniteRatio) (I : RatioInterval) : Nat → RatioInterval :=
  sample (shift (ceilLog2 I.width)) (bisect (orient (value p) I) I)

/-- Every interval of the bisection lies inside the starting interval. -/
theorem rootIn_inside (p : List FiniteRatio) {I : RatioInterval} (o : RatioInterval.Ordered I)
    (k : Nat) : Inside (rootIn p I k) I :=
  RatioInterval.Sequence.bisect_inside _ o _

/-- Bisection of a strict change of sign of `p` across an ordered interval gives a real root
of `p`. -/
theorem isRoot_rootIn {p : List FiniteRatio} {I : RatioInterval} (o : RatioInterval.Ordered I)
    (h : StrictSignChange (value p) I) : IsRoot p (rootIn p I) :=
  IsRoot.mk
    (RatioInterval.Sequence.isDyadic_bisect _ o (FiniteRatio.le_twoPow_ceilLog2 _))
    (RatioInterval.Sequence.overlap_evaluate_zero (fun _ =>
      signChange_of_orient (RatioInterval.Sequence.rises_bisect (rises_orient h) _)))

end Omega.RatioPolynomial
