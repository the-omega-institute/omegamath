/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Order
public import OmegaMath.Calculus.Functions.Arctangent.Basic
public import OmegaMath.Calculus.Functions.Taylor.Comparison

/-!
Omega original.

The arctangent is strictly increasing. For rational numbers `s ≤ t` between `-m` and `m` the
difference `arctan t - arctan s` lies between `(t - s) / (1 + m²)` and `t - s`. Of two real numbers
one precedes the other exactly when their arctangents are in the same order, and two real numbers
are equal exactly when their arctangents are.
-/

noncomputable section

@[expose] public section

namespace Omega.Arctangent

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent Precedes AtMost const convergent_const left_inside)
open RatioInterval.Sequence (right_inside)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity)

variable {D E K : RatioInterval}

/-- The values of the arctangent at a rational number do not depend on the domain. -/
theorem overlap_arctan_value {x : FiniteRatio} (hD : Inside (point x) D)
    (hE : Inside (point x) E) :
    RatioInterval.Sequence.Overlap ((arctan D).value x) ((arctan E).value x) := fun n =>
  overlap_arctan D E (RatioInterval.ordered_point x) (RatioInterval.ordered_point x) hD hE
    ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x)) n n

/-- The number `1 + x²` grows with the absolute value of `x`. -/
theorem onePlus_le {x m : FiniteRatio} (h : Le x.abs m) : Le (onePlus x) (onePlus m) :=
  have hm := FiniteRatio.le_trans (FiniteRatio.abs_nonneg x) h
  FiniteRatio.add_le_add_left
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.abs_mul x x)) (equivalent_refl _)
      (FiniteRatio.mul_le_mul h h (FiniteRatio.abs_nonneg x) hm))) one

/-- If a function `F` with the derivative `f` has `c ≤ f` on `[s, t]`, then `F` grows by at least
`c (t - s)` from `s` to `t`. -/
theorem growth_ge {f F : StreamExtension D} {c s t : FiniteRatio} (l : Le s t)
    (h : f.Primitive F.value ⟨s, t⟩) (i : Inside ⟨s, t⟩ D)
    (b : ∀ u, Inside (point u) ⟨s, t⟩ → ∀ n, Le c (f.value u n).upper) :
    AtMost (const (c.mul (t.sub s)))
      (RatioInterval.Sequence.add (F.value t) (RatioInterval.Sequence.neg (F.value s))) :=
  fun n =>
    have line := StreamExtension.Primitive.difference_le l (inside_refl _) i
      (U := ((identity ⟨s, t⟩).smul c).value) (V := F.value)
      (F := (constant ⟨s, t⟩ one).smul c) (G := f)
      (fun _ hu => ((identity ⟨s, t⟩).smul c).convergent_value hu)
      (fun _ hu => F.convergent_value (inside_trans hu i))
      ((StreamExtension.primitive_identity ⟨s, t⟩).smul c
        (fun u _ _ => RatioInterval.ordered_point u)) h
      (fun u hu m => FiniteRatio.le_congr
        (equivalent_trans (equivalent_symm (rationalRingLaws.mul_one c))
          (equivalent_symm (Integral.point_mul_point c one).left)) (equivalent_refl _) (b u hu m)) n
    FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (equivalent_trans
      (FiniteRatio.add_congr (Integral.point_mul_point c t).left
        (FiniteRatio.neg_congr (Integral.point_mul_point c s).right))
      (equivalent_symm (FiniteRatio.mul_sub c t s)))) line

/-- If a function `F` with the derivative `f` has `f ≤ c` on `[s, t]`, then `F` grows by at most
`c (t - s)` from `s` to `t`. -/
theorem growth_le {f F : StreamExtension D} {c s t : FiniteRatio} (l : Le s t)
    (h : f.Primitive F.value ⟨s, t⟩) (i : Inside ⟨s, t⟩ D)
    (b : ∀ u, Inside (point u) ⟨s, t⟩ → ∀ n, Le (f.value u n).lower c) :
    AtMost (RatioInterval.Sequence.add (F.value t) (RatioInterval.Sequence.neg (F.value s)))
      (const (c.mul (t.sub s))) := fun n =>
  have step := growth_ge (f := f.neg) (F := F.neg) (c := c.neg) l h.neg i
    (fun u hu m => FiniteRatio.neg_le_neg (b u hu m)) n
  FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (FiniteRatio.neg_mul c (t.sub s))
    (equivalent_symm (rationalRingLaws.neg_add (F.value t n).lower (F.value s n).upper.neg)) step)

/-- If `F ≤ G` at the rational points of `D`, then `F ≤ G` at every sequence of ordered intervals
inside `D`. -/
theorem atMost_along {F G : StreamExtension D}
    (h : ∀ p, Inside (point p) D → AtMost (F.value p) (G.value p)) {x : Nat → RatioInterval}
    (ox : RatioInterval.Sequence.Ordered x) (hx : ∀ n, Inside (x n) D) :
    AtMost (F.along x) (G.along x) := fun n =>
  have i : Inside (point (x n).lower) (x n) := left_inside (ox n)
  have o := RatioInterval.ordered_point (x n).lower
  FiniteRatio.le_trans ((F.map n).inside _ _ o i (hx n)).left
    (FiniteRatio.le_trans (h _ (inside_trans i (hx n)) n) ((G.map n).inside _ _ o i (hx n)).right)

/-- If `F ≤ G` at the rational points of `D` between `a` and `b`, then `F ≤ G` at every sequence of
ordered intervals inside `D` that gives a number between `a` and `b`. The intervals themselves need
not lie between `a` and `b`. -/
theorem atMost_along_of_between {F G : StreamExtension D} {x : Nat → RatioInterval}
    {a b : FiniteRatio} (l : Le a b)
    (h : ∀ p, Inside (point p) D → Le a p → Le p b → AtMost (F.value p) (G.value p))
    (ox : RatioInterval.Sequence.Ordered x) (hx : ∀ n, Inside (x n) D) (ha : AtMost (const a) x)
    (hb : AtMost x (const b)) : AtMost (F.along x) (G.along x) := fun n =>
  let p := FiniteRatio.max a (x n).lower
  have i : Inside (point p) (x n) := And.intro (FiniteRatio.le_max_right _ _)
    (FiniteRatio.max_le (ha n) (ox n))
  have o := RatioInterval.ordered_point p
  FiniteRatio.le_trans ((F.map n).inside _ _ o i (hx n)).left
    (FiniteRatio.le_trans (h p (inside_trans i (hx n)) (FiniteRatio.le_max_left _ _)
      (FiniteRatio.max_le l (hb n)) n) ((G.map n).inside _ _ o i (hx n)).right)

/-- Comparison of functions by their derivatives: if `F(s) ≤ G(s)` and the derivative of `F` is at
most the derivative of `G` on `[s, t]`, then `F(t) ≤ G(t)`. -/
theorem atMost_of_derivative {f F : StreamExtension D} {g G : StreamExtension E}
    {s t : FiniteRatio} (l : Le s t) (h : f.Primitive F.value ⟨s, t⟩)
    (k : g.Primitive G.value ⟨s, t⟩) (i : Inside ⟨s, t⟩ D) (j : Inside ⟨s, t⟩ E)
    (b : ∀ u, Inside (point u) ⟨s, t⟩ → AtMost (f.value u) (g.value u))
    (start : AtMost (F.value s) (G.value s)) : AtMost (F.value t) (G.value t) :=
  let A : RatioInterval.Sequence.ConvergentSequence :=
    F.element (inside_trans (right_inside l) i)
  let A0 := F.element (inside_trans (left_inside l) i)
  let B := G.element (inside_trans (right_inside l) j)
  let B0 := G.element (inside_trans (left_inside l) j)
  let R := RatioInterval.Sequence.convergentRing
  have law := RatioInterval.Sequence.convergentRingLaws
  have cancel (X Y : RatioInterval.Sequence.ConvergentSequence) :
      RatioInterval.Sequence.Overlap (R.add (R.add X (R.neg Y)) Y).val X.val :=
    prove R law (.cons X (.cons Y (Variables.nil R))) ((e0.add e1.neg).add e1) e0 rfl
  have step : AtMost (RatioInterval.Sequence.add A.val (RatioInterval.Sequence.neg A0.val))
      (RatioInterval.Sequence.add B.val (RatioInterval.Sequence.neg B0.val)) :=
    StreamExtension.Primitive.difference_le l i j
      (fun _ hu => F.convergent_value (inside_trans hu i))
      (fun _ hu => G.convergent_value (inside_trans hu j)) h k b
  ((AtMost.of_overlap (RatioInterval.Sequence.overlap_symm (cancel A A0))).trans
    A.property.nested (R.add (R.add A (R.neg A0)) A0).property
    (R.add (R.add B (R.neg B0)) B0).property.nested (step.add start)).trans A.property.nested
    (R.add (R.add B (R.neg B0)) B0).property B.property.nested (AtMost.of_overlap (cancel B B0))

/-- For rational numbers `s ≤ t` with `|s| ≤ m` and `|t| ≤ m` the difference of the arctangents is
at least `(t - s) / (1 + m²)` and at most `t - s`. The two values may be computed on different
domains. -/
theorem arctan_difference {s t m : FiniteRatio} (hs : Inside (point s) D) (ht : Inside (point t) E)
    (l : Le s t) (ms : Le s.abs m) (mt : Le t.abs m) :
    And (AtMost (const ((onePlus m).inv.mul (t.sub s))) (RatioInterval.Sequence.add
        ((arctan E).value t) (RatioInterval.Sequence.neg ((arctan D).value s))))
      (AtMost (RatioInterval.Sequence.add ((arctan E).value t)
          (RatioInterval.Sequence.neg ((arctan D).value s))) (const (t.sub s))) :=
  let K : RatioInterval := ⟨s, t⟩
  have hs' : Inside (point s) K := left_inside l
  have ht' : Inside (point t) K := right_inside l
  have i := inside_refl K
  have near := RatioInterval.Sequence.overlap_add (overlap_arctan_value ht' ht)
    (RatioInterval.Sequence.overlap_neg (overlap_arctan_value hs' hs))
  have cK := ((arctan K).convergent_value ht').add ((arctan K).convergent_value hs').neg
  have n := (((arctan E).convergent_value ht).add ((arctan D).convergent_value hs).neg).nested
  have least := growth_ge l (primitive_arctan K) i (c := (onePlus m).inv) (fun u hu k =>
    FiniteRatio.le_trans (FiniteRatio.inv_le_inv_of_pos (onePlus_pos u)
      (onePlus_le (FiniteRatio.abs_le_between hu.left hu.right ms mt))) (hasValue_slope hu k).right)
  have most := growth_le l (primitive_arctan K) i (c := one) (fun u hu k =>
    FiniteRatio.le_trans (hasValue_slope hu k).left (FiniteRatio.le_trans
      (FiniteRatio.inv_le_inv_of_pos FiniteRatio.zero_lt_one (one_le_onePlus u))
      (FiniteRatio.le_refl one)))
  And.intro
    (least.trans (convergent_const _).nested cK n (AtMost.of_overlap near))
    ((AtMost.of_overlap (RatioInterval.Sequence.overlap_symm near)).trans n cK
      (convergent_const _).nested (fun k => FiniteRatio.le_trans (most k)
        (FiniteRatio.le_of_equivalent (FiniteRatio.one_mul _))))

/-- The arctangent keeps and reflects the strict order of real numbers: `x` precedes `y` exactly
when `arctan x` precedes `arctan y`. -/
theorem precedes_arctan_iff {x y : Nat → RatioInterval} (cx : Convergent x) (cy : Convergent y)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E) :
    Iff (Precedes ((arctan D).along x) ((arctan E).along y)) (Precedes x y) :=
  let M := FiniteRatio.max D.magnitude E.magnitude
  have bound {s : FiniteRatio} {I : RatioInterval} (oI : Ordered I) (hs : Inside (point s) I) :
      Le s.abs I.magnitude :=
    RatioInterval.abs_le_magnitude ((RatioInterval.mem_iff_of_ordered oI).mpr hs)
  have mx {s : FiniteRatio} {k : Nat} (hs : Inside (point s) (x k)) : Le s.abs M :=
    FiniteRatio.le_trans (bound (FiniteRatio.le_trans (hx k).left
        (FiniteRatio.le_trans (cx.ordered k) (hx k).right)) (inside_trans hs (hx k)))
      (FiniteRatio.le_max_left _ _)
  have my {t : FiniteRatio} {k : Nat} (ht : Inside (point t) (y k)) : Le t.abs M :=
    FiniteRatio.le_trans (bound (FiniteRatio.le_trans (hy k).left
        (FiniteRatio.le_trans (cy.ordered k) (hy k).right)) (inside_trans ht (hy k)))
      (FiniteRatio.le_max_right _ _)
  have atX {s : FiniteRatio} {k : Nat} (hs : Inside (point s) (x k)) :
      Inside ((arctan D).value s k) ((arctan D).along x k) :=
    ((arctan D).map k).inside _ _ (RatioInterval.ordered_point s) hs (hx k)
  have atY {t : FiniteRatio} {k : Nat} (ht : Inside (point t) (y k)) :
      Inside ((arctan E).value t k) ((arctan E).along y k) :=
    ((arctan E).map k).inside _ _ (RatioInterval.ordered_point t) ht (hy k)
  have rate : Lt zero (onePlus M).inv := FiniteRatio.inv_pos_iff.mpr (onePlus_pos M)
  Iff.intro
    (fun h => h.elim fun j hj =>
      have gap := FiniteRatio.sub_pos_iff.mpr hj
      RatioInterval.Sequence.precedes_of_gap_of_convergent cx cy gap (fun k =>
        let m := Nat.max j k
        let s := (x m).lower
        let t := (y m).upper
        have sm : Inside (point s) (x m) := left_inside (cx.ordered m)
        have tm : Inside (point t) (y m) := right_inside (cy.ordered m)
        have sj := inside_trans sm (cx.nested j m (Nat.le_max_left j k))
        have tj := inside_trans tm (cy.nested j m (Nat.le_max_left j k))
        have apart : Le (((arctan E).along y j).lower.sub ((arctan D).along x j).upper)
            (((arctan E).value t j).lower.sub ((arctan D).value s j).upper) :=
          FiniteRatio.add_le_add (atY tj).left (FiniteRatio.neg_le_neg (atX sj).right)
        have far : Lt zero (((arctan E).value t j).lower.sub ((arctan D).value s j).upper) :=
          FiniteRatio.lt_of_lt_of_le gap apart
        have l : Le s t := (FiniteRatio.le_total s t).elim (fun l => l) (fun l =>
          False.elim (FiniteRatio.lt_iff_not_le.mp far
            (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_trans
              (FiniteRatio.mul_nonneg (FiniteRatio.le_of_lt rate)
                (FiniteRatio.sub_nonneg_iff.mpr l))
              (FiniteRatio.le_trans ((arctan_difference (inside_trans tj (hy j))
                  (inside_trans sj (hx j)) l (my tj) (mx sj)).left j)
                (FiniteRatio.ge_of_equivalent (FiniteRatio.neg_sub _ _)))))))
        FiniteRatio.le_trans (FiniteRatio.add_le_add
            (cx.nested k m (Nat.le_max_right j k)).left
            (FiniteRatio.le_trans apart ((arctan_difference (inside_trans sj (hx j))
              (inside_trans tj (hy j)) l (mx sj) (my tj)).right j)))
          (FiniteRatio.le_trans (FiniteRatio.le_sub_iff_add_le.mp (FiniteRatio.le_refl _))
            (cy.nested k m (Nat.le_max_right j k)).right)))
    (fun h => h.elim fun j hj =>
      have gap := FiniteRatio.sub_pos_iff.mpr hj
      RatioInterval.Sequence.precedes_of_gap_of_convergent ((arctan D).convergent_along cx hx)
        ((arctan E).convergent_along cy hy) (FiniteRatio.mul_pos rate gap) (fun k =>
        let m := Nat.max j k
        let s := (x m).lower
        let t := (y m).upper
        have sm : Inside (point s) (x m) := left_inside (cx.ordered m)
        have tm : Inside (point t) (y m) := right_inside (cy.ordered m)
        have sj := inside_trans sm (cx.nested j m (Nat.le_max_left j k))
        have tj := inside_trans tm (cy.nested j m (Nat.le_max_left j k))
        have sk := inside_trans sm (cx.nested k m (Nat.le_max_right j k))
        have tk := inside_trans tm (cy.nested k m (Nat.le_max_right j k))
        have apart : Le ((y j).lower.sub (x j).upper) (t.sub s) :=
          FiniteRatio.add_le_add tj.left (FiniteRatio.neg_le_neg sj.right)
        have l : Le s t := FiniteRatio.sub_nonneg_iff.mp
          (FiniteRatio.le_trans (FiniteRatio.le_of_lt gap) apart)
        FiniteRatio.le_trans (FiniteRatio.add_le_add (atX sk).left (FiniteRatio.le_trans
            (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt rate) apart)
            ((arctan_difference (inside_trans sk (hx k)) (inside_trans tk (hy k)) l (mx sk)
              (my tk)).left k)))
          (FiniteRatio.le_trans (FiniteRatio.le_sub_iff_add_le.mp (FiniteRatio.le_refl _))
            (atY tk).right)))

/-- Two real numbers are equal exactly when their arctangents are equal: `arctan x` and `arctan y`
overlap at every level exactly when `x` and `y` do. -/
theorem overlap_arctan_iff {x y : Nat → RatioInterval} (cx : Convergent x) (cy : Convergent y)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E) :
    Iff (RatioInterval.Sequence.Overlap ((arctan D).along x) ((arctan E).along y))
      (RatioInterval.Sequence.Overlap x y) :=
  Iff.intro
    (fun h => RatioInterval.Sequence.overlap_iff_not_precedes.mpr (And.intro
      (fun p => (RatioInterval.Sequence.overlap_iff_not_precedes.mp h).left
        ((precedes_arctan_iff cx cy hx hy).mpr p))
      (fun p => (RatioInterval.Sequence.overlap_iff_not_precedes.mp h).right
        ((precedes_arctan_iff cy cx hy hx).mpr p))))
    (fun h n => overlap_arctan D E (cx.ordered n) (cy.ordered n) (hx n) (hy n) (h n) n n)

/-- The arctangent of a rational number is smaller than the arctangent of every larger one. -/
theorem arctan_strict {s t : FiniteRatio} (hs : Inside (point s) D) (ht : Inside (point t) E) :
    Iff (Precedes ((arctan D).value s) ((arctan E).value t)) (Lt s t) :=
  Iff.trans (precedes_arctan_iff (convergent_const s) (convergent_const t) (fun _ => hs)
    (fun _ => ht)) RatioInterval.Sequence.precedes_const_iff

end Omega.Arctangent
