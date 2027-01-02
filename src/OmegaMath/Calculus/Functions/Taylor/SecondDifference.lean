/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Taylor.Remainder

/-!
Omega original.

The central second difference `F(x + h) + F(x - h) - 2 F(x)` of a stream function with four
successive derivatives. It differs from `h² F''(x)` by an element of `(h⁴ / 12) J` for every
interval `J` that contains the values of the fourth derivative between `x - h` and `x + h`. For
`h ≠ 0` the second difference divided by `h²` differs from `F''(x)` by at most `M h² / 12`, where
`M` bounds the fourth derivative between `x - h` and `x + h`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6)
open FiniteRatio (Le Lt Equivalent zero one natDiv equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap Mem Same point ball inside_trans inside_refl same_symm
  same_trans same_refl)
open RatioInterval.Sequence (Convergent Nested left_inside right_inside)
open RatioPolynomial (ratios ratiosLaws intervalPow)
open JetSeq (factorial)

namespace StreamExtension

variable {D K : RatioInterval}

/-- The central second difference `F(x + h) + F(x - h) - 2 F(x)`, at every level. -/
def secondDifference (F : StreamExtension D) (x h : FiniteRatio) : Nat → RatioInterval :=
  fun m => ((F.value (x.add h) m).add (F.value (x.sub h) m)).add
    ((F.value x m).add (F.value x m)).neg

/-- The central second difference is an ordered nested sequence of intervals with arbitrarily small
widths. -/
theorem convergent_secondDifference (F : StreamExtension D) {x h : FiniteRatio}
    (hx : Inside (point x) D) (hl : Inside (point (x.sub h)) D)
    (hu : Inside (point (x.add h)) D) : Convergent (F.secondDifference x h) :=
  ((F.convergent_value hu).add (F.convergent_value hl)).add
    ((F.convergent_value hx).add (F.convergent_value hx)).neg

/-- Points of the coefficients give a point of the interval Taylor polynomial. -/
theorem mem_taylorSum (G : Nat → StreamExtension D) (n m : Nat) {x h : FiniteRatio}
    {f : Nat → FiniteRatio} (hf : ∀ k, Mem (f k) ((G k).value x m)) :
    Mem (ratios.sum (fun k => (f k).mul (ratios.pow h k)) n)
      (taylorSum G n m (point x) (point h)) :=
  Nat.rec (motive := fun n => Mem (ratios.sum (fun k => (f k).mul (ratios.pow h k)) n)
      (taylorSum G n m (point x) (point h))) (RatioInterval.mem_point zero)
    (fun k ih => RatioInterval.mem_add_of_ordered (ordered_taylorSum G k m (point x) (point h))
      (RatioInterval.ordered_mul _ _) ih (RatioInterval.mem_mul (hf k)
        (RatioInterval.mem_of_same (same_symm (intervalPow_point h k))
          (RatioInterval.mem_point _)))) n

/-- The point `x` lies between `x - h` and `x + h`, whatever the sign of `h`. -/
theorem mem_centre (x h : FiniteRatio) : Mem x ⟨x.sub h, x.add h⟩ :=
  have shift {s t : FiniteRatio} (k : Le s t) : Le (x.add s) (x.add t) :=
    FiniteRatio.add_le_add_left k x
  have base : Equivalent (x.add zero) x := rationalRingLaws.add_zero x
  RatioInterval.mem_iff.mpr ((FiniteRatio.le_total zero h).elim
    (fun k => Or.inl (And.intro
      (FiniteRatio.le_congr (equivalent_refl _) base (shift (FiniteRatio.neg_nonpos k)))
      (FiniteRatio.le_congr base (equivalent_refl _) (shift k))))
    (fun k => Or.inr (And.intro
      (FiniteRatio.le_congr (equivalent_refl _) base (shift k))
      (FiniteRatio.le_congr base (equivalent_refl _) (shift (FiniteRatio.neg_nonneg k))))))

private theorem inside_centre {x h : FiniteRatio} (hl : Inside (point (x.sub h)) K)
    (hu : Inside (point (x.add h)) K) : Inside (point x) K :=
  have o : Ordered K := FiniteRatio.le_trans hl.left hl.right
  (RatioInterval.mem_iff_of_ordered o).mp (RatioInterval.mem_of_between
    ((RatioInterval.mem_iff_of_ordered o).mpr hl) ((RatioInterval.mem_iff_of_ordered o).mpr hu)
    (mem_centre x h))

private theorem overlap_errors {G : Nat → StreamExtension D} {x h : FiniteRatio}
    (hx : Inside (point x) D) (hl : Inside (point (x.sub h)) D)
    (hu : Inside (point (x.add h)) D) :
    let four := Nat.zero.succ.succ.succ.succ
    let second := (G Nat.zero.succ.succ).value x
    RatioInterval.Sequence.Overlap
      (fun m => ((G Nat.zero).secondDifference x h m).add
        ((point (h.mul h)).mul ((second m).add (second m))).neg)
      (RatioInterval.Sequence.add (taylorError G four x h) (taylorError G four x h.neg)) :=
  fun m =>
    let four := Nat.zero.succ.succ.succ.succ
    let f : Nat → FiniteRatio := fun k => ((G k).value x m).lower
    let a := ((G Nat.zero).value (x.add h) m).lower
    let b := ((G Nat.zero).value (x.sub h) m).lower
    have low (I : RatioInterval) : Mem I.lower I := RatioInterval.mem_lower I
    have ov {k : Nat} : Ordered ((G k).value x m) := (G k).ordered_value hx m
    have ou := (G Nat.zero).ordered_value hu m
    have ol := (G Nat.zero).ordered_value hl m
    have neg {r : FiniteRatio} {I : RatioInterval} (i : Mem r I) : Mem r.neg I.neg :=
      RatioInterval.mem_neg_iff.mpr i
    have on {I : RatioInterval} (o : Ordered I) : Ordered I.neg :=
      (RatioInterval.ordered_neg_iff I).mpr o
    have sums (s : FiniteRatio) : Mem (ratios.sum (fun k => (f k).mul (ratios.pow s k)) four)
        (taylorSum G four m (point x) (point s)) := mem_taylorSum G four m (fun _ => low _)
    have ot (s : FiniteRatio) : Ordered (taylorSum G four m (point x) (point s)).neg :=
      on (ordered_taylorSum G four m _ _)
    have ring : Equivalent
        ((a.add (ratios.sum (fun k => (f k).mul (ratios.pow h k)) four).neg).add
          (b.add (ratios.sum (fun k => (f k).mul (ratios.pow h.neg k)) four).neg))
        (((a.add b).add ((f Nat.zero).add (f Nat.zero)).neg).add
          ((h.mul h).mul ((f Nat.zero.succ.succ).add (f Nat.zero.succ.succ))).neg) :=
      prove rationalRing rationalRingLaws
        (.cons (f Nat.zero) (.cons (f Nat.zero.succ) (.cons (f Nat.zero.succ.succ)
          (.cons (f Nat.zero.succ.succ.succ) (.cons h (.cons a (.cons b
            (Variables.nil rationalRing))))))))
        (.add
          (.add e5 (.neg (.add (.add (.add (.add .zero (.mul e0 .one)) (.mul e1 (.mul e4 .one)))
            (.mul e2 (.mul e4 (.mul e4 .one)))) (.mul e3 (.mul e4 (.mul e4 (.mul e4 .one)))))))
          (.add e6 (.neg (.add (.add (.add (.add .zero (.mul e0 .one))
            (.mul e1 (.mul (.neg e4) .one))) (.mul e2 (.mul (.neg e4) (.mul (.neg e4) .one))))
            (.mul e3 (.mul (.neg e4) (.mul (.neg e4) (.mul (.neg e4) .one))))))))
        (.add (.add (.add e5 e6) (.neg (.add e0 e0)))
          (.neg (.mul (.mul e4 e4) (.add e2 e2)))) rfl
    have o₂ := RatioInterval.ordered_add (ov (k := Nat.zero)) (ov (k := Nat.zero))
    have osum := RatioInterval.ordered_add ou ol
    RatioInterval.overlap_of_mem
      (RatioInterval.ordered_add (RatioInterval.ordered_add osum (on o₂))
        (on (RatioInterval.ordered_mul _ _)))
      (RatioInterval.ordered_add (RatioInterval.ordered_add ou (ot h))
        (RatioInterval.ordered_add ol (ot h.neg)))
      (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_add osum (on o₂))
        (on (RatioInterval.ordered_mul _ _))
        (RatioInterval.mem_add_of_ordered osum (on o₂)
          (RatioInterval.mem_add_of_ordered ou ol (low _) (low _))
          (neg (RatioInterval.mem_add_of_ordered ov ov (low _) (low _))))
        (neg (RatioInterval.mem_mul (RatioInterval.mem_point _)
          (RatioInterval.mem_add_of_ordered ov ov (low _) (low _)))))
      (RatioInterval.mem_congr ring
        (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_add ou (ot h))
          (RatioInterval.ordered_add ol (ot h.neg))
          (RatioInterval.mem_add_of_ordered ou (ot h) (low _) (neg (sums h)))
          (RatioInterval.mem_add_of_ordered ol (ot h.neg) (low _) (neg (sums h.neg)))))

/-- The central second difference with divided derivatives. Let `G 0, …, G 4` be the divided
derivatives of `G 0` on `K` and let `J` contain the values of `G 4` between `x - h` and `x + h`.
Then `G 0 (x + h) + G 0 (x - h) - 2 G 0 (x)` differs from `2 h² G 2 (x)` by an element of
`h⁴ (J + J)`. -/
theorem overlap_secondDifference_sub {G : Nat → StreamExtension D} (hK : Inside K D)
    (c : DividedDerivatives G Nat.zero.succ.succ.succ.succ K) {x h : FiniteRatio}
    (hl : Inside (point (x.sub h)) K) (hu : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ → ∀ i,
      Overlap ((G Nat.zero.succ.succ.succ.succ).value y i) J) (m : Nat) :
    let second := (G Nat.zero.succ.succ).value x m
    Overlap (((G Nat.zero).secondDifference x h m).add
        ((point (h.mul h)).mul (second.add second)).neg)
      ((point ((h.mul h).mul (h.mul h))).mul (J.add J)) :=
  let four := Nat.zero.succ.succ.succ.succ
  let I : RatioInterval := ⟨x.sub h, x.add h⟩
  let R := (point ((h.mul h).mul (h.mul h))).mul J
  have hx := inside_centre hl hu
  have ix := inside_trans hx hK
  have il := inside_trans hl hK
  have iu := inside_trans hu hK
  have oJ : Ordered J := ordered_of_overlap (G four) ix (g x (mem_centre x h))
  have second := (G Nat.zero.succ.succ).convergent_value ix
  have up (i : Nat) : Overlap (taylorError G four x h i) R :=
    RatioInterval.overlap_congr (same_refl _) (RatioInterval.mul_congr
        (RatioInterval.Sequence.point_congr (prove rationalRing rationalRingLaws
          (.cons h (Variables.nil rationalRing))
          (.mul e0 (.mul e0 (.mul e0 (.mul e0 .one)))) (.mul (.mul e0 e0) (.mul e0 e0)) rfl))
        (same_refl _))
      (overlap_taylorError four hK c hx hu (fun y hy => g y (RatioInterval.mem_of_between
        (mem_centre x h) (RatioInterval.mem_upper I) hy)) i)
  have down (i : Nat) : Overlap (taylorError G four x h.neg i) R :=
    RatioInterval.overlap_congr (same_refl _) (RatioInterval.mul_congr
        (RatioInterval.Sequence.point_congr (prove rationalRing rationalRingLaws
          (.cons h (Variables.nil rationalRing))
          (.mul (.neg e0) (.mul (.neg e0) (.mul (.neg e0) (.mul (.neg e0) .one))))
          (.mul (.mul e0 e0) (.mul e0 e0)) rfl))
        (same_refl _))
      (overlap_taylorError four hK c hx hl (fun y hy => g y (RatioInterval.mem_of_between
        (mem_centre x h) (RatioInterval.mem_lower I) hy)) i)
  RatioInterval.Sequence.overlap_trans_of_convergent
    (I := fun m => ((G Nat.zero).secondDifference x h m).add
      ((point (h.mul h)).mul (((G Nat.zero.succ.succ).value x m).add
        ((G Nat.zero.succ.succ).value x m))).neg)
    (J := RatioInterval.Sequence.add (taylorError G four x h) (taylorError G four x h.neg))
    (K := fun _ => (point ((h.mul h).mul (h.mul h))).mul (J.add J))
    ((convergent_secondDifference (G Nat.zero) ix il iu).add
      ((RatioInterval.Sequence.convergent_const (h.mul h)).mul (second.add second)).neg).nested
    ((convergent_taylorError G four ix iu).add (convergent_taylorError G four ix il))
    (fun _ _ _ => inside_refl _) (overlap_errors ix il iu)
    (fun i => RatioInterval.overlap_congr (same_refl _)
      (same_symm (RatioInterval.point_mul_add _ oJ oJ))
      (RatioInterval.overlap_add (up i) (down i))) m

/-- For `h ≠ 0`, under the same hypotheses, the second difference divided by `h²` differs from
`2 G 2 (x)`, the ordinary second derivative, by an element of `h² (J + J)`. -/
theorem overlap_secondDifference_div {G : Nat → StreamExtension D} (hK : Inside K D)
    (c : DividedDerivatives G Nat.zero.succ.succ.succ.succ K) {x h : FiniteRatio}
    (hh : Not (Equivalent h zero)) (hl : Inside (point (x.sub h)) K)
    (hu : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x.sub h, x.add h⟩ → ∀ i,
      Overlap ((G Nat.zero.succ.succ.succ.succ).value y i) J) (m : Nat) :
    let second := (G Nat.zero.succ.succ).value x m
    Overlap (((point (h.mul h).inv).mul ((G Nat.zero).secondDifference x h m)).add
        (second.add second).neg)
      ((point (h.mul h)).mul (J.add J)) :=
  let s := h.mul h
  let second := (G Nat.zero.succ.succ).value x m
  have hx := inside_centre hl hu
  have ix := inside_trans hx hK
  have hs : Not (Equivalent s zero) := fun e => (FiniteRatio.mul_eq_zero_iff.mp e).elim hh hh
  have o₂ : Ordered (second.add second) :=
    have o := (G Nat.zero.succ.succ).ordered_value ix m
    RatioInterval.ordered_add o o
  have osd : Ordered ((G Nat.zero).secondDifference x h m) :=
    (convergent_secondDifference (G Nat.zero) ix (inside_trans hl hK)
      (inside_trans hu hK)).ordered m
  have cancel : Equivalent (s.inv.mul s) one :=
    equivalent_trans (FiniteRatio.mul_comm _ _) (FiniteRatio.mul_inv_cancel_of_ne hs)
  have unit : Same ((point s.inv).mul ((point s).mul (second.add second))) (second.add second) :=
    same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
      (same_trans (RatioInterval.mul_congr (same_trans (point_mul_point _ _)
        (RatioInterval.Sequence.point_congr cancel)) (same_refl _))
        ((RatioInterval.one_mul_iff _).mpr o₂))
  RatioInterval.overlap_congr
    (same_trans (RatioInterval.point_mul_add s.inv osd
        ((RatioInterval.ordered_neg_iff _).mpr (RatioInterval.ordered_mul _ _)))
      (RatioInterval.add_congr (same_refl _) (same_trans (RatioInterval.mul_neg _ _)
        (RatioInterval.neg_congr unit))))
    (same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
      (RatioInterval.mul_congr (same_trans (point_mul_point _ _)
        (RatioInterval.Sequence.point_congr (FiniteRatio.inv_mul_cancel_left hs s)))
          (same_refl _)))
    (RatioInterval.overlap_mul ((RatioInterval.overlap_self_iff _).mpr
      (RatioInterval.ordered_point s.inv)) (overlap_secondDifference_sub hK c hl hu g m))

end StreamExtension

end Omega.Integral
