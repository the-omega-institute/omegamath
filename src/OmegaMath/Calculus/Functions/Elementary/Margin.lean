/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Domain
public import OmegaMath.Calculus.Functions.Elementary.Standard

/-!
Omega original.

The check of `1 / e` and of `√e`. The check of `1 / e` passes at some level exactly when the check
of `e` does and the absolute values of `e` on `D` have a positive lower bound; that they then all
have the same sign need not be assumed. The check of `√e` passes at some level exactly when the
check of `e` does and the values of `e` on `D` have a positive lower bound.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm)
open RatioInterval (Inside Ordered Overlap AvoidsZero point inside_trans inside_refl magnitude)
open RatioInterval (lowerHalf upperHalf midpoint_between)
open RatioInterval.Sequence (left_inside right_inside overlap_mono)
open Integral (StreamExtension refine span gap)

variable {D : RatioInterval}

private theorem avoidsZero_span {A B : RatioInterval} (a : AvoidsZero A) (b : AvoidsZero B)
    {p : FiniteRatio} (hA : Inside (point p) A) (hB : Inside (point p) B) :
    AvoidsZero (span A B) :=
  have clash {P : Prop} (h : Lt zero p) (g : Lt p zero) : P :=
    False.elim (FiniteRatio.lt_iff_not_le.mp h g.left)
  a.elim
    (fun pa => b.elim
      (fun pb => Or.inl (And.intro (FiniteRatio.min_elim (Lt zero) pa.left pb.left)
        (FiniteRatio.lt_of_lt_of_le pa.right (FiniteRatio.le_max_left _ _))))
      (fun nb => clash (FiniteRatio.lt_of_lt_of_le pa.left hA.left)
        (FiniteRatio.lt_of_le_of_lt hB.right nb.right)))
    (fun na => b.elim
      (fun pb => clash (FiniteRatio.lt_of_lt_of_le pb.left hB.left)
        (FiniteRatio.lt_of_le_of_lt hA.right na.right))
      (fun nb => Or.inr (And.intro
        (FiniteRatio.lt_of_le_of_lt (FiniteRatio.min_le_left _ _) na.left)
        (FiniteRatio.max_elim (fun t => Lt t zero) na.right nb.right))))

/-- If a monotone interval function avoids zero on all pieces of `I` of width at most `2 ^ -k` times
the width of `I`, then the joined interval avoids zero: neighbouring pieces have a common endpoint,
so the signs agree. -/
theorem avoidsZero_refine {F : Integral.IntervalMap D} (k : Nat) :
    ∀ I, Ordered I → Inside I D →
      (∀ P, Ordered P → Inside P I → Le P.width (I.width.mul (dyadic k)) →
        AvoidsZero (F.toFun P)) → AvoidsZero (refine F.toFun k I) :=
  Nat.rec (motive := fun k => ∀ I, Ordered I → Inside I D →
      (∀ P, Ordered P → Inside P I → Le P.width (I.width.mul (dyadic k)) →
        AvoidsZero (F.toFun P)) → AvoidsZero (refine F.toFun k I))
    (fun I o _ h => h I o (inside_refl I) (FiniteRatio.le_of_equivalent (equivalent_symm
      (FiniteRatio.equivalent_trans
        (FiniteRatio.mul_congr (equivalent_refl _) FiniteRatio.dyadic_zero)
        (rationalRingLaws.mul_one _)))))
    (fun k ih I o i h =>
      have low := Integral.lowerHalf_inside o
      have high := Integral.upperHalf_inside o
      have half {H : RatioInterval} (hH : And (Ordered H) (Inside H I))
          (w : Equivalent H.width I.width.half) : AvoidsZero (refine F.toFun k H) :=
        ih H hH.left (inside_trans hH.right i) (fun P oP iP lP =>
          h P oP (inside_trans iP hH.right) (FiniteRatio.le_trans lP
            (FiniteRatio.le_of_equivalent (FiniteRatio.equivalent_trans
              (FiniteRatio.mul_congr w (equivalent_refl _))
              (Integral.half_mul_dyadic I.width k)))))
      let m := I.midpoint
      let V := F.toFun (point m)
      have pm : Ordered (point m) := RatioInterval.ordered_point m
      have hm : Inside (point m) D :=
        inside_trans (right_inside low.left) (inside_trans low.right i)
      have inside_half {H : RatioInterval} (hH : And (Ordered H) (Inside H I))
          (j : Inside (point m) H) : Inside V (refine F.toFun k H) :=
        (Integral.exists_piece F.toFun k H hH.left m j).elim (fun P hP =>
          inside_trans (F.inside (point m) P pm hP.right.left
            (inside_trans hP.left.right (inside_trans hH.right i))) hP.right.right)
      have v : Inside (point V.lower) V := left_inside (F.ordered (point m) pm hm)
      avoidsZero_span (half low (RatioInterval.width_lowerHalf I))
        (half high (RatioInterval.width_upperHalf I))
        (inside_trans v (inside_half low (right_inside low.left)))
        (inside_trans v (inside_half high (left_inside high.left)))) k

/-- An ordered interval of magnitude at least `δ` and width less than `δ` avoids zero. -/
theorem avoidsZero_of_magnitude {V : RatioInterval} (o : Ordered V) {δ : FiniteRatio}
    (m : Le δ (magnitude V)) (w : Lt V.width δ) : AvoidsZero V :=
  (FiniteRatio.lt_or_le zero V.lower).elim
    (fun p => Or.inl (And.intro p (FiniteRatio.lt_of_lt_of_le p o)))
    (fun l => (FiniteRatio.lt_or_le V.upper zero).elim
      (fun n => Or.inr (And.intro (FiniteRatio.lt_of_le_of_lt o n) n))
      (fun u =>
        have low : Le V.lower.abs V.width :=
          FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_of_nonpos l))
            (rationalRingLaws.add_comm _ _) (FiniteRatio.le_congr
              (rationalRingLaws.add_zero _) (equivalent_refl _)
              (FiniteRatio.add_le_add_left u V.lower.neg))
        have high : Le V.upper.abs V.width :=
          FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_of_nonneg u))
            (equivalent_refl _) (FiniteRatio.le_congr (rationalRingLaws.add_zero _)
              (equivalent_refl _)
              (FiniteRatio.add_le_add_left (FiniteRatio.neg_nonneg l) V.upper))
        False.elim (FiniteRatio.lt_iff_not_le.mp w
          (FiniteRatio.le_trans m (FiniteRatio.max_le low high)))))

/-- An ordered interval that overlaps an interval `E` away from zero has at least the magnitude of
the gap between `E` and zero. -/
theorem gap_le_magnitude {E V : RatioInterval} (h : AvoidsZero E) (o : Ordered E)
    (g : Overlap V E) : Le (gap E) (magnitude V) :=
  have gl := Integral.gap_le_abs h (left_inside o)
  have gu := Integral.gap_le_abs h (right_inside o)
  h.elim
    (fun p => FiniteRatio.le_trans gl (FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg (FiniteRatio.le_of_lt p.left)))
      (FiniteRatio.le_trans g.right (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
        (FiniteRatio.le_max_right _ _)))))
    (fun n => FiniteRatio.le_trans gu (FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonpos (FiniteRatio.le_of_lt n.right)))
      (FiniteRatio.le_trans (FiniteRatio.neg_le_neg g.left) (FiniteRatio.le_trans
        (FiniteRatio.neg_le_abs _) (FiniteRatio.le_max_left _ _)))))

namespace Library

variable {L : Library}

/-- Let the function `s` of a library be defined exactly on the intervals that avoid zero. Then the
check of `s(e)` on `D` passes at some level exactly when the check of `e` does and the absolute
values of `e` at the rational points of `D` are all at least some `δ > 0`. -/
theorem exists_check_apply_iff_magnitude (s : L.Symbol)
    (t : ∀ E, Iff (Eq (L.test s E) Bool.true) (AvoidsZero E)) (o : Ordered D)
    {e : Expression L.Symbol} :
    Iff (Exists (fun k => Eq (L.check k D (.apply s e)) Bool.true))
      (And (Exists (fun k => Eq (L.check k D e) Bool.true))
        (Exists (fun δ => And (Lt zero δ) (∀ k, Eq (L.check k D e) Bool.true →
          ∀ x, Inside (point x) D → ∀ n, Le δ (magnitude ((L.value k D e).value x n)))))) :=
  Iff.intro
    (fun h => h.elim (fun k hk =>
      have p := Bool.and_parts hk
      let E := (L.value k D e).range k
      have a : AvoidsZero E := (t E).mp p.right
      And.intro (Exists.intro k p.left) (Exists.intro (gap E) (And.intro (Integral.gap_pos a)
        (fun _ hk' x hx n => gap_le_magnitude a ((L.value k D e).ordered_range k o)
          (((L.value k D e).staysIn_range k o).of_agree (inside_refl D) (inside_refl D)
            (agree_value o o (inside_refl D) (inside_refl D) e p.left hk') x hx n))))))
    (fun h => h.left.elim (fun _ h₀ => (check_eventually o h₀).elim (fun M hM =>
      h.right.elim (fun δ hδ =>
        (uniformRate_of_regular o (regular_of_check o e h₀) δ.half
          (FiniteRatio.half_pos hδ.left)).elim (fun η hη => hη.right.elim (fun N hN =>
          let k := Nat.max (Nat.max M N) (FiniteRatio.ceilLog2 (D.width.mul η.inv))
          have l₁ : Nat.le M k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          have l₂ : Nat.le N k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          let F := (L.value k D e).map k
          have small : Lt δ.half δ := FiniteRatio.lt_congr (equivalent_refl _)
            (FiniteRatio.half_add_half δ)
            (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos hδ.left) _)
          have away : AvoidsZero ((L.value k D e).range k) :=
            avoidsZero_refine (F := F) k D o (inside_refl D) (fun P oP iP w =>
              have hx := inside_trans (left_inside oP) iP
              have px := RatioInterval.ordered_point P.lower
              avoidsZero_of_magnitude (F.ordered P oP iP)
                (FiniteRatio.le_trans (hδ.right k (hM k l₁) P.lower hx k)
                  (RatioInterval.magnitude_le_of_inside (F.ordered _ px hx)
                    (F.inside (point P.lower) P px (left_inside oP) iP)))
                (FiniteRatio.lt_of_le_of_lt (hN k k P l₂ l₂ oP iP (FiniteRatio.le_trans w
                  (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left
                      (FiniteRatio.sub_nonneg_iff.mpr o)
                      (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right _ _)))
                    (FiniteRatio.mul_dyadic_ceilLog2_le D.width hη.left)))) small))
          Exists.intro k (Bool.and_join (hM k l₁) ((t _).mpr away))))))))

/-- Let the function `s` of a library be defined exactly on the intervals with positive endpoints.
Then the check of `s(e)` on `D` passes at some level exactly when the check of `e` does and the
values of `e` at the rational points of `D` are all at least some `δ > 0`. -/
theorem exists_check_apply_iff_pos (s : L.Symbol)
    (t : ∀ E, Iff (Eq (L.test s E) Bool.true) (And (Lt zero E.lower) (Lt zero E.upper)))
    (o : Ordered D) {e : Expression L.Symbol} :
    Iff (Exists (fun k => Eq (L.check k D (.apply s e)) Bool.true))
      (And (Exists (fun k => Eq (L.check k D e) Bool.true))
        (Exists (fun δ => And (Lt zero δ) (∀ k, Eq (L.check k D e) Bool.true →
          ∀ x, Inside (point x) D → ∀ n, Le δ ((L.value k D e).value x n).upper)))) :=
  have stays {k k' : Nat} (hk : Eq (L.check k D e) Bool.true)
      (hk' : Eq (L.check k' D e) Bool.true) :
      (L.value k' D e).StaysIn D ((L.value k D e).range k) :=
    ((L.value k D e).staysIn_range k o).of_agree (inside_refl D) (inside_refl D)
      (agree_value o o (inside_refl D) (inside_refl D) e hk hk')
  Iff.intro
    (fun h => h.elim (fun k hk =>
      have p := Bool.and_parts hk
      And.intro (Exists.intro k p.left)
        (Exists.intro ((L.value k D e).range k).lower (And.intro ((t _).mp p.right).left
          (fun _ hk' x hx n => (stays p.left hk' x hx n).right)))))
    (fun h => h.left.elim (fun k hk => h.right.elim (fun δ hδ =>
      let R := (L.value k D e).range k
      (exists_check_iff o).mpr (And.intro (regular_of_check o e hk)
        (Exists.intro ⟨δ, FiniteRatio.max δ R.upper⟩ (And.intro
          ((t _).mpr (And.intro hδ.left
            (FiniteRatio.lt_of_lt_of_le hδ.left (FiniteRatio.le_max_left _ _))))
          (fun k' hk' x hx n => And.intro
            (FiniteRatio.le_trans (stays hk hk' x hx n).left (FiniteRatio.le_max_right _ _))
            (hδ.right k' hk' x hx n))))))))

end Library

/-- The check of `1 / e` on `D` passes at some level exactly when the check of `e` does and the
absolute values of `e` at the rational points of `D` are all at least some `δ > 0`. -/
theorem exists_check_reciprocal_iff (o : Ordered D) {e : Expression standard.Symbol} :
    Iff (Exists (fun k => Eq (standard.check k D (.apply StandardSymbol.reciprocal e)) Bool.true))
      (And (Exists (fun k => Eq (standard.check k D e) Bool.true))
        (Exists (fun δ => And (Lt zero δ) (∀ k, Eq (standard.check k D e) Bool.true →
          ∀ x, Inside (point x) D → ∀ n, Le δ (magnitude ((standard.value k D e).value x n)))))) :=
  Library.exists_check_apply_iff_magnitude (L := standard) StandardSymbol.reciprocal
    (fun _ => avoidsZero_iff) o

/-- The check of `√e` on `D` passes at some level exactly when the check of `e` does and the values
of `e` at the rational points of `D` are all at least some `δ > 0`. -/
theorem exists_check_sqrt_iff (o : Ordered D) {e : Expression standard.Symbol} :
    Iff (Exists (fun k => Eq (standard.check k D (.apply StandardSymbol.sqrt e)) Bool.true))
      (And (Exists (fun k => Eq (standard.check k D e) Bool.true))
        (Exists (fun δ => And (Lt zero δ) (∀ k, Eq (standard.check k D e) Bool.true →
          ∀ x, Inside (point x) D → ∀ n, Le δ ((standard.value k D e).value x n).upper)))) :=
  Library.exists_check_apply_iff_pos (L := standard) StandardSymbol.sqrt (fun _ => isPositive_iff) o

end Omega.Elementary
