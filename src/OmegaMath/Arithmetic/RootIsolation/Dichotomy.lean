/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Bound

/-!
Omega original.

Let `u q + v q' = 1`. On every interval `[-B, B]` an explicit positive number bounds `|q|` or `|q'|`
from below at each rational point. Consequently, on every rational interval inside `[-B, B]` whose
width is at most an explicit number, the interval value of `q` or that of `q'` avoids zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Mem Inside Ordered AvoidsZero mem_iff_of_ordered mem_of_inside mem_lower)

private theorem value_absolute_nonneg (p : List FiniteRatio) {B : FiniteRatio} (h : Le zero B) :
    Le zero (value (absolute p) B) :=
  FiniteRatio.le_trans (FiniteRatio.abs_nonneg (value p B))
    (abs_value_le (dominated_absolute p)
      (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg h)))

/-- A bound of `|u| + |v|` on `[-B, B]`, plus one. -/
def Separation.cofactorBound {q : List FiniteRatio} (s : Separation q) (B : FiniteRatio) :
    FiniteRatio :=
  ((value (absolute s.left) B).add (value (absolute s.right) B)).add one

/-- The positive number `1 / (U + V + 1)`, where `U` and `V` bound `|u|` and `|v|` on `[-B, B]`. -/
def Separation.margin {q : List FiniteRatio} (s : Separation q) (B : FiniteRatio) : FiniteRatio :=
  (s.cofactorBound B).inv

/-- The cofactor bound is positive. -/
theorem Separation.cofactorBound_pos {q : List FiniteRatio} (s : Separation q) {B : FiniteRatio}
    (h : Le zero B) : Lt zero (s.cofactorBound B) :=
  FiniteRatio.lt_of_le_of_lt
    (add_nonneg (value_absolute_nonneg s.left h) (value_absolute_nonneg s.right h))
    (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one _)

/-- The margin is positive. -/
theorem Separation.margin_pos {q : List FiniteRatio} (s : Separation q) {B : FiniteRatio}
    (h : Le zero B) : Lt zero (s.margin B) :=
  FiniteRatio.inv_pos_iff.mpr (s.cofactorBound_pos h)

/-- If `|x| ≤ B`, `|q(x)| ≤ a` and `|q'(x)| ≤ b`, then `1 ≤ U a + V b`, where `U` and `V` bound
`|u|` and `|v|` on `[-B, B]`. -/
theorem Separation.one_le {q : List FiniteRatio} (s : Separation q) {B x a b : FiniteRatio}
    (hx : Le x.abs B) (ha : Le (value q x).abs a) (hb : Le (value (derivative q) x).abs b) :
    Le one (((value (absolute s.left) B).mul a).add ((value (absolute s.right) B).mul b)) :=
  have h0 := FiniteRatio.le_trans (FiniteRatio.abs_nonneg x) hx
  have part : ∀ (p : List FiniteRatio) {t c : FiniteRatio}, Le t.abs c →
      Le ((value p x).mul t).abs ((value (absolute p) B).mul c) := fun p {t _} ht =>
    FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_mul (value p x) t))
      (FiniteRatio.mul_le_mul (abs_value_le (dominated_absolute p) hx) ht
        (FiniteRatio.abs_nonneg t) (value_absolute_nonneg p h0))
  FiniteRatio.le_trans
    (FiniteRatio.le_congr (s.value_identity x) (equivalent_refl _) (FiniteRatio.le_abs_self _))
    (FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _)
      (FiniteRatio.add_le_add (part s.left ha) (part s.right hb)))

/-- Let `u q + v q' = 1`. At every rational `x` with `|x| ≤ B`, the absolute value of `q` or that
of its derivative is at least the explicit positive number `1 / (U + V + 1)`, where `U` and `V`
bound `|u|` and `|v|` on `[-B, B]`. -/
theorem Separation.dichotomy {q : List FiniteRatio} (s : Separation q) {B x : FiniteRatio}
    (hx : Le x.abs B) :
    Or (Le (s.margin B) (value q x).abs) (Le (s.margin B) (value (derivative q) x).abs) :=
  have h0 := FiniteRatio.le_trans (FiniteRatio.abs_nonneg x) hx
  let U := value (absolute s.left) B
  let V := value (absolute s.right) B
  let δ := s.margin B
  (FiniteRatio.lt_or_le (value q x).abs δ).elim
    (fun l => (FiniteRatio.lt_or_le (value (derivative q) x).abs δ).elim
      (fun m => False.elim (lt_iff_not_le.mp (s.margin_pos h0)
        (FiniteRatio.le_of_add_le_add_left (z := (U.mul δ).add (V.mul δ))
          (FiniteRatio.le_congr
            (equivalent_trans (equivalent_symm (FiniteRatio.mul_inv_cancel_of_ne
                (FiniteRatio.ne_zero_of_pos (s.cofactorBound_pos h0))))
              (prove rationalRing rationalRingLaws
                (.cons U (.cons V (.cons δ (Variables.nil rationalRing))))
                (.mul (.add (.add e0 e1) .one) e2)
                (.add (.add (.mul e0 e2) (.mul e1 e2)) e2) rfl))
            (equivalent_symm (rationalRingLaws.add_zero _)) (s.one_le hx l.left m.left)))))
      (fun m => Or.inr m))
    (fun l => Or.inl l)

/-! ### Narrow intervals -/

/-- The interval `[-B, B]`. -/
def symmetric (B : FiniteRatio) : RatioInterval := ⟨B.neg, B⟩

/-- The interval value of `q` or that of its derivative avoids zero on `J`. -/
def EitherAvoidsZero (q : List FiniteRatio) (J : RatioInterval) : Prop :=
  Or (AvoidsZero (horner q J)) (AvoidsZero (horner (derivative q) J))

/-- An explicit number `R` such that the interval value of `q` or that of its derivative avoids zero
on every interval in `[-B, B]` of width at most `1 / R`. -/
def Separation.fineness {q : List FiniteRatio} (s : Separation q) (B : FiniteRatio) :
    FiniteRatio :=
  (((slopeBound q (symmetric B)).add (slopeBound (derivative q) (symmetric B))).add one).mul
    (s.cofactorBound B)

/-- The number `R` is positive. -/
theorem Separation.fineness_pos {q : List FiniteRatio} (s : Separation q) {B : FiniteRatio}
    (h : Le zero B) : Lt zero (s.fineness B) :=
  FiniteRatio.mul_pos
    (FiniteRatio.lt_of_le_of_lt (add_nonneg (slopeBound_nonneg _ _) (slopeBound_nonneg _ _))
      (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one _))
    (s.cofactorBound_pos h)

/-- An interval with its endpoints in order avoids zero or contains it. -/
theorem avoidsZero_or_zero_mem {I : RatioInterval} (o : Ordered I) :
    Or (AvoidsZero I) (And (Le I.lower zero) (Le zero I.upper)) :=
  (FiniteRatio.lt_or_le zero I.lower).elim
    (fun l => Or.inl (Or.inl (And.intro l (FiniteRatio.lt_of_lt_of_le l o))))
    (fun l => (FiniteRatio.lt_or_le I.upper zero).elim
      (fun u => Or.inl (Or.inr (And.intro (FiniteRatio.lt_of_le_of_lt o u) u)))
      (fun u => Or.inr (And.intro l u)))

private theorem narrow_absurd {U V a b w : FiniteRatio} (hU : Le zero U) (hV : Le zero V)
    (ha : Le zero a) (hb : Le zero b) (hw : Le zero w)
    (small : Le (w.mul (((a.add b).add one).mul ((U.add V).add one))) one)
    (large : Le one ((U.mul (a.mul w)).add (V.mul (b.mul w)))) : False :=
  let c := (U.mul a).add (V.mul b)
  let r := (((U.mul b).add (V.mul a)).add (a.add b)).add (U.add V)
  have hc : Le zero c := add_nonneg (FiniteRatio.mul_nonneg hU ha) (FiniteRatio.mul_nonneg hV hb)
  have hr : Le zero r := add_nonneg (add_nonneg (add_nonneg (FiniteRatio.mul_nonneg hU hb)
    (FiniteRatio.mul_nonneg hV ha)) (add_nonneg ha hb)) (add_nonneg hU hV)
  have product : Equivalent ((U.mul (a.mul w)).add (V.mul (b.mul w))) (w.mul c) :=
    prove rationalRing rationalRingLaws
      (.cons U (.cons V (.cons a (.cons b (.cons w (Variables.nil rationalRing))))))
      (.add (.mul e0 (.mul e2 e4)) (.mul e1 (.mul e3 e4)))
      (.mul e4 (.add (.mul e0 e2) (.mul e1 e3))) rfl
  have large' : Le one (w.mul c) := FiniteRatio.le_congr (equivalent_refl _) product large
  have total : Le ((w.mul c).add w) (w.mul c) := FiniteRatio.le_trans
    (FiniteRatio.le_congr (rationalRingLaws.add_zero _)
      (prove rationalRing rationalRingLaws
        (.cons U (.cons V (.cons a (.cons b (.cons w (Variables.nil rationalRing))))))
        (.add (.add (.mul e4 (.add (.mul e0 e2) (.mul e1 e3))) e4)
          (.mul e4 (.add (.add (.add (.mul e0 e3) (.mul e1 e2)) (.add e2 e3)) (.add e0 e1))))
        (.mul e4 (.mul (.add (.add e2 e3) .one) (.add (.add e0 e1) .one))) rfl)
      (FiniteRatio.add_le_add_left (FiniteRatio.mul_nonneg hw hr) ((w.mul c).add w)))
    (FiniteRatio.le_trans small large')
  have none : Le w zero := FiniteRatio.le_of_add_le_add_left (z := w.mul c)
    (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm (rationalRingLaws.add_zero _)) total)
  lt_iff_not_le.mp FiniteRatio.zero_lt_one (FiniteRatio.le_trans large'
    (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.zero_mul c)
      (FiniteRatio.mul_le_mul_of_nonneg_right hc none)))

/-- Let `u q + v q' = 1`. On every interval inside `[-B, B]` whose width times the explicit number
`R` is at most one, the interval value of `q` or that of its derivative avoids zero. -/
theorem Separation.avoids_of_narrow {q : List FiniteRatio} (s : Separation q) {B : FiniteRatio}
    {J : RatioInterval} (o : Ordered J) (i : Inside J (symmetric B))
    (w : Le (J.width.mul (s.fineness B)) one) : EitherAvoidsZero q J :=
  have hw : Le zero J.width := FiniteRatio.sub_nonneg_iff.mpr o
  have hx : Le J.lower.abs B :=
    FiniteRatio.abs_le_iff.mpr (And.intro i.left (FiniteRatio.le_trans o i.right))
  have h0 := FiniteRatio.le_trans (FiniteRatio.abs_nonneg _) hx
  have reach : ∀ p, And (Le (horner p J).lower zero) (Le zero (horner p J).upper) →
      Le (value p J.lower).abs ((slopeBound p (symmetric B)).mul J.width) := fun p z =>
    abs_le_of_zero_mem ((mem_iff_of_ordered (ordered_horner p J)).mp
      (value_mem_horner p (mem_lower J))) z
      (FiniteRatio.le_congr (equivalent_refl _)
        (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg hw))
        (abs_width_horner_le p o i))
  (avoidsZero_or_zero_mem (ordered_horner q J)).elim (fun h => Or.inl h) (fun z =>
    (avoidsZero_or_zero_mem (ordered_horner (derivative q) J)).elim (fun h => Or.inr h) (fun z' =>
      False.elim (narrow_absurd (value_absolute_nonneg s.left h0)
        (value_absolute_nonneg s.right h0) (slopeBound_nonneg _ _) (slopeBound_nonneg _ _) hw w
        (s.one_le hx (reach q z) (reach (derivative q) z')))))

end Omega.RatioPolynomial
