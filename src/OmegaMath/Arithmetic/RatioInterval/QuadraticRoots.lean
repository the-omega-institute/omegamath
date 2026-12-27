/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.PolynomialRoot

/-!
Omega original.

Enclosures of the two zeros of `x² - t x + d` with exact rational coefficients. They exist exactly
when the discriminant `t² - 4 d` is nonnegative. Every enclosure of the lower zero and every
enclosure of the upper zero have a sum that meets `t` and a product that meets `d`; the two
separate at a computed level exactly when the discriminant is not zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one min max dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

namespace Quadratic

private abbrev vars2 (a b : FiniteRatio) : Variables FiniteRatio :=
  .cons a (.cons b (Variables.nil rationalRing))

private abbrev vars3 (a b c : FiniteRatio) : Variables FiniteRatio :=
  .cons a (.cons b (.cons c (Variables.nil rationalRing)))

private abbrev vars4 (a b c d : FiniteRatio) : Variables FiniteRatio :=
  .cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing))))

/-- The coefficients of `x² - t x + d`. -/
def monic (t d : FiniteRatio) : List FiniteRatio :=
  List.cons d (List.cons t.neg (List.cons one List.nil))

/-- The value of `x² - t x + d`. -/
abbrev value (t d x : FiniteRatio) : FiniteRatio := RatioPolynomial.value (monic t d) x

/-- The discriminant `t² - 4 d`. -/
def discriminant (t d : FiniteRatio) : FiniteRatio :=
  (t.mul t).sub ((d.add d).add (d.add d))

/-- The list `monic t d` evaluates to `(x * x - t * x) + d`. -/
theorem value_eq (t d x : FiniteRatio) :
    Equivalent (value t d x) (((x.mul x).sub (t.mul x)).add d) :=
  prove rationalRing rationalRingLaws (vars3 t d x)
    (.add e1 (.mul e2 (.add (.neg e0) (.mul e2 (.add .one (.mul e2 .zero))))))
    (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1) rfl

/-- Four times the value is `(2 x - t)²` minus the discriminant. -/
theorem four_value (t d x : FiniteRatio) :
    Equivalent (((value t d x).add (value t d x)).add ((value t d x).add (value t d x)))
      ((((x.add x).sub t).mul ((x.add x).sub t)).sub (discriminant t d)) :=
  have v := value_eq t d x
  have w := FiniteRatio.add_congr v v
  equivalent_trans (FiniteRatio.add_congr w w)
    (prove rationalRing rationalRingLaws (vars3 t d x)
      (.add
        (.add (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1) (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1))
        (.add (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1)
          (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1)))
      (.sub (.mul (.sub (.add e2 e2) e0) (.sub (.add e2 e2) e0))
        (.sub (.mul e0 e0) (.add (.add e1 e1) (.add e1 e1)))) rfl)

/-- The difference of two values is `(u - s) (s + u - t)`. -/
theorem value_sub (t d s u : FiniteRatio) :
    Equivalent ((value t d u).sub (value t d s)) ((u.sub s).mul ((s.add u).sub t)) :=
  equivalent_trans (FiniteRatio.add_congr (value_eq t d u)
      (FiniteRatio.neg_congr (value_eq t d s)))
    (prove rationalRing rationalRingLaws (vars4 t d s u)
      (.sub (.add (.sub (.mul e3 e3) (.mul e0 e3)) e1) (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1))
      (.mul (.sub e3 e2) (.sub (.add e2 e3) e0)) rfl)

/-- The product `x (t - x)` is `d` minus the value at `x`. -/
theorem mul_reflect (t d x : FiniteRatio) :
    Equivalent (x.mul (t.sub x)) (d.sub (value t d x)) :=
  equivalent_symm (equivalent_trans
    (FiniteRatio.add_congr (equivalent_refl d) (FiniteRatio.neg_congr (value_eq t d x)))
    (prove rationalRing rationalRingLaws (vars3 t d x)
      (.sub e1 (.add (.sub (.mul e2 e2) (.mul e0 e2)) e1)) (.mul e2 (.sub e0 e2)) rfl))

private theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (FiniteRatio.le_total zero x).elim (fun h => FiniteRatio.mul_nonneg h h)
    (fun h => FiniteRatio.le_congr (rationalRingLaws.mul_zero x) (equivalent_refl _)
      (FiniteRatio.mul_le_mul_of_nonpos_left h h))

/-- If `0 ≤ p` and `p q ≤ 0`, and `q ≤ 0` in the case `p = 0`, then `q ≤ 0`. -/
private theorem factor_nonpos {p q : FiniteRatio} (hp : Le zero p) (h : Le (p.mul q) zero)
    (g : Equivalent p zero → Le q zero) : Le q zero :=
  (FiniteRatio.equivalent_or_lt_of_le hp).elim (fun e => g (equivalent_symm e))
    (fun l => FiniteRatio.le_of_mul_le_mul_left l (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (rationalRingLaws.mul_zero p)) h))

private theorem sides_ordered {t s u : FiniteRatio} (hs : Le (s.add s) t) (hu : Le t (u.add u)) :
    Le s u :=
  (FiniteRatio.lt_or_le u s).elim (fun l => False.elim (lt_iff_not_le.mp
    (FiniteRatio.add_lt_add_of_lt_of_le l l.left) (FiniteRatio.le_trans hs hu))) (fun g => g)

private theorem equivalent_of_sub {u s : FiniteRatio} (e : Equivalent (u.sub s) zero) :
    Equivalent u s :=
  equivalent_trans (equivalent_symm (FiniteRatio.sub_add_cancel u s))
    (equivalent_trans (FiniteRatio.add_congr e (equivalent_refl s)) (rationalRingLaws.zero_add s))

/-- Let `s ≤ t/2 ≤ u`. If the value is at least zero at `s` and at most zero at `u`, then
`s + u ≤ t`. -/
theorem sum_le {t d s u : FiniteRatio} (hs : Le (s.add s) t) (hu : Le t (u.add u))
    (vs : Le zero (value t d s)) (vu : Le (value t d u) zero) : Le (s.add u) t :=
  have p := FiniteRatio.sub_nonneg_iff.mpr (sides_ordered hs hu)
  have q : Le ((s.add u).sub t) zero := factor_nonpos p
    (FiniteRatio.le_congr (value_sub t d s u) (rationalRingLaws.add_zero zero)
      (FiniteRatio.add_le_add vu (FiniteRatio.neg_nonpos vs)))
    (fun e => FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr
      (equivalent_refl _) (equivalent_symm (rationalRingLaws.add_zero t))
      (FiniteRatio.le_trans (FiniteRatio.add_le_add_left
        (FiniteRatio.le_of_equivalent (equivalent_of_sub e)) s) hs)))
  FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero t)
    (FiniteRatio.sub_le_iff_le_add.mp q)

/-- Let `s ≤ t/2 ≤ u`. If the value is at most zero at `s` and at least zero at `u`, then
`t ≤ s + u`. -/
theorem le_sum {t d s u : FiniteRatio} (hs : Le (s.add s) t) (hu : Le t (u.add u))
    (vs : Le (value t d s) zero) (vu : Le zero (value t d u)) : Le t (s.add u) :=
  have p := FiniteRatio.sub_nonneg_iff.mpr (sides_ordered hs hu)
  have v : Le zero ((value t d u).sub (value t d s)) :=
    FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_le_add vu (FiniteRatio.neg_nonneg vs))
  have q : Le (t.sub (s.add u)) zero := factor_nonpos p
    (FiniteRatio.le_congr
      (equivalent_trans (FiniteRatio.neg_congr (value_sub t d s u))
        (prove rationalRing rationalRingLaws (vars3 t s u)
          (.neg (.mul (.sub e2 e1) (.sub (.add e1 e2) e0)))
          (.mul (.sub e2 e1) (.sub e0 (.add e1 e2))) rfl))
      FiniteRatio.neg_zero (FiniteRatio.neg_le_neg v))
    (fun e => FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr
      (equivalent_refl _) (equivalent_symm (rationalRingLaws.add_zero (s.add u)))
      (FiniteRatio.le_trans hu (FiniteRatio.add_le_add_right (FiniteRatio.le_of_equivalent
        (equivalent_of_sub e)) u))))
  FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero (s.add u))
    (FiniteRatio.sub_le_iff_le_add.mp q)

/-! ### A pair of enclosures -/

/-- `S` and `U` are ordered, `S` lies at or below `t/2` and `U` at or above it, and `x² - t x + d`
falls through zero across `S` and rises through zero across `U`. -/
structure Pair (t d : FiniteRatio) (S U : RatioInterval) : Prop where
  orderedLower : Ordered S
  orderedUpper : Ordered U
  below : Le (S.upper.add S.upper) t
  above : Le t (U.lower.add U.lower)
  falls : Rises (fun x => (value t d x).neg) S
  rises : Rises (value t d) U

section

variable {t d : FiniteRatio} {S U : RatioInterval} (h : Pair t d S U)
include h

private theorem Pair.signs : And (Le zero (value t d S.lower)) (Le (value t d S.upper) zero) :=
  And.intro (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm FiniteRatio.neg_zero) h.falls.left))
    (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr
      (equivalent_symm FiniteRatio.neg_zero) (equivalent_refl _) h.falls.right))

private theorem Pair.sums :
    And (Le (S.lower.add U.lower) t) (Le t (S.upper.add U.upper)) :=
  And.intro
    (sum_le (FiniteRatio.le_trans (FiniteRatio.add_le_add h.orderedLower h.orderedLower) h.below)
      h.above h.signs.left h.rises.left)
    (le_sum h.below (FiniteRatio.le_trans h.above
      (FiniteRatio.add_le_add h.orderedUpper h.orderedUpper)) h.signs.right h.rises.right)

/-- The interval value of `x² - t x + d` on each of the two enclosures contains zero. -/
theorem Pair.zero_mem : And (Mem zero (RatioPolynomial.horner (monic t d) S))
    (Mem zero (RatioPolynomial.horner (monic t d) U)) :=
  And.intro (zero_mem_horner (signChange_of_neg h.falls)) (zero_mem_horner (Or.inl h.rises))

/-- The sum of the two enclosures meets `t`. -/
theorem Pair.overlap_add : Overlap (add S U) (point t) := h.sums

/-- The product of the two enclosures meets `d`. -/
theorem Pair.overlap_mul : Overlap (mul S U) (point d) :=
  have o := h.orderedLower
  have o' := h.orderedUpper
  have memS := fun {x} (a : Le S.lower x) (b : Le x S.upper) =>
    (mem_iff_of_ordered (x := x) o).mpr (And.intro a b)
  have memU := fun {x} (a : Le U.lower x) (b : Le x U.upper) =>
    (mem_iff_of_ordered (x := x) o').mpr (And.intro a b)
  have small : ∀ x, Le zero (value t d x) → Le (x.mul (t.sub x)) d := fun x v =>
    FiniteRatio.le_congr (equivalent_symm (mul_reflect t d x)) (rationalRingLaws.add_zero d)
      (FiniteRatio.add_le_add_left (FiniteRatio.neg_nonpos v) d)
  have large : ∀ x, Le (value t d x) zero → Le d (x.mul (t.sub x)) := fun x v =>
    FiniteRatio.le_congr (rationalRingLaws.add_zero d) (equivalent_symm (mul_reflect t d x))
      (FiniteRatio.add_le_add_left (FiniteRatio.neg_nonneg v) d)
  have swap : ∀ u : FiniteRatio, Equivalent (u.mul (t.sub u)) ((t.sub u).mul u) := fun u =>
    FiniteRatio.mul_comm u (t.sub u)
  have flip : ∀ {x y : FiniteRatio}, Le (x.add y) t → Le x (t.sub y) := fun {x y} g =>
    FiniteRatio.le_sub_iff_add_le.mpr (FiniteRatio.le_congr (rationalRingLaws.add_comm x y)
      (equivalent_refl t) g)
  have flip' : ∀ {x y : FiniteRatio}, Le t (x.add y) → Le (t.sub x) y := fun g =>
    FiniteRatio.sub_le_iff_le_add.mpr g
  have comm := fun x y : FiniteRatio => rationalRingLaws.add_comm x y
  And.intro
    ((FiniteRatio.lt_or_le U.upper (t.sub S.lower)).elim
      (fun l => FiniteRatio.le_trans
        (mul_between (memS (flip (FiniteRatio.le_sub_iff_add_le.mp l.left))
          (flip' (FiniteRatio.le_congr (equivalent_refl t) (comm _ _) h.sums.right)))
          (memU o' (FiniteRatio.le_refl _))).left
        (FiniteRatio.le_congr (swap U.upper) (equivalent_refl d) (small _ h.rises.right)))
      (fun l => FiniteRatio.le_trans
        (mul_between (memS (FiniteRatio.le_refl _) o)
          (memU (flip (FiniteRatio.le_congr (comm _ _) (equivalent_refl t) h.sums.left)) l)).left
        (small _ h.signs.left)))
    ((FiniteRatio.lt_or_le (t.sub S.upper) U.lower).elim
      (fun l => FiniteRatio.le_trans
        (FiniteRatio.le_congr (equivalent_refl d) (swap U.lower) (large _ h.rises.left))
        (mul_between (memS (flip h.sums.left)
          (flip' (FiniteRatio.le_congr (equivalent_refl t) (comm _ _)
            (FiniteRatio.sub_le_iff_le_add.mp l.left))))
          (memU (FiniteRatio.le_refl _) o')).right)
      (fun l => FiniteRatio.le_trans (large _ h.signs.right)
        (mul_between (memS o (FiniteRatio.le_refl _))
          (memU l (flip' h.sums.right))).right))

end

/-! ### The discriminant -/

private theorem le_four {x : FiniteRatio} (h : Le x zero) :
    Le ((x.add x).add (x.add x)) zero :=
  have g := FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero zero)
    (FiniteRatio.add_le_add h h)
  FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero zero)
    (FiniteRatio.add_le_add g g)

/-- Where the value is at most zero, `(2 x - t)²` is at most the discriminant. -/
theorem square_le_discriminant {t d x : FiniteRatio} (h : Le (value t d x) zero) :
    Le (((x.add x).sub t).mul ((x.add x).sub t)) (discriminant t d) :=
  FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero _)
    (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_congr (four_value t d x)
      (equivalent_refl zero) (le_four h)))

/-- Where the value is at least zero, `(2 x - t)²` is at least the discriminant. -/
theorem discriminant_le_square {t d x : FiniteRatio} (h : Le zero (value t d x)) :
    Le (discriminant t d) (((x.add x).sub t).mul ((x.add x).sub t)) :=
  have g := FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
    (FiniteRatio.add_le_add h h)
  FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
    (four_value t d x) (FiniteRatio.add_le_add g g))

/-- If `x² - t x + d` changes sign across some interval, the discriminant is nonnegative. -/
theorem discriminant_nonneg_of_signChange {t d : FiniteRatio} {I : RatioInterval}
    (h : SignChange (value t d) I) : Le zero (discriminant t d) :=
  h.elim (fun r => FiniteRatio.le_trans (square_nonneg _) (square_le_discriminant r.left))
    (fun r => FiniteRatio.le_trans (square_nonneg _) (square_le_discriminant r.right))

/-- If the value is at most zero at two different ratios, the discriminant is positive. -/
theorem discriminant_pos_of_lt {t d s u : FiniteRatio} (l : Lt s u)
    (vs : Le (value t d s) zero) (vu : Le (value t d u) zero) : Lt zero (discriminant t d) :=
  (FiniteRatio.lt_or_le zero (discriminant t d)).elim (fun g => g) (fun g =>
    have center : ∀ {x : FiniteRatio}, Le (value t d x) zero → Equivalent (x.add x) t :=
      fun {x} v =>
        have z : Equivalent (((x.add x).sub t).mul ((x.add x).sub t)) zero :=
          FiniteRatio.le_antisymm (FiniteRatio.le_trans (square_le_discriminant v) g)
            (square_nonneg _)
        have w : Equivalent ((x.add x).sub t) zero :=
          (FiniteRatio.mul_eq_zero_iff.mp z).elim (fun e => e) (fun e => e)
        equivalent_of_sub w
    False.elim (lt_iff_not_le.mp (FiniteRatio.add_lt_add_of_lt_of_le l l.left)
      (FiniteRatio.le_of_equivalent (equivalent_trans (center vu) (equivalent_symm (center vs))))))

/-- If the two enclosures of a pair are apart, the discriminant is positive. -/
theorem Pair.discriminant_pos {t d : FiniteRatio} {S U : RatioInterval} (h : Pair t d S U)
    (l : Lt S.upper U.lower) : Lt zero (discriminant t d) :=
  discriminant_pos_of_lt l h.signs.right h.rises.left

/-- Above `t/2`, `x² - t x + d` is strictly increasing. -/
theorem strictlyIncreasing_value (t d : FiniteRatio) {K : RatioInterval} (o : Ordered K)
    (h : Le t (K.lower.add K.lower)) : StrictlyIncreasing (value t d) K :=
  have side : ∀ {x y}, Mem x K → Mem y K → Le zero ((x.add y).sub t) := fun hx hy =>
    FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_trans h (FiniteRatio.add_le_add
      ((mem_iff_of_ordered o).mp hx).left ((mem_iff_of_ordered o).mp hy).left))
  fun x y hx hy => Iff.intro
    (fun l => FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero)
      (equivalent_symm (value_sub t d x y))
      (FiniteRatio.mul_nonneg (FiniteRatio.sub_nonneg_iff.mpr l) (side hx hy))))
    (fun l => (FiniteRatio.lt_or_le y x).elim (fun g =>
      have lowY := ((mem_iff_of_ordered o).mp hy).left
      have strict : Lt zero ((y.add x).sub t) := FiniteRatio.sub_pos_iff.mpr
        (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_trans h (FiniteRatio.add_le_add lowY lowY))
          (FiniteRatio.lt_congr (rationalRingLaws.add_comm y y) (rationalRingLaws.add_comm x y)
            (FiniteRatio.add_lt_add_of_lt_of_le g (FiniteRatio.le_refl y))))
      have pos := FiniteRatio.lt_congr (equivalent_refl zero) (equivalent_symm (value_sub t d y x))
        (FiniteRatio.mul_pos (FiniteRatio.sub_pos_iff.mpr g) strict)
      False.elim (lt_iff_not_le.mp (FiniteRatio.sub_pos_iff.mp pos) l)) (fun g => g))

end Quadratic

end Omega.RatioInterval
