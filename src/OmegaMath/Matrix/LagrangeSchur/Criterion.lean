/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Schur
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

When a binary quadratic form over finite signed ratios is nonnegative and when it is positive,
decided by the Schur complement and by the coefficients.
-/

noncomputable section

@[expose] public section

namespace Omega.LagrangeSchur

open FiniteRatio
open Omega.Polynomial

private theorem law : rationalRing.Laws := rationalRingLaws

private theorem ne_one_zero : Not (one.Equivalent zero) := ne_zero_of_pos zero_lt_one

private theorem square_pos {x : FiniteRatio} (h : Not (x.Equivalent zero)) : Lt zero x.square :=
  And.intro (zero_le_iff_num_nonneg.mpr (ratio_nonneg_square x))
    (fun e => (mul_eq_zero_iff.mp (equivalent_symm e)).elim h h)

private theorem square_nonneg (x : FiniteRatio) : Le zero x.square :=
  zero_le_iff_num_nonneg.mpr (ratio_nonneg_square x)

private theorem form_at_one_zero (a b c : FiniteRatio) :
    (scalarForm a b c one zero).Equivalent a :=
  prove rationalRing law (.cons a (.cons b (.cons c (Variables.nil rationalRing))))
    ((e0.mul Expr.one.square).add ((((Expr.two.mul e1).mul .one).mul .zero).add
      (e2.mul Expr.zero.square))) e0 rfl

private theorem form_at_zero_one (a b c : FiniteRatio) :
    (scalarForm a b c zero one).Equivalent c :=
  prove rationalRing law (.cons a (.cons b (.cons c (Variables.nil rationalRing))))
    ((e0.mul Expr.zero.square).add ((((Expr.two.mul e1).mul .zero).mul .one).add
      (e2.mul Expr.one.square))) e2 rfl

private theorem value_at_one (a b c : FiniteRatio) :
    (schurValue a b c one).Equivalent (a.sub (schurCorrection b c)) :=
  prove rationalRing law (.cons (a.sub (schurCorrection b c)) (Variables.nil rationalRing))
    (e0.mul Expr.one.square) e0 rfl

/-- For a positive pivot `c`, the form `ax² + 2bxy + cy²` is nonnegative everywhere exactly when
its Schur complement `a - b²/c` is nonnegative. -/
theorem schur_nonneg_iff (a b c : FiniteRatio) (hc : zero.Lt c) :
    Iff (∀ x y : FiniteRatio, zero.Le (scalarForm a b c x y))
      (zero.Le (a.sub (schurCorrection b c))) :=
  Iff.intro
    (fun h => (le_congr (equivalent_refl zero) (equivalent_trans
      (scalar_schur_min a b c one hc).right (value_at_one a b c)))
        (h one (schurMinPoint b c one)))
    (fun h x y => le_trans (mul_nonneg h (square_nonneg x))
      ((scalar_schur_min a b c x hc).left y))

/-- For a positive pivot `c`, the form `ax² + 2bxy + cy²` is positive away from the origin exactly
when its Schur complement `a - b²/c` is positive. -/
theorem schur_pos_iff (a b c : FiniteRatio) (hc : zero.Lt c) :
    Iff (∀ x y : FiniteRatio, Not (And (x.Equivalent zero) (y.Equivalent zero)) →
        zero.Lt (scalarForm a b c x y))
      (zero.Lt (a.sub (schurCorrection b c))) :=
  Iff.intro
    (fun h => (lt_congr (equivalent_refl zero) (equivalent_trans
      (scalar_schur_min a b c one hc).right (value_at_one a b c)))
        (h one (schurMinPoint b c one) (fun e => ne_one_zero e.left)))
    (fun h x y nonzero => (equivalent_or_not x zero).elim
      (fun hx =>
        have hy : Not (y.Equivalent zero) := fun e => nonzero (And.intro hx e)
        have same : (scalarForm a b c x y).Equivalent (c.mul y.square) :=
          have replaced : (scalarForm a b c x y).Equivalent (scalarForm a b c zero y) :=
            law.add_congr (law.mul_congr (law.refl a) (law.mul_congr hx hx))
              (law.add_congr (law.mul_congr (law.mul_congr (law.refl _) hx) (law.refl y))
                (law.refl _))
          law.trans replaced (prove rationalRing law
            (.cons a (.cons b (.cons c (.cons y (Variables.nil rationalRing)))))
            ((e0.mul Expr.zero.square).add ((((Expr.two.mul e1).mul .zero).mul e3).add
              (e2.mul e3.square))) (e2.mul e3.square) rfl)
        lt_congr (equivalent_refl zero) (equivalent_symm same) (mul_pos hc (square_pos hy)))
      (fun hx => lt_of_lt_of_le (mul_pos h (square_pos hx))
        ((scalar_schur_min a b c x hc).left y)))

/-- Without a pivot the form is nonnegative everywhere exactly when the cross coefficient vanishes
and the remaining diagonal coefficient is nonnegative. -/
theorem schur_zero_pivot_iff (a b c : FiniteRatio) (hc : c.Equivalent zero) :
    Iff (∀ x y : FiniteRatio, zero.Le (scalarForm a b c x y))
      (And (b.Equivalent zero) (zero.Le a)) :=
  have drop := fun x y : FiniteRatio =>
    law.add_congr (law.refl (a.mul x.square)) (law.trans
      (law.add_congr (law.refl (((rationalRing.two.mul b).mul x).mul y))
        (law.trans (law.mul_congr hc (law.refl y.square)) (law.zero_mul y.square)))
      (law.add_zero _))
  Iff.intro
    (fun h =>
      have ha : zero.Le a :=
        (le_congr (equivalent_refl zero) (form_at_one_zero a b c)) (h one zero)
      And.intro
        ((equivalent_or_not b zero).elim (fun e => e) (fun hb =>
          let y := (a.add one).neg.mul (rationalRing.two.mul b).inv
          let k := rationalRing.two.mul b
          have hk : Not (k.Equivalent zero) := fun e =>
            (mul_eq_zero_iff.mp e).elim
              (ne_zero_of_pos (add_lt_add_of_lt_of_le zero_lt_one zero_le_one)) hb
          have value : (scalarForm a b c one y).Equivalent one.neg :=
            law.trans (drop one y)
              (law.trans (prove rationalRing law
                (.cons a (.cons k (.cons k.inv (Variables.nil rationalRing))))
                ((e0.mul Expr.one.square).add ((e1.mul .one).mul
                  ((e0.add .one).neg.mul e2)))
                (e0.sub ((e0.add .one).mul (e1.mul e2))) rfl)
                (law.trans (law.sub_congr (law.refl a)
                  (law.mul_congr (law.refl (a.add one)) (mul_inv_cancel_of_ne hk)))
                  (prove rationalRing law (.cons a (Variables.nil rationalRing))
                    (e0.sub ((e0.add .one).mul .one)) Expr.one.neg rfl)))
          False.elim (lt_iff_not_le.mp (lt_congr (equivalent_refl _) neg_zero
              (neg_lt_neg zero_lt_one))
            ((le_congr (equivalent_refl zero) value) (h one y)))))
        ha)
    (fun h x y =>
      le_congr (equivalent_refl zero) (equivalent_symm (law.trans (drop x y)
        (law.trans (law.add_congr (law.refl (a.mul x.square)) (law.mul_congr (law.mul_congr
            (law.mul_congr (law.refl rationalRing.two) h.left) (law.refl x)) (law.refl y)))
          (prove rationalRing law (.cons (a.mul x.square) (.cons x (.cons y
            (Variables.nil rationalRing))))
            (e0.add (((Expr.two.mul .zero).mul e1).mul e2)) e0 rfl))))
        (mul_nonneg h.right (square_nonneg x)))

/-- The form `ax² + 2bxy + cy²` is nonnegative everywhere exactly when either `c` is positive with
nonnegative Schur complement, or `c` and `b` vanish and `a` is nonnegative. -/
theorem scalarForm_nonneg_iff (a b c : FiniteRatio) :
    Iff (∀ x y : FiniteRatio, zero.Le (scalarForm a b c x y))
      (Or (And (zero.Lt c) (zero.Le (a.sub (schurCorrection b c))))
        (And (c.Equivalent zero) (And (b.Equivalent zero) (zero.Le a)))) :=
  Iff.intro
    (fun h =>
      have hc : zero.Le c :=
        (le_congr (equivalent_refl zero) (form_at_zero_one a b c)) (h zero one)
      (equivalent_or_not c zero).elim
        (fun e => Or.inr (And.intro e ((schur_zero_pivot_iff a b c e).mp h)))
        (fun e =>
          have pos : zero.Lt c := And.intro hc (fun e' => e (equivalent_symm e'))
          Or.inl (And.intro pos ((schur_nonneg_iff a b c pos).mp h))))
    (fun h => h.elim (fun h => (schur_nonneg_iff a b c h.left).mpr h.right)
      (fun h => (schur_zero_pivot_iff a b c h.left).mpr h.right))

/-- The form `ax² + 2bxy + cy²` is positive away from the origin exactly when `c` and the Schur
complement `a - b²/c` are both positive. -/
theorem scalarForm_pos_iff (a b c : FiniteRatio) :
    Iff (∀ x y : FiniteRatio, Not (And (x.Equivalent zero) (y.Equivalent zero)) →
        zero.Lt (scalarForm a b c x y))
      (And (zero.Lt c) (zero.Lt (a.sub (schurCorrection b c)))) :=
  Iff.intro
    (fun h =>
      have hc : zero.Lt c := (lt_congr (equivalent_refl zero) (form_at_zero_one a b c))
        (h zero one (fun e => ne_one_zero e.right))
      And.intro hc ((schur_pos_iff a b c hc).mp h))
    (fun h => (schur_pos_iff a b c h.left).mpr h.right)

private theorem pivot_mul_complement (a b c : FiniteRatio) (hc : zero.Lt c) :
    (c.mul (a.sub (schurCorrection b c))).Equivalent ((a.mul c).sub b.square) :=
  law.trans (prove rationalRing law
      (.cons a (.cons b (.cons c (.cons c.inv (Variables.nil rationalRing)))))
      (e2.mul (e0.sub (e1.square.mul e3))) ((e0.mul e2).sub ((e1.square.mul e3).mul e2)) rfl)
    (law.sub_congr (law.refl (a.mul c)) (inv_mul_cancel_right (ne_zero_of_pos hc) b.square))

private theorem complement_nonneg_iff (a b c : FiniteRatio) (hc : zero.Lt c) :
    Iff (zero.Le (a.sub (schurCorrection b c))) (b.square.Le (a.mul c)) :=
  have same := pivot_mul_complement a b c hc
  Iff.intro
    (fun h => sub_nonneg_iff.mp (le_congr (equivalent_refl zero) same (mul_nonneg hc.left h)))
    (fun h => le_of_mul_le_mul_left hc (le_congr (equivalent_symm (mul_zero c))
      (equivalent_symm same) (sub_nonneg_iff.mpr h)))

private theorem complement_pos_iff (a b c : FiniteRatio) (hc : zero.Lt c) :
    Iff (zero.Lt (a.sub (schurCorrection b c))) (b.square.Lt (a.mul c)) :=
  have same := pivot_mul_complement a b c hc
  Iff.intro
    (fun h => sub_pos_iff.mp (lt_congr (equivalent_refl zero) same (mul_pos hc h)))
    (fun h => And.intro ((complement_nonneg_iff a b c hc).mpr h.left)
      (fun e => (sub_pos_iff.mpr h).right (law.symm (law.trans (law.symm same)
        (law.trans (law.mul_congr (law.refl c) (law.symm e)) (mul_zero c))))))

/-- The form `ax² + 2bxy + cy²` is nonnegative everywhere exactly when `a` and `c` are nonnegative
and `b² ≤ ac`. No division and no case split on the pivot is needed. -/
theorem scalarForm_nonneg_iff_coefficients (a b c : FiniteRatio) :
    Iff (∀ x y : FiniteRatio, zero.Le (scalarForm a b c x y))
      (And (zero.Le a) (And (zero.Le c) (b.square.Le (a.mul c)))) :=
  Iff.intro
    (fun h =>
      have ha : zero.Le a := le_congr (equivalent_refl zero) (form_at_one_zero a b c) (h one zero)
      And.intro ha (((scalarForm_nonneg_iff a b c).mp h).elim
        (fun h => And.intro h.left.left ((complement_nonneg_iff a b c h.left).mp h.right))
        (fun h => And.intro (ge_of_equivalent h.left) (le_of_equivalent
          (law.trans (mul_eq_zero_iff.mpr (Or.inl h.right.left))
            (law.symm (mul_eq_zero_iff.mpr (Or.inr h.left))))))))
    (fun h => (scalarForm_nonneg_iff a b c).mpr ((equivalent_or_not c zero).elim
      (fun e => Or.inr (And.intro e (And.intro
        ((equivalent_or_not b zero).elim (fun e => e) (fun hb =>
          False.elim (lt_iff_not_le.mp (square_pos hb)
            (le_congr (equivalent_refl b.square) (mul_eq_zero_iff.mpr (Or.inr e)) h.right.right))))
        h.left)))
      (fun e =>
        have hc : zero.Lt c := And.intro h.right.left (fun e' => e (equivalent_symm e'))
        Or.inl (And.intro hc ((complement_nonneg_iff a b c hc).mpr h.right.right)))))

/-- The form `ax² + 2bxy + cy²` is positive away from the origin exactly when `c` is positive and
`b² < ac`. -/
theorem scalarForm_pos_iff_coefficients (a b c : FiniteRatio) :
    Iff (∀ x y : FiniteRatio, Not (And (x.Equivalent zero) (y.Equivalent zero)) →
        zero.Lt (scalarForm a b c x y))
      (And (zero.Lt c) (b.square.Lt (a.mul c))) :=
  Iff.intro
    (fun h =>
      have parts := (scalarForm_pos_iff a b c).mp h
      And.intro parts.left ((complement_pos_iff a b c parts.left).mp parts.right))
    (fun h => (scalarForm_pos_iff a b c).mpr
      (And.intro h.left ((complement_pos_iff a b c h.left).mpr h.right)))

end Omega.LagrangeSchur
