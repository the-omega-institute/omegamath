/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sum
public import OmegaMath.Arithmetic.RatioInterval.Corner

/-!
Omega original.

Inverses of intervals of exact ratios. Away from zero, inversion preserves and reflects
order, overlap and nesting, and the width of the inverse is the width over the product of the
endpoints. An interval times its inverse reaches one unless the interval is `[0, 0]`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-! ### Inversion as an operation on intervals -/

/-- Inverting an interval twice gives back the interval. -/
theorem inv_inv (I : RatioInterval) : Same (inv (inv I)) I :=
  And.intro (FiniteRatio.inv_inv I.lower) (FiniteRatio.inv_inv I.upper)

/-- Intervals with equal endpoints have inverses with equal endpoints. -/
theorem inv_congr {I I' : RatioInterval} (h : Same I I') : Same (inv I) (inv I') :=
  And.intro (FiniteRatio.inv_congr h.right) (FiniteRatio.inv_congr h.left)

/-- Whether an interval avoids zero depends only on the values of its endpoints. -/
theorem avoids_congr {I I' : RatioInterval} (h : Same I I') (s : AvoidsZero I) :
    AvoidsZero I' :=
  let z := equivalent_refl zero
  Or.elim s
    (fun g => Or.inl (And.intro (FiniteRatio.lt_congr z h.left g.left)
      (FiniteRatio.lt_congr z h.right g.right)))
    (fun g => Or.inr (And.intro (FiniteRatio.lt_congr h.left z g.left)
      (FiniteRatio.lt_congr h.right z g.right)))

/-- The inverse of an interval avoids zero exactly when the interval does. -/
theorem avoids_inv_iff (I : RatioInterval) : Iff (AvoidsZero (inv I)) (AvoidsZero I) :=
  Iff.intro
    (fun s => Or.elim s
      (fun g => Or.inl (And.intro (FiniteRatio.inv_pos_iff.mp g.right)
        (FiniteRatio.inv_pos_iff.mp g.left)))
      (fun g => Or.inr (And.intro (FiniteRatio.inv_lt_zero_iff.mp g.right)
        (FiniteRatio.inv_lt_zero_iff.mp g.left))))
    (fun s => Or.elim s
      (fun g => Or.inl (And.intro (FiniteRatio.inv_pos_iff.mpr g.right)
        (FiniteRatio.inv_pos_iff.mpr g.left)))
      (fun g => Or.inr (And.intro (FiniteRatio.inv_lt_zero_iff.mpr g.right)
        (FiniteRatio.inv_lt_zero_iff.mpr g.left))))

/-! ### Order -/

/-- Reciprocals reverse bounds between ratios of the same sign. -/
private theorem inv_flip {x y : FiniteRatio}
    (s : Or (And (Lt zero x) (Lt zero y)) (And (Lt x zero) (Lt y zero)))
    (h : Le x y) : Le y.inv x.inv :=
  Or.elim s (fun g => FiniteRatio.inv_le_inv_of_pos g.left h)
    (fun g => FiniteRatio.inv_le_inv_of_neg g.right h)

/-- Away from zero, the inverse of an interval is ordered exactly when the interval is. -/
theorem ordered_inv_iff {I : RatioInterval} (s : AvoidsZero I) :
    Iff (Ordered (inv I)) (Ordered I) :=
  Iff.intro
    (fun h => ordered_congr (inv_inv I) (inv_flip ((avoids_inv_iff I).mpr s) h))
    (fun h => inv_flip s h)

/-- The inverse of an ordered interval is ordered exactly when its endpoints have the same
sign or are both zero. -/
theorem ordered_inv_iff_of_ordered {I : RatioInterval} (o : Ordered I) :
    Iff (Ordered (inv I))
      (Or (AvoidsZero I) (And (Equivalent I.lower zero) (Equivalent I.upper zero))) :=
  Iff.intro
    (fun h => Or.elim (FiniteRatio.lt_or_le zero I.lower)
      (fun a => Or.inl (Or.inl (And.intro a (FiniteRatio.lt_of_lt_of_le a o))))
      (fun a => Or.elim (FiniteRatio.lt_or_le I.upper zero)
        (fun b => Or.inl (Or.inr (And.intro (FiniteRatio.lt_of_le_of_lt o b) b)))
        (fun b => Or.inr (And.intro
          (FiniteRatio.equivalent_zero_of_inv_zero (FiniteRatio.le_antisymm
            (FiniteRatio.inv_nonpos a) (FiniteRatio.le_trans (FiniteRatio.inv_nonneg b) h)))
          (FiniteRatio.equivalent_zero_of_inv_zero (FiniteRatio.le_antisymm
            (FiniteRatio.le_trans h (FiniteRatio.inv_nonpos a)) (FiniteRatio.inv_nonneg b)))))))
    (fun h => Or.elim h (fun s => (ordered_inv_iff s).mpr o)
      (fun g => FiniteRatio.le_of_equivalent
        (equivalent_trans (FiniteRatio.inv_zero g.right)
          (equivalent_symm (FiniteRatio.inv_zero g.left)))))

/-! ### Overlap and nesting -/

/-- A positive ratio is not at most a negative one. -/
private theorem not_pos_le_neg {x y : FiniteRatio} (hx : Lt zero x) (h : Le x y)
    (hy : Lt y zero) : False :=
  FiniteRatio.lt_iff_not_le.mp hx (FiniteRatio.le_trans h (FiniteRatio.le_of_lt hy))

private theorem overlap_inv {I J : RatioInterval} (s : AvoidsZero I) (t : AvoidsZero J)
    (h : Overlap I J) : Overlap (inv I) (inv J) :=
  Or.elim s
    (fun a => Or.elim t
      (fun b => And.intro (inv_flip (Or.inl (And.intro b.left a.right)) h.right)
        (inv_flip (Or.inl (And.intro a.left b.right)) h.left))
      (fun b => False.elim (not_pos_le_neg a.left h.left b.right)))
    (fun a => Or.elim t
      (fun b => False.elim (not_pos_le_neg b.left h.right a.right))
      (fun b => And.intro (inv_flip (Or.inr (And.intro b.left a.right)) h.right)
        (inv_flip (Or.inr (And.intro a.left b.right)) h.left)))

private theorem inside_inv {I J : RatioInterval} (s : AvoidsZero I) (t : AvoidsZero J)
    (h : Inside I J) : Inside (inv I) (inv J) :=
  Or.elim s
    (fun a => Or.elim t
      (fun b => And.intro (inv_flip (Or.inl (And.intro a.right b.right)) h.right)
        (inv_flip (Or.inl (And.intro b.left a.left)) h.left))
      (fun b => False.elim (not_pos_le_neg a.right h.right b.right)))
    (fun a => Or.elim t
      (fun b => False.elim (not_pos_le_neg b.left h.left a.left))
      (fun b => And.intro (inv_flip (Or.inr (And.intro a.right b.right)) h.right)
        (inv_flip (Or.inr (And.intro b.left a.left)) h.left)))

/-- Two intervals that avoid zero overlap exactly when their inverses do. -/
theorem overlap_inv_iff {I J : RatioInterval} (s : AvoidsZero I) (t : AvoidsZero J) :
    Iff (Overlap (inv I) (inv J)) (Overlap I J) :=
  Iff.intro
    (fun h => overlap_congr (inv_inv I) (inv_inv J)
      (overlap_inv ((avoids_inv_iff I).mpr s) ((avoids_inv_iff J).mpr t) h))
    (overlap_inv s t)

/-- For intervals that avoid zero, one lies inside the other exactly when its inverse lies
inside the other's inverse. The endpoints need not be in order. -/
theorem inside_inv_iff {I J : RatioInterval} (s : AvoidsZero I) (t : AvoidsZero J) :
    Iff (Inside (inv I) (inv J)) (Inside I J) :=
  Iff.intro
    (fun h => inside_congr (inv_inv I) (inv_inv J)
      (inside_inv ((avoids_inv_iff I).mpr s) ((avoids_inv_iff J).mpr t) h))
    (inside_inv s t)

/-! ### The product with the inverse -/

/-- An interval times its inverse overlaps `[1, 1]` exactly when the interval is not `[0, 0]`.
It may contain zero, and its endpoints need not be in order. -/
theorem overlap_mul_inv_one_iff (I : RatioInterval) :
    Iff (Overlap (mul I (inv I)) (point one))
      (Not (And (Equivalent I.lower zero) (Equivalent I.upper zero))) :=
  have reach : ∀ {p : FiniteRatio}, Equivalent p one →
      Le (mul I (inv I)).lower p → Le p (mul I (inv I)).upper →
      Overlap (mul I (inv I)) (point one) := fun e hl hu =>
    And.intro (FiniteRatio.le_trans hl (FiniteRatio.le_of_equivalent e))
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (equivalent_symm e)) hu)
  Iff.intro
    (fun h z =>
      have small : ∀ {x y : FiniteRatio}, Equivalent x zero →
          Eq (mul I (inv I)).upper (x.mul y) → False := fun hx e =>
        FiniteRatio.lt_iff_not_le.mp FiniteRatio.zero_lt_one
          (FiniteRatio.le_trans (Eq.subst (motive := fun t => Le one t) e h.right)
            (FiniteRatio.le_of_equivalent
              (FiniteRatio.mul_eq_zero_iff.mpr (Or.inl hx))))
      Or.elim (upper_corner I (inv I))
        (fun g => Or.elim g (small z.left) (small z.left))
        (fun g => Or.elim g (small z.right) (small z.right)))
    (fun h => Or.elim (FiniteRatio.equivalent_or_not I.lower zero)
      (fun a => reach (FiniteRatio.mul_inv_cancel_of_ne (fun b => h (And.intro a b)))
        (lower_le_corners I (inv I)).right.left (corners_le_upper I (inv I)).right.left)
      (fun a => reach (FiniteRatio.mul_inv_cancel_of_ne a)
        (lower_le_corners I (inv I)).left.right (corners_le_upper I (inv I)).left.right))

/-! ### Width -/

/-- When neither endpoint is zero, the width of the inverse times the product of the endpoints
is the width. The endpoints may have different signs. -/
theorem width_inv {I : RatioInterval} (hl : Not (Equivalent I.lower zero))
    (hu : Not (Equivalent I.upper zero)) :
    Equivalent ((width (inv I)).mul (I.lower.mul I.upper)) (width I) :=
  let R := rationalRingLaws
  let p := I.lower.mul I.upper
  R.trans (R.add_mul I.lower.inv I.upper.inv.neg p)
    (R.add_congr (FiniteRatio.inv_mul_cancel_left hl I.upper)
      (R.trans (R.neg_mul I.upper.inv p)
        (R.neg_congr (R.trans (R.mul_congr (R.refl I.upper.inv) (R.mul_comm I.lower I.upper))
          (FiniteRatio.inv_mul_cancel_left hu I.lower)))))

/-- When both endpoints have absolute value at least a positive `δ`, the absolute width of the
inverse times `δ²` is at most the absolute width. The endpoints may have different signs. -/
theorem abs_width_inv_le {I : RatioInterval} {δ : FiniteRatio} (hδ : Lt zero δ)
    (hl : Le δ I.lower.abs) (hu : Le δ I.upper.abs) :
    Le ((δ.mul δ).mul (width (inv I)).abs) (width I).abs :=
  let w := width (inv I)
  let p := I.lower.mul I.upper
  have square : Le (δ.mul δ) p.abs :=
    FiniteRatio.le_congr (equivalent_refl (δ.mul δ))
      (equivalent_symm (FiniteRatio.abs_mul I.lower I.upper))
      (FiniteRatio.mul_le_mul hl hu (FiniteRatio.le_of_lt hδ) (FiniteRatio.abs_nonneg I.lower))
  have value : Equivalent (p.abs.mul w.abs) (width I).abs :=
    equivalent_trans (FiniteRatio.mul_comm p.abs w.abs)
      (equivalent_trans (equivalent_symm (FiniteRatio.abs_mul w p))
      (FiniteRatio.abs_congr
        (width_inv (FiniteRatio.ne_zero_of_le_abs hδ hl) (FiniteRatio.ne_zero_of_le_abs hδ hu))))
  FiniteRatio.le_congr (equivalent_refl ((δ.mul δ).mul w.abs)) value
    (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.abs_nonneg w) square)

end Omega.RatioInterval
