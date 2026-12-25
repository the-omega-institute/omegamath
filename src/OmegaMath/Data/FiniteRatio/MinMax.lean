/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The least and the greatest of two exact finite ratios, and the absolute value.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

/-- The first ratio when the integer is nonnegative, and the second when it is negative. -/
def bySign (t : Int) (x y : FiniteRatio) : FiniteRatio :=
  Int.rec (motive := fun _ => FiniteRatio) (fun _ => x) (fun _ => y) t

/-- The lesser of two ratios, returned as one of the two given representatives. A tie returns
the first. -/
def min (x y : FiniteRatio) : FiniteRatio := bySign (y.sub x).num x y

/-- The greater of two ratios, returned as one of the two given representatives. A tie returns
the second. -/
def max (x y : FiniteRatio) : FiniteRatio := bySign (y.sub x).num y x

/-- The absolute value: the greater of a ratio and its negative. -/
def abs (x : FiniteRatio) : FiniteRatio := max x x.neg

/-- Selection by the sign of a difference returns the first ratio only when the order holds,
and the second only when the reverse order holds. -/
private theorem bySign_cases (x y a b : FiniteRatio) :
    Or (And (Eq (bySign (y.sub x).num a b) a) (Le x y))
      (And (Eq (bySign (y.sub x).num a b) b) (Le y x)) :=
  have order := LagrangeSchur.ratio_le_iff_nonneg_sub x y
  Int.rec (motive := fun t => (Int.NonNeg t → Le x y) → (Le x y → Int.NonNeg t) →
      Or (And (Eq (bySign t a b) a) (Le x y)) (And (Eq (bySign t a b) b) (Le y x)))
    (fun n h _ => Or.inl (And.intro rfl (h (Int.NonNeg.mk n))))
    (fun n _ h => Or.inr (And.intro rfl
      (le_of_not_le (fun g => Int.not_nonneg_negSucc n (h g)))))
    (y.sub x).num order.mpr order.mp

/-! ### Least and greatest -/

/-- The least of two ratios is the first when it is at most the second, or the second when it
is at most the first. -/
theorem min_cases (x y : FiniteRatio) :
    Or (And (Eq (min x y) x) (Le x y)) (And (Eq (min x y) y) (Le y x)) :=
  bySign_cases x y x y

/-- The greatest of two ratios is the second when the first is at most it, or the first when
the second is at most it. -/
theorem max_cases (x y : FiniteRatio) :
    Or (And (Eq (max x y) y) (Le x y)) (And (Eq (max x y) x) (Le y x)) :=
  bySign_cases x y y x

/-- A property of both ratios holds for their least. -/
theorem min_elim (P : FiniteRatio → Prop) {x y : FiniteRatio} (hx : P x) (hy : P y) :
    P (min x y) :=
  (min_cases x y).elim (fun h => Eq.subst (motive := P) h.left.symm hx)
    (fun h => Eq.subst (motive := P) h.left.symm hy)

/-- A property of both ratios holds for their greatest. -/
theorem max_elim (P : FiniteRatio → Prop) {x y : FiniteRatio} (hx : P x) (hy : P y) :
    P (max x y) :=
  (max_cases x y).elim (fun h => Eq.subst (motive := P) h.left.symm hy)
    (fun h => Eq.subst (motive := P) h.left.symm hx)

/-- The least of two ratios is at most the first. -/
theorem min_le_left (x y : FiniteRatio) : Le (min x y) x :=
  (min_cases x y).elim (fun h => le_of_eq h.left) (fun h => le_trans (le_of_eq h.left) h.right)

/-- The least of two ratios is at most the second. -/
theorem min_le_right (x y : FiniteRatio) : Le (min x y) y :=
  (min_cases x y).elim (fun h => le_trans (le_of_eq h.left) h.right) (fun h => le_of_eq h.left)

/-- A common lower bound of two ratios is at most their least. -/
theorem le_min {z x y : FiniteRatio} (hx : Le z x) (hy : Le z y) : Le z (min x y) :=
  min_elim (Le z) hx hy

/-- The first of two ratios is at most their greatest. -/
theorem le_max_left (x y : FiniteRatio) : Le x (max x y) :=
  (max_cases x y).elim (fun h => le_trans h.right (le_of_eq h.left.symm))
    (fun h => le_of_eq h.left.symm)

/-- The second of two ratios is at most their greatest. -/
theorem le_max_right (x y : FiniteRatio) : Le y (max x y) :=
  (max_cases x y).elim (fun h => le_of_eq h.left.symm)
    (fun h => le_trans h.right (le_of_eq h.left.symm))

/-- The greatest of two ratios is at most each of their common upper bounds. -/
theorem max_le {x y z : FiniteRatio} (hx : Le x z) (hy : Le y z) : Le (max x y) z :=
  max_elim (fun t => Le t z) hx hy

/-- The least of two ratios is at most their greatest. -/
theorem min_le_max (x y : FiniteRatio) : Le (min x y) (max x y) :=
  le_trans (min_le_left x y) (le_max_left x y)

/-- The least of two ratios grows with both of them. -/
theorem min_le_min {x x' y y' : FiniteRatio} (hx : Le x x') (hy : Le y y') :
    Le (min x y) (min x' y') :=
  le_min (le_trans (min_le_left x y) hx) (le_trans (min_le_right x y) hy)

/-- The greatest of two ratios grows with both of them. -/
theorem max_le_max {x x' y y' : FiniteRatio} (hx : Le x x') (hy : Le y y') :
    Le (max x y) (max x' y') :=
  max_le (le_trans hx (le_max_left x' y')) (le_trans hy (le_max_right x' y'))

/-- Equivalent pairs of ratios have equivalent least elements. -/
theorem min_congr {x x' y y' : FiniteRatio} (hx : Equivalent x x') (hy : Equivalent y y') :
    Equivalent (min x y) (min x' y') :=
  le_antisymm (min_le_min (le_of_equivalent hx) (le_of_equivalent hy))
    (min_le_min (ge_of_equivalent hx) (ge_of_equivalent hy))

/-- Equivalent pairs of ratios have equivalent greatest elements. -/
theorem max_congr {x x' y y' : FiniteRatio} (hx : Equivalent x x') (hy : Equivalent y y') :
    Equivalent (max x y) (max x' y') :=
  le_antisymm (max_le_max (le_of_equivalent hx) (le_of_equivalent hy))
    (max_le_max (ge_of_equivalent hx) (ge_of_equivalent hy))

/-- The least of two ratios does not depend on their order, up to equivalence. -/
theorem min_comm (x y : FiniteRatio) : Equivalent (min x y) (min y x) :=
  le_antisymm (le_min (min_le_right x y) (min_le_left x y))
    (le_min (min_le_right y x) (min_le_left y x))

/-- The greatest of two ratios does not depend on their order, up to equivalence. -/
theorem max_comm (x y : FiniteRatio) : Equivalent (max x y) (max y x) :=
  le_antisymm (max_le (le_max_right y x) (le_max_left y x))
    (max_le (le_max_right x y) (le_max_left x y))

/-- The negative of the greatest of two ratios is the least of their negatives. -/
theorem neg_max (x y : FiniteRatio) : Equivalent (max x y).neg (min x.neg y.neg) :=
  le_antisymm (le_min (neg_le_neg (le_max_left x y)) (neg_le_neg (le_max_right x y)))
    ((max_cases x y).elim
      (fun h => le_trans (min_le_right x.neg y.neg) (neg_le_neg (le_of_eq h.left)))
      (fun h => le_trans (min_le_left x.neg y.neg) (neg_le_neg (le_of_eq h.left))))

/-- The negative of the least of two ratios is the greatest of their negatives. -/
theorem neg_min (x y : FiniteRatio) : Equivalent (min x y).neg (max x.neg y.neg) :=
  le_antisymm
    ((min_cases x y).elim
      (fun h => le_trans (neg_le_neg (le_of_eq h.left.symm)) (le_max_left x.neg y.neg))
      (fun h => le_trans (neg_le_neg (le_of_eq h.left.symm)) (le_max_right x.neg y.neg)))
    (max_le (neg_le_neg (min_le_left x y)) (neg_le_neg (min_le_right x y)))

/-! ### Absolute value -/

/-- A ratio is at most its absolute value. -/
theorem le_abs_self (x : FiniteRatio) : Le x x.abs := le_max_left x x.neg

/-- The negative of a ratio is at most its absolute value. -/
theorem neg_le_abs (x : FiniteRatio) : Le x.neg x.abs := le_max_right x x.neg

/-- An absolute value is nonnegative. -/
theorem abs_nonneg (x : FiniteRatio) : Le zero x.abs :=
  (le_total zero x).elim (fun h => le_trans h (le_abs_self x))
    (fun h => le_trans (neg_nonneg h) (neg_le_abs x))

/-- The absolute value of `x` is at most `y` exactly when `x` lies between `-y` and `y`. -/
theorem abs_le_iff {x y : FiniteRatio} : Iff (Le x.abs y) (And (Le y.neg x) (Le x y)) :=
  Iff.intro
    (fun h => And.intro
      (le_trans (neg_le_neg (le_trans (neg_le_abs x) h)) (le_of_equivalent (neg_neg x)))
      (le_trans (le_abs_self x) h))
    (fun h => max_le h.right
      (le_trans (neg_le_neg h.left) (le_of_equivalent (neg_neg y))))

/-- Equivalent ratios have equivalent absolute values. -/
theorem abs_congr {x y : FiniteRatio} (h : Equivalent x y) : Equivalent x.abs y.abs :=
  max_congr h (neg_congr h)

/-- A ratio and its negative have the same absolute value. -/
theorem abs_neg (x : FiniteRatio) : Equivalent x.neg.abs x.abs :=
  equivalent_trans (max_congr (equivalent_refl x.neg) (neg_neg x))
    (max_comm x.neg x)

/-- The absolute value of a nonnegative ratio is the ratio itself. -/
theorem abs_of_nonneg {x : FiniteRatio} (h : Le zero x) : Equivalent x.abs x :=
  le_antisymm (max_le (le_refl x) (le_trans (neg_nonpos h) h)) (le_abs_self x)

/-- The absolute value of a ratio that is at most zero is its negative. -/
theorem abs_of_nonpos {x : FiniteRatio} (h : Le x zero) : Equivalent x.abs x.neg :=
  le_antisymm (max_le (le_trans h (neg_nonneg h)) (le_refl x.neg)) (neg_le_abs x)

/-- The absolute value of zero is zero. -/
theorem abs_zero {x : FiniteRatio} (h : Equivalent x zero) : Equivalent x.abs zero :=
  equivalent_trans (abs_congr h) (abs_of_nonneg (le_refl zero))

/-- A ratio whose absolute value has a positive lower bound is not zero. -/
theorem ne_zero_of_le_abs {δ x : FiniteRatio} (hδ : Lt zero δ) (h : Le δ x.abs) :
    Not (Equivalent x zero) := fun e =>
  lt_iff_not_le.mp hδ (le_trans h (le_of_equivalent (abs_zero e)))

/-- A bound for the absolute values of two ratios holds at every ratio between them. -/
theorem abs_le_between {a b x m : FiniteRatio} (ha : Le a x) (hb : Le x b)
    (ma : Le a.abs m) (mb : Le b.abs m) : Le x.abs m :=
  max_le (le_trans hb (le_trans (le_abs_self b) mb))
    (le_trans (neg_le_neg ha) (le_trans (neg_le_abs a) ma))

/-- The absolute value of a difference does not depend on the order of its terms. -/
theorem abs_sub_comm (a b : FiniteRatio) : Equivalent (a.sub b).abs (b.sub a).abs :=
  equivalent_trans (equivalent_symm (abs_neg (a.sub b))) (abs_congr (neg_sub a b))

/-- The absolute value of the difference of a ratio with itself is zero. -/
theorem abs_sub_self (a : FiniteRatio) : Equivalent (a.sub a).abs zero := abs_zero (sub_self a)

/-- The absolute value of a sum is at most the sum of the absolute values. -/
theorem abs_add_le (x y : FiniteRatio) : Le (x.add y).abs (x.abs.add y.abs) :=
  max_le (add_le_add (le_abs_self x) (le_abs_self y))
    (le_trans (le_of_equivalent (rationalRingLaws.neg_add x y))
      (add_le_add (neg_le_abs x) (neg_le_abs y)))

/-- A nonnegative factor passes through the absolute value of a product. -/
theorem abs_mul_of_nonneg_left {x : FiniteRatio} (hx : Le zero x) (y : FiniteRatio) :
    Equivalent (x.mul y).abs (x.mul y.abs) :=
  (le_total zero y).elim
    (fun hy => equivalent_trans (abs_of_nonneg (mul_nonneg hx hy))
      (mul_congr (equivalent_refl x) (equivalent_symm (abs_of_nonneg hy))))
    (fun hy => equivalent_trans (equivalent_symm (abs_neg (x.mul y)))
      (equivalent_trans (abs_congr (equivalent_symm (mul_neg x y)))
        (equivalent_trans (abs_of_nonneg (mul_nonneg hx (neg_nonneg hy)))
          (mul_congr (equivalent_refl x) (equivalent_symm (abs_of_nonpos hy))))))

/-- The absolute value of a product is the product of the absolute values. -/
theorem abs_mul (x y : FiniteRatio) : Equivalent (x.mul y).abs (x.abs.mul y.abs) :=
  (le_total zero x).elim
    (fun hx => equivalent_trans (abs_mul_of_nonneg_left hx y)
      (mul_congr (equivalent_symm (abs_of_nonneg hx)) (equivalent_refl y.abs)))
    (fun hx => equivalent_trans (equivalent_symm (abs_neg (x.mul y)))
      (equivalent_trans (abs_congr (equivalent_symm (neg_mul x y)))
        (equivalent_trans (abs_mul_of_nonneg_left (neg_nonneg hx) y)
          (mul_congr (equivalent_symm (abs_of_nonpos hx)) (equivalent_refl y.abs)))))

/-- The absolute value of a reciprocal is the reciprocal of the absolute value, also at zero. -/
theorem abs_inv (x : FiniteRatio) : Equivalent x.inv.abs x.abs.inv :=
  (le_total zero x).elim
    (fun h => equivalent_trans (abs_of_nonneg (inv_nonneg h))
      (inv_congr (equivalent_symm (abs_of_nonneg h))))
    (fun h => equivalent_trans (equivalent_symm (abs_neg x.inv))
      (equivalent_trans (abs_congr (equivalent_symm (inv_neg x)))
        (equivalent_trans (abs_of_nonneg (inv_nonneg (neg_nonneg h)))
          (inv_congr (equivalent_symm (abs_of_nonpos h))))))

/-! ### Products near a given product -/

/-- Moving each factor by at most `ε ≤ 1` moves a product by at most `ε * (M + 1 + N)`, where `M`
and `N` bound the absolute values of the two factors. -/
theorem abs_mul_sub_mul_le {p q p' q' ε M N : FiniteRatio} (h : Le ε one) (hp : Le p.abs M)
    (hq : Le q.abs N) (dp : Le (p'.sub p).abs ε) (dq : Le (q'.sub q).abs ε) :
    Le ((p'.mul q').sub (p.mul q)).abs (ε.mul ((M.add one).add N)) :=
  let R := rationalRingLaws
  have he : Le zero ε := le_trans (abs_nonneg _) dp
  have hp' : Le p'.abs (M.add one) :=
    le_trans (ge_of_equivalent (abs_congr
      (R.trans (R.add_comm p (p'.sub p)) (sub_add_cancel p' p))))
      (le_trans (abs_add_le p (p'.sub p)) (add_le_add hp (le_trans dp h)))
  have first : Le (p'.mul (q'.sub q)).abs (ε.mul (M.add one)) :=
    le_trans (le_of_equivalent (R.trans (abs_mul p' (q'.sub q)) (R.mul_comm _ _)))
      (mul_le_mul dq hp' (abs_nonneg p') he)
  have second : Le ((p'.sub p).mul q).abs (ε.mul N) :=
    le_trans (le_of_equivalent (abs_mul (p'.sub p) q)) (mul_le_mul dp hq (abs_nonneg q) he)
  le_trans (le_of_equivalent (abs_congr (mul_sub_mul p' q' p q)))
    (le_trans (abs_add_le _ _)
      (le_congr (equivalent_refl _) (equivalent_symm (R.mul_add ε (M.add one) N))
        (add_le_add first second)))

/-- For every ratio `s` and every positive `g`, some positive `ε ≤ 1` has `ε * s < g`. -/
theorem exists_pos_mul_lt (s : FiniteRatio) {g : FiniteRatio} (hg : Lt zero g) :
    Exists (fun ε => And (Lt zero ε) (And (Le ε one) (Lt (ε.mul s) g))) :=
  (lt_or_le zero s).elim
    (fun hs =>
      let e := g.half.mul s.inv
      have he : Lt zero e := mul_pos (half_pos hg) (inv_pos_iff.mpr hs)
      have small : Lt g.half g :=
        lt_congr (equivalent_refl _) (half_add_half g) (lt_add_of_pos (half_pos hg) g.half)
      Exists.intro (min one e) (And.intro (min_elim (Lt zero) zero_lt_one he)
        (And.intro (min_le_left one e)
          (lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right hs.left (min_le_right one e))
            (le_of_equivalent (inv_mul_cancel_right (ne_zero_of_pos hs) g.half))) small))))
    (fun hs => Exists.intro one (And.intro zero_lt_one (And.intro (le_refl one)
      (lt_of_le_of_lt (le_trans (le_of_equivalent (one_mul s)) hs) hg))))

/-- Multiplication is uniformly continuous on bounded factors. For every positive `g` there is a
positive `ε` such that moving two factors of absolute values at most `M` and `N` by at most `ε`
moves their product by less than `g`. -/
theorem mul_uniform (M N : FiniteRatio) {g : FiniteRatio} (hg : Lt zero g) :
    Exists (fun ε => And (Lt zero ε) (∀ p q p' q' : FiniteRatio, Le p.abs M → Le q.abs N →
      Le (p'.sub p).abs ε → Le (q'.sub q).abs ε → Lt ((p'.mul q').sub (p.mul q)).abs g)) :=
  (exists_pos_mul_lt ((M.add one).add N) hg).elim (fun ε h =>
    Exists.intro ε (And.intro h.left (fun _ _ _ _ hp hq dp dq =>
      lt_of_le_of_lt (abs_mul_sub_mul_le h.right.left hp hq dp dq) h.right.right)))

end Omega.FiniteRatio
