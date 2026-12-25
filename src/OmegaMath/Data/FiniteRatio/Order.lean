/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Order

/-!
Omega original.

The order of exact finite ratios: a total preorder compatible with cross-multiplication
equivalence, and the laws of an ordered field. The first three sections collect the congruences
and the identities of sums, differences and products on which the bounds rest.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

open Omega.LagrangeSchur (ratio_le_of_gap ratio_nonneg_add ratio_nonneg_mul ratio_le_iff_nonneg_sub)

/-! ### Equivalence -/

/-- Every ratio is equivalent to itself. -/
theorem equivalent_refl (x : FiniteRatio) : Equivalent x x := rationalRingLaws.refl x

/-- Equivalence of ratios is symmetric. -/
theorem equivalent_symm {x y : FiniteRatio} (h : Equivalent x y) : Equivalent y x :=
  rationalRingLaws.symm h

/-- Equivalence of ratios is transitive. -/
theorem equivalent_trans {x y z : FiniteRatio} (h : Equivalent x y) (g : Equivalent y z) :
    Equivalent x z :=
  rationalRingLaws.trans h g

/-- A sum depends only on the values of its two terms. -/
theorem add_congr {a b c d : FiniteRatio} (h : Equivalent a b) (g : Equivalent c d) :
    Equivalent (a.add c) (b.add d) :=
  rationalRingLaws.add_congr h g

/-- A negative depends only on the value of the ratio. -/
theorem neg_congr {a b : FiniteRatio} (h : Equivalent a b) : Equivalent a.neg b.neg :=
  rationalRingLaws.neg_congr h

/-- A product depends only on the values of its two factors. -/
theorem mul_congr {a b c d : FiniteRatio} (h : Equivalent a b) (g : Equivalent c d) :
    Equivalent (a.mul c) (b.mul d) :=
  rationalRingLaws.mul_congr h g

/-- The product of ratios is commutative. -/
theorem mul_comm (a b : FiniteRatio) : Equivalent (a.mul b) (b.mul a) :=
  rationalRingLaws.mul_comm a b

/-! ### Sums and differences -/

/-- Negating a ratio twice gives back its value. -/
theorem neg_neg (x : FiniteRatio) : Equivalent x.neg.neg x := rationalRingLaws.neg_neg x

/-- The negative of zero is zero. -/
theorem neg_zero : Equivalent zero.neg zero := rationalRingLaws.neg_zero

/-- Adding a ratio and then its negative changes nothing. -/
theorem neg_add_cancel_left (x y : FiniteRatio) : Equivalent (x.neg.add (x.add y)) y :=
  let R := rationalRingLaws
  R.trans (R.symm (R.add_assoc x.neg x y))
    (R.trans (R.add_congr (R.trans (R.add_comm x.neg x) (R.add_neg x)) (R.refl y)) (R.zero_add y))

/-- The difference of a ratio with itself is zero. -/
theorem sub_self (x : FiniteRatio) : Equivalent (x.sub x) zero := rationalRingLaws.add_neg x

/-- Subtracting zero changes nothing. -/
theorem sub_zero (x : FiniteRatio) : Equivalent (x.sub zero) x :=
  equivalent_trans (add_congr (equivalent_refl x) neg_zero) (rationalRingLaws.add_zero x)

/-- The negative of a difference is the difference in the other order. -/
theorem neg_sub (a b : FiniteRatio) : Equivalent (a.sub b).neg (b.sub a) :=
  let R := rationalRingLaws
  R.trans (R.neg_add a b.neg) (R.trans (R.add_congr (R.refl a.neg) (R.neg_neg b))
    (R.add_comm a.neg b))

/-- Two consecutive differences add up. -/
theorem sub_add_sub_cancel (a b c : FiniteRatio) :
    Equivalent ((a.sub b).add (b.sub c)) (a.sub c) :=
  equivalent_trans (rationalRingLaws.add_assoc a b.neg (b.sub c))
    (add_congr (equivalent_refl a) (neg_add_cancel_left b c.neg))

/-- Subtracting a ratio and then adding it changes nothing. -/
theorem sub_add_cancel (x y : FiniteRatio) : Equivalent ((x.sub y).add y) x :=
  let R := rationalRingLaws
  R.trans (R.add_comm (x.sub y) y)
    (R.trans (R.add_congr (R.refl y) (R.add_comm x y.neg))
      (R.trans (R.symm (R.add_assoc y y.neg x))
        (R.trans (R.add_congr (R.add_neg y) (R.refl x)) (R.zero_add x))))

/-- Adding a ratio and then subtracting it changes nothing. -/
theorem add_sub_cancel (x y : FiniteRatio) : Equivalent ((x.add y).sub y) x :=
  let R := rationalRingLaws
  R.trans (R.add_assoc x y y.neg)
    (R.trans (R.add_congr (R.refl x) (R.add_neg y)) (R.add_zero x))

/-- Adding a difference to its subtrahend gives the minuend. -/
private theorem add_sub_minuend (x y : FiniteRatio) : Equivalent (x.add (y.sub x)) y :=
  equivalent_trans (rationalRingLaws.add_comm x (y.sub x)) (sub_add_cancel y x)

/-- Subtracting a difference from its minuend gives the subtrahend. -/
theorem sub_sub_self (x y : FiniteRatio) : Equivalent (x.sub (x.sub y)) y :=
  equivalent_trans (add_congr (equivalent_refl x) (neg_sub x y)) (add_sub_minuend x y)

/-- Subtracting the first term from a sum leaves the second. -/
theorem add_sub_cancel_left (x y : FiniteRatio) : Equivalent ((x.add y).sub x) y :=
  equivalent_trans (rationalRingLaws.add_comm (x.add y) x.neg) (neg_add_cancel_left x y)

/-! ### Products and differences -/

/-- A negative in the left factor passes to the product. -/
theorem neg_mul (a b : FiniteRatio) : Equivalent (a.neg.mul b) (a.mul b).neg :=
  rationalRingLaws.neg_mul a b

/-- A negative in the right factor passes to the product. -/
theorem mul_neg (a b : FiniteRatio) : Equivalent (a.mul b.neg) (a.mul b).neg :=
  rationalRingLaws.mul_neg a b

/-- A left factor distributes over a difference. -/
theorem mul_sub (a b c : FiniteRatio) :
    Equivalent (a.mul (b.sub c)) ((a.mul b).sub (a.mul c)) :=
  equivalent_trans (rationalRingLaws.mul_add a b c.neg)
    (add_congr (equivalent_refl (a.mul b)) (mul_neg a c))

/-- A right factor distributes over a difference. -/
theorem sub_mul (a b c : FiniteRatio) :
    Equivalent ((a.sub b).mul c) ((a.mul c).sub (b.mul c)) :=
  equivalent_trans (rationalRingLaws.add_mul a b.neg c)
    (add_congr (equivalent_refl (a.mul c)) (neg_mul b c))

/-- The difference of two products, one factor changed at a time. -/
theorem mul_sub_mul (x y x' y' : FiniteRatio) :
    Equivalent ((x.mul y).sub (x'.mul y'))
      ((x.mul (y.sub y')).add ((x.sub x').mul y')) :=
  equivalent_symm (equivalent_trans (add_congr (mul_sub x y y') (sub_mul x x' y'))
    (sub_add_sub_cancel (x.mul y) (x.mul y') (x'.mul y')))

/-- The two middle factors of a product of two products may be exchanged. -/
theorem mul_mul_mul_comm (a b c d : FiniteRatio) :
    Equivalent ((a.mul b).mul (c.mul d)) ((a.mul c).mul (b.mul d)) :=
  let R := rationalRingLaws
  R.trans (R.mul_assoc a b (c.mul d))
    (R.trans (R.mul_congr (R.refl a) (R.trans (R.symm (R.mul_assoc b c d))
      (R.trans (R.mul_congr (R.mul_comm b c) (R.refl d)) (R.mul_assoc c b d))))
      (R.symm (R.mul_assoc a c (b.mul d))))

/-! ### Total preorder -/

/-- Every ratio is at most itself. -/
theorem le_refl (x : FiniteRatio) : Le x x := Int.le_refl _

/-- The order of ratios is transitive. -/
theorem le_trans {x y z : FiniteRatio} (h : Le x y) (g : Le y z) : Le x z :=
  ratio_le_of_gap x z ((z.sub y).add (y.sub x)) (equivalent_symm (sub_add_sub_cancel z y x))
    (ratio_nonneg_add _ _ ((ratio_le_iff_nonneg_sub y z).mp g)
      ((ratio_le_iff_nonneg_sub x y).mp h))

/-- Any two ratios are comparable. -/
theorem le_total (x y : FiniteRatio) : Or (Le x y) (Le y x) := Int.le_total _ _

/-- Two ratios that bound each other are equivalent. -/
theorem le_antisymm {x y : FiniteRatio} (h : Le x y) (g : Le y x) : Equivalent x y :=
  Int.le_antisymm h g

/-- Equivalent ratios are at most each other. -/
theorem le_of_equivalent {x y : FiniteRatio} (h : Equivalent x y) : Le x y :=
  Int.le_of_eq h

/-- Of two equivalent ratios, the second is at most the first. -/
theorem ge_of_equivalent {x y : FiniteRatio} (h : Equivalent x y) : Le y x :=
  le_of_equivalent (equivalent_symm h)

/-- Equal ratios are at most each other. -/
theorem le_of_eq {x y : FiniteRatio} (h : Eq x y) : Le x y :=
  Eq.subst (motive := Le x) h (le_refl x)

/-- The order depends only on the values of its two arguments. -/
theorem le_congr {x x' y y' : FiniteRatio} (hx : Equivalent x x') (hy : Equivalent y y')
    (h : Le x y) : Le x' y' :=
  (IntRatio.le_congr (x := x.toRatio) (y := x'.toRatio) (z := y.toRatio) (w := y'.toRatio)
    hx hy).mp h

/-- The order of ratios is decidable. -/
theorem le_or_not_le (x y : FiniteRatio) : Or (Le x y) (Not (Le x y)) :=
  have sign : ∀ z : Int, Or (Int.NonNeg z) (Not (Int.NonNeg z)) := fun z =>
    Int.rec (motive := fun z => Or (Int.NonNeg z) (Not (Int.NonNeg z)))
      (fun n => Or.inl (Int.NonNeg.mk n)) (fun n => Or.inr (Int.not_nonneg_negSucc n)) z
  sign _

/-- The order is stable under double negation. -/
theorem le_stable {x y : FiniteRatio} (h : Not (Not (Le x y))) : Le x y :=
  (le_or_not_le x y).elim (fun g => g) (fun g => False.elim (h g))

/-- If one ratio is not at most another, the second is at most the first. -/
theorem le_of_not_le {x y : FiniteRatio} (h : Not (Le x y)) : Le y x :=
  (le_total x y).elim (fun g => False.elim (h g)) (fun g => g)

/-- Equivalence of ratios is decidable. -/
theorem equivalent_or_not (x y : FiniteRatio) : Or (Equivalent x y) (Not (Equivalent x y)) :=
  (le_or_not_le x y).elim
    (fun h => (le_or_not_le y x).elim (fun g => Or.inl (le_antisymm h g))
      (fun g => Or.inr (fun e => g (ge_of_equivalent e))))
    (fun h => Or.inr (fun e => h (le_of_equivalent e)))

/-! ### Strict order -/

/-- One ratio is strictly below another exactly when the reverse bound fails. -/
theorem lt_iff_not_le {x y : FiniteRatio} : Iff (Lt x y) (Not (Le y x)) :=
  Iff.intro (fun h g => h.right (le_antisymm h.left g))
    (fun h => And.intro (le_of_not_le h) (fun e => h (ge_of_equivalent e)))

/-- A strict bound is a bound. -/
theorem le_of_lt {x y : FiniteRatio} (h : Lt x y) : Le x y := h.left

/-- No ratio is strictly below itself. -/
theorem lt_irrefl (x : FiniteRatio) : Not (Lt x x) := fun h => h.right (equivalent_refl x)

/-- A strict bound followed by a bound is strict. -/
theorem lt_of_lt_of_le {x y z : FiniteRatio} (h : Lt x y) (g : Le y z) : Lt x z :=
  lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp h (le_trans g k))

/-- A bound followed by a strict bound is strict. -/
theorem lt_of_le_of_lt {x y z : FiniteRatio} (h : Le x y) (g : Lt y z) : Lt x z :=
  lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp g (le_trans k h))

/-- The strict order depends only on the values of its two arguments. -/
theorem lt_congr {x x' y y' : FiniteRatio} (hx : Equivalent x x') (hy : Equivalent y y')
    (h : Lt x y) : Lt x' y' :=
  And.intro (le_congr hx hy h.left)
    (fun e => h.right (equivalent_trans hx (equivalent_trans e (equivalent_symm hy))))

/-- Of two ratios, either the first is strictly below the second or the second is at most
the first. -/
theorem lt_or_le (x y : FiniteRatio) : Or (Lt x y) (Le y x) :=
  (le_or_not_le y x).elim Or.inr (fun h => Or.inl (lt_iff_not_le.mpr h))

/-- A bound is either an equivalence or strict. -/
theorem equivalent_or_lt_of_le {x y : FiniteRatio} (h : Le x y) :
    Or (Equivalent x y) (Lt x y) :=
  (equivalent_or_not x y).elim Or.inl (fun g => Or.inr (And.intro h g))

/-- A positive ratio is not zero. -/
theorem ne_zero_of_pos {x : FiniteRatio} (h : Lt zero x) : Not (Equivalent x zero) :=
  fun e => h.right (equivalent_symm e)

/-! ### Bounds of sums and negatives -/

/-- A common right summand may be added to a bound. -/
theorem add_le_add_right {x y : FiniteRatio} (h : Le x y) (z : FiniteRatio) :
    Le (x.add z) (y.add z) :=
  let R := rationalRingLaws
  ratio_le_of_gap (x.add z) (y.add z) (y.sub x)
    (R.trans (R.add_congr (R.refl (y.add z)) (R.neg_add x z))
      (R.trans (R.add_add_add_comm y z x.neg z.neg)
        (R.trans (R.add_congr (R.refl (y.sub x)) (R.add_neg z)) (R.add_zero (y.sub x)))))
    ((ratio_le_iff_nonneg_sub x y).mp h)

/-- A common left summand may be added to a bound. -/
theorem add_le_add_left {x y : FiniteRatio} (h : Le x y) (z : FiniteRatio) :
    Le (z.add x) (z.add y) :=
  le_congr (rationalRingLaws.add_comm x z) (rationalRingLaws.add_comm y z) (add_le_add_right h z)

/-- Bounds may be added. -/
theorem add_le_add {a b c d : FiniteRatio} (h : Le a b) (g : Le c d) :
    Le (a.add c) (b.add d) :=
  le_trans (add_le_add_right h c) (add_le_add_left g b)

/-- A common left summand may be cancelled from a bound. -/
theorem le_of_add_le_add_left {x y z : FiniteRatio} (h : Le (z.add x) (z.add y)) : Le x y :=
  le_congr (neg_add_cancel_left z x) (neg_add_cancel_left z y) (add_le_add_left h z.neg)

/-- A common right summand may be cancelled from a bound. -/
theorem le_of_add_le_add_right {x y z : FiniteRatio} (h : Le (x.add z) (y.add z)) : Le x y :=
  le_of_add_le_add_left (z := z)
    (le_congr (rationalRingLaws.add_comm x z) (rationalRingLaws.add_comm y z) h)

/-- The sum of a strict bound and a bound is strict. -/
theorem add_lt_add_of_lt_of_le {a b c d : FiniteRatio} (h : Lt a b) (g : Le c d) :
    Lt (a.add c) (b.add d) :=
  lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp h
    (le_of_add_le_add_right (z := d) (le_trans k (add_le_add_left g a))))

/-- Negation reverses bounds. -/
theorem neg_le_neg {a b : FiniteRatio} (h : Le a b) : Le b.neg a.neg :=
  ratio_le_of_gap b.neg a.neg (b.sub a)
    (equivalent_trans (rationalRingLaws.add_comm a.neg b.neg.neg)
      (add_congr (neg_neg b) (equivalent_refl a.neg)))
    ((ratio_le_iff_nonneg_sub a b).mp h)

/-- A bound between negatives gives the reversed bound. -/
theorem le_of_neg_le_neg {a b : FiniteRatio} (h : Le b.neg a.neg) : Le a b :=
  le_congr (neg_neg a) (neg_neg b) (neg_le_neg h)

/-- The negative of one ratio is at most another exactly when the negative of the second is at most
the first. -/
theorem neg_le_comm {x y : FiniteRatio} : Iff (Le x.neg y) (Le y.neg x) :=
  Iff.intro (fun h => le_congr (equivalent_refl y.neg) (neg_neg x) (neg_le_neg h))
    (fun h => le_congr (equivalent_refl x.neg) (neg_neg y) (neg_le_neg h))

/-- Negation reverses strict bounds. -/
theorem neg_lt_neg {a b : FiniteRatio} (h : Lt a b) : Lt b.neg a.neg :=
  lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp h (le_of_neg_le_neg k))

/-- The negative of a nonpositive ratio is nonnegative. -/
theorem neg_nonneg {x : FiniteRatio} (h : Le x zero) : Le zero x.neg :=
  le_congr neg_zero (equivalent_refl x.neg) (neg_le_neg h)

/-- The negative of a nonnegative ratio is nonpositive. -/
theorem neg_nonpos {x : FiniteRatio} (h : Le zero x) : Le x.neg zero :=
  le_congr (equivalent_refl x.neg) neg_zero (neg_le_neg h)

/-- The negative of a negative ratio is positive. -/
theorem neg_pos_of_neg {x : FiniteRatio} (h : Lt x zero) : Lt zero x.neg :=
  lt_congr neg_zero (equivalent_refl x.neg) (neg_lt_neg h)

/-- A ratio whose negative is positive is negative. -/
theorem neg_of_neg_pos {x : FiniteRatio} (h : Lt zero x.neg) : Lt x zero :=
  lt_congr (neg_neg x) neg_zero (neg_lt_neg h)

/-- A ratio is at most a difference exactly when its sum with the subtrahend is at most the
minuend. -/
theorem le_sub_iff_add_le {x y e : FiniteRatio} : Iff (Le e (y.sub x)) (Le (x.add e) y) :=
  Iff.intro (fun h => le_congr (equivalent_refl _) (add_sub_minuend x y) (add_le_add_left h x))
    (fun h => le_of_add_le_add_left (z := x)
      (le_congr (equivalent_refl _) (equivalent_symm (add_sub_minuend x y)) h))

/-- A difference is at most a ratio exactly when the minuend is at most the sum of the
subtrahend and that ratio. -/
theorem sub_le_iff_le_add {x y e : FiniteRatio} : Iff (Le (y.sub x) e) (Le y (x.add e)) :=
  Iff.intro (fun h => le_congr (add_sub_minuend x y) (equivalent_refl _) (add_le_add_left h x))
    (fun h => le_of_add_le_add_left (z := x)
      (le_congr (equivalent_symm (add_sub_minuend x y)) (equivalent_refl _) h))

/-- A difference is nonnegative exactly when the subtrahend is at most the minuend. -/
theorem sub_nonneg_iff {a b : FiniteRatio} : Iff (Le zero (b.sub a)) (Le a b) :=
  have unit : Equivalent (a.add zero) a := rationalRingLaws.add_zero a
  Iff.intro (fun h => le_congr unit (equivalent_refl b) (le_sub_iff_add_le.mp h))
    (fun h => le_sub_iff_add_le.mpr (le_congr (equivalent_symm unit) (equivalent_refl b) h))

/-- A difference is positive exactly when the subtrahend is strictly below the minuend. -/
theorem sub_pos_iff {a b : FiniteRatio} : Iff (Lt zero (b.sub a)) (Lt a b) :=
  have unit : Equivalent (a.add zero) a := rationalRingLaws.add_zero a
  Iff.intro
    (fun h => lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp h
      (sub_le_iff_le_add.mpr (le_congr (equivalent_refl b) (equivalent_symm unit) k))))
    (fun h => lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp h
      (le_congr (equivalent_refl b) unit (sub_le_iff_le_add.mp k))))

/-- Adding a positive ratio gives a strictly greater ratio. -/
theorem lt_add_of_pos {e : FiniteRatio} (h : Lt zero e) (x : FiniteRatio) : Lt x (x.add e) :=
  sub_pos_iff.mp
    (lt_congr (equivalent_refl zero) (equivalent_symm (add_sub_cancel_left x e)) h)

/-- Subtracting a positive ratio gives a strictly smaller ratio. -/
theorem sub_lt_of_pos {e : FiniteRatio} (h : Lt zero e) (x : FiniteRatio) : Lt (x.sub e) x :=
  sub_pos_iff.mp (lt_congr (equivalent_refl zero) (equivalent_symm (sub_sub_self x e)) h)

/-! ### Bounds of products -/

/-- A ratio is nonnegative exactly when its numerator is. -/
theorem zero_le_iff_num_nonneg {x : FiniteRatio} : Iff (Le zero x) (Int.NonNeg x.num) :=
  let p := x.num.mul Int.one
  let d := IntRatio.denominator x.denPred
  Iff.intro
    (fun h => Eq.subst (motive := Int.NonNeg)
      ((congrArg p.sub (Int.zero_mul d)).trans ((Int.add_zero p).trans (Int.mul_one x.num))) h)
    (ratio_le_of_gap zero x x (sub_zero x))

/-- A ratio is zero exactly when its numerator is. -/
theorem equivalent_zero_iff_num_eq_zero {x : FiniteRatio} :
    Iff (Equivalent x zero) (Eq x.num Int.zero) :=
  let d := IntRatio.denominator x.denPred
  Iff.intro
    (fun h => (Int.mul_one x.num).symm.trans (Eq.trans h (Int.zero_mul d)))
    (fun h => (Int.mul_one x.num).trans (h.trans (Int.zero_mul d).symm))

private theorem pos_of_succ (n d : Nat) : Lt zero ⟨Int.ofNat n.succ, d⟩ :=
  And.intro (zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk n.succ))
    (fun e => Int.ofNat_succ_ne_zero n (equivalent_zero_iff_num_eq_zero.mp (equivalent_symm e)))

/-- Zero is strictly below one. -/
theorem zero_lt_one : Lt zero one := pos_of_succ Nat.zero Nat.zero

/-- Zero is at most one. -/
theorem zero_le_one : Le zero one := le_of_lt zero_lt_one

/-- The product of zero with any ratio is zero. -/
theorem zero_mul (x : FiniteRatio) : Equivalent (zero.mul x) zero := rationalRingLaws.zero_mul x

/-- The product of one with a ratio is that ratio. -/
theorem one_mul (x : FiniteRatio) : Equivalent (one.mul x) x := rationalRingLaws.one_mul x

/-- The product of nonnegative ratios is nonnegative. -/
theorem mul_nonneg {a b : FiniteRatio} (ha : Le zero a) (hb : Le zero b) :
    Le zero (a.mul b) :=
  zero_le_iff_num_nonneg.mpr (ratio_nonneg_mul a b (zero_le_iff_num_nonneg.mp ha)
    (zero_le_iff_num_nonneg.mp hb))

/-- Multiplying on the left by a nonnegative ratio preserves bounds. -/
theorem mul_le_mul_of_nonneg_left {a b c : FiniteRatio} (hc : Le zero c) (h : Le a b) :
    Le (c.mul a) (c.mul b) :=
  sub_nonneg_iff.mp
    (le_congr (equivalent_refl zero) (mul_sub c b a) (mul_nonneg hc (sub_nonneg_iff.mpr h)))

/-- Multiplying on the right by a nonnegative ratio preserves bounds. -/
theorem mul_le_mul_of_nonneg_right {a b c : FiniteRatio} (hc : Le zero c) (h : Le a b) :
    Le (a.mul c) (b.mul c) :=
  le_congr (mul_comm c a) (mul_comm c b) (mul_le_mul_of_nonneg_left hc h)

/-- Multiplying on the left by a nonpositive ratio reverses bounds. -/
theorem mul_le_mul_of_nonpos_left {a b c : FiniteRatio} (hc : Le c zero) (h : Le a b) :
    Le (c.mul b) (c.mul a) :=
  le_of_neg_le_neg (le_congr (neg_mul c a) (neg_mul c b)
    (mul_le_mul_of_nonneg_left (neg_nonneg hc) h))

/-- Multiplying on the right by a nonpositive ratio reverses bounds. -/
theorem mul_le_mul_of_nonpos_right {a b c : FiniteRatio} (hc : Le c zero) (h : Le a b) :
    Le (b.mul c) (a.mul c) :=
  le_congr (mul_comm c b) (mul_comm c a) (mul_le_mul_of_nonpos_left hc h)

/-- Every ratio other than zero times its reciprocal is one. -/
theorem mul_inv_cancel_of_ne {x : FiniteRatio} (h : Not (Equivalent x zero)) :
    Equivalent (x.mul x.inv) one :=
  mul_inv_cancel x (fun e => h (equivalent_zero_iff_num_eq_zero.mpr e))

/-- Multiplying by a ratio other than zero and then by its reciprocal changes nothing. -/
theorem inv_mul_cancel_left {x : FiniteRatio} (h : Not (Equivalent x zero)) (y : FiniteRatio) :
    Equivalent (x.inv.mul (x.mul y)) y :=
  equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc x.inv x y))
    (equivalent_trans (mul_congr (equivalent_trans (mul_comm x.inv x) (mul_inv_cancel_of_ne h))
      (equivalent_refl y)) (one_mul y))

/-- Multiplying by the reciprocal of a ratio other than zero and then by the ratio changes
nothing. -/
theorem inv_mul_cancel_right {x : FiniteRatio} (h : Not (Equivalent x zero)) (y : FiniteRatio) :
    Equivalent ((y.mul x.inv).mul x) y :=
  let R := rationalRingLaws
  R.trans (R.mul_assoc y x.inv x)
    (R.trans (R.mul_congr (R.refl y) (R.trans (mul_comm x.inv x) (mul_inv_cancel_of_ne h)))
      (R.mul_one y))

/-- A common left factor other than zero may be cancelled. -/
theorem mul_left_cancel {a b c : FiniteRatio} (hc : Not (Equivalent c zero))
    (h : Equivalent (c.mul a) (c.mul b)) : Equivalent a b :=
  equivalent_trans (equivalent_symm (inv_mul_cancel_left hc a))
    (equivalent_trans (mul_congr (equivalent_refl c.inv) h) (inv_mul_cancel_left hc b))

/-- Multiplying on the left by a positive ratio preserves strict bounds. -/
theorem mul_lt_mul_of_pos_left {a b c : FiniteRatio} (hc : Lt zero c) (h : Lt a b) :
    Lt (c.mul a) (c.mul b) :=
  And.intro (mul_le_mul_of_nonneg_left hc.left h.left)
    (fun e => h.right (mul_left_cancel (ne_zero_of_pos hc) e))

/-- A common positive left factor may be cancelled from a bound. -/
theorem le_of_mul_le_mul_left {a b c : FiniteRatio} (hc : Lt zero c)
    (h : Le (c.mul a) (c.mul b)) : Le a b :=
  (lt_or_le b a).elim
    (fun g => False.elim (lt_iff_not_le.mp (mul_lt_mul_of_pos_left hc g) h)) (fun g => g)

/-- The product of positive ratios is positive. -/
theorem mul_pos {a b : FiniteRatio} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (a.mul b) :=
  lt_congr (mul_zero a) (equivalent_refl (a.mul b)) (mul_lt_mul_of_pos_left ha hb)

/-- Bounds may be multiplied when the smaller right factor and the larger left factor are
nonnegative. -/
theorem mul_le_mul {a b c d : FiniteRatio} (h : Le a b) (g : Le c d) (hc : Le zero c)
    (hb : Le zero b) : Le (a.mul c) (b.mul d) :=
  le_trans (mul_le_mul_of_nonneg_right hc h) (mul_le_mul_of_nonneg_left hb g)

/-- A product is zero exactly when one of its factors is zero. -/
theorem mul_eq_zero_iff {a b : FiniteRatio} :
    Iff (Equivalent (a.mul b) zero) (Or (Equivalent a zero) (Equivalent b zero)) :=
  Iff.intro
    (fun h => (equivalent_or_not a zero).elim Or.inl
      (fun ha => Or.inr (mul_left_cancel ha (equivalent_trans h (equivalent_symm (mul_zero a))))))
    (fun h => h.elim (fun ha => equivalent_trans (mul_congr ha (equivalent_refl b)) (zero_mul b))
      (fun hb => equivalent_trans (mul_congr (equivalent_refl a) hb) (mul_zero a)))

/-! ### Reciprocals and halves -/

/-- The reciprocal of zero is zero. -/
theorem inv_zero {x : FiniteRatio} (h : Equivalent x zero) : Equivalent x.inv zero :=
  Eq.subst (motive := fun a => Equivalent (inv ⟨a, x.denPred⟩) zero)
    (equivalent_zero_iff_num_eq_zero.mp h).symm (equivalent_refl zero)

/-- A ratio whose product with `x` is one is the reciprocal of `x`. -/
theorem equivalent_inv_of_mul_eq_one {x y : FiniteRatio} (h : Equivalent (x.mul y) one) :
    Equivalent y x.inv :=
  have hx : Not (Equivalent x zero) := fun e =>
    ne_zero_of_pos zero_lt_one
      (equivalent_trans (equivalent_symm h) (mul_eq_zero_iff.mpr (Or.inl e)))
  mul_left_cancel hx (equivalent_trans h (equivalent_symm (mul_inv_cancel_of_ne hx)))

/-- The reciprocal depends only on the value of a ratio. -/
theorem inv_congr {x y : FiniteRatio} (h : Equivalent x y) : Equivalent x.inv y.inv :=
  (equivalent_or_not x zero).elim
    (fun hx => equivalent_trans (inv_zero hx)
      (equivalent_symm (inv_zero (equivalent_trans (equivalent_symm h) hx))))
    (fun hx => equivalent_inv_of_mul_eq_one
      (equivalent_trans (mul_congr (equivalent_symm h) (equivalent_refl x.inv))
        (mul_inv_cancel_of_ne hx)))

/-- Taking the reciprocal twice gives back the value of a ratio. -/
theorem inv_inv (x : FiniteRatio) : Equivalent x.inv.inv x :=
  (equivalent_or_not x zero).elim
    (fun hx => equivalent_trans (inv_zero (inv_zero hx)) (equivalent_symm hx))
    (fun hx => equivalent_symm (equivalent_inv_of_mul_eq_one
      (equivalent_trans (mul_comm x.inv x) (mul_inv_cancel_of_ne hx))))

/-- A reciprocal is zero exactly when the ratio is. -/
theorem inv_eq_zero_iff {x : FiniteRatio} : Iff (Equivalent x.inv zero) (Equivalent x zero) :=
  Iff.intro (fun h => equivalent_trans (equivalent_symm (inv_inv x)) (inv_zero h)) inv_zero

/-- The reciprocal of a negative is the negative of the reciprocal. -/
theorem inv_neg (x : FiniteRatio) : Equivalent x.neg.inv x.inv.neg :=
  have neg_of_zero : ∀ {y : FiniteRatio}, Equivalent y zero → Equivalent y.neg zero :=
    fun h => equivalent_trans (neg_congr h) neg_zero
  (equivalent_or_not x zero).elim
    (fun hx => equivalent_trans (inv_zero (neg_of_zero hx))
      (equivalent_symm (neg_of_zero (inv_zero hx))))
    (fun hx => equivalent_symm (equivalent_inv_of_mul_eq_one
      (equivalent_trans (neg_mul x x.inv.neg)
        (equivalent_trans (neg_congr (mul_neg x x.inv))
          (equivalent_trans (neg_neg (x.mul x.inv)) (mul_inv_cancel_of_ne hx))))))

/-- The reciprocal of a product is the product of the reciprocals. -/
theorem inv_mul (x y : FiniteRatio) : Equivalent (x.mul y).inv (x.inv.mul y.inv) :=
  (equivalent_or_not x zero).elim
    (fun hx => equivalent_trans (inv_zero (mul_eq_zero_iff.mpr (Or.inl hx)))
      (equivalent_symm (mul_eq_zero_iff.mpr (Or.inl (inv_zero hx)))))
    (fun hx => (equivalent_or_not y zero).elim
      (fun hy => equivalent_trans (inv_zero (mul_eq_zero_iff.mpr (Or.inr hy)))
        (equivalent_symm (mul_eq_zero_iff.mpr (Or.inr (inv_zero hy)))))
      (fun hy => equivalent_symm (equivalent_inv_of_mul_eq_one
        (equivalent_trans (mul_mul_mul_comm x y x.inv y.inv)
          (equivalent_trans (mul_congr (mul_inv_cancel_of_ne hx) (mul_inv_cancel_of_ne hy))
            (one_mul one))))))

/-- A reciprocal is positive exactly when the ratio is. -/
theorem inv_pos_iff {x : FiniteRatio} : Iff (Lt zero x.inv) (Lt zero x) :=
  have forward : ∀ {y : FiniteRatio}, Lt zero y → Lt zero y.inv := fun {y} hy =>
    lt_iff_not_le.mpr (fun k => lt_iff_not_le.mp zero_lt_one
      (le_congr (mul_inv_cancel_of_ne (ne_zero_of_pos hy)) (mul_zero y)
        (mul_le_mul_of_nonneg_left hy.left k)))
  Iff.intro (fun h => lt_congr (equivalent_refl zero) (inv_inv x) (forward h)) forward

/-- Reciprocals reverse bounds between positive ratios. -/
theorem inv_le_inv_of_pos {a b : FiniteRatio} (ha : Lt zero a) (h : Le a b) :
    Le b.inv a.inv :=
  have hb : Lt zero b := lt_of_lt_of_le ha h
  le_of_mul_le_mul_left ha (le_congr (equivalent_refl (a.mul b.inv))
    (equivalent_trans (mul_inv_cancel_of_ne (ne_zero_of_pos hb))
      (equivalent_symm (mul_inv_cancel_of_ne (ne_zero_of_pos ha))))
    (mul_le_mul_of_nonneg_right (inv_pos_iff.mpr hb).left h))

/-- A reciprocal is negative exactly when the ratio is. -/
theorem inv_lt_zero_iff {x : FiniteRatio} : Iff (Lt x.inv zero) (Lt x zero) :=
  Iff.intro
    (fun h => neg_of_neg_pos (inv_pos_iff.mp
      (lt_congr (equivalent_refl zero) (equivalent_symm (inv_neg x)) (neg_pos_of_neg h))))
    (fun h => neg_of_neg_pos (lt_congr (equivalent_refl zero) (inv_neg x)
      (inv_pos_iff.mpr (neg_pos_of_neg h))))

/-- The reciprocal of a nonnegative ratio is nonnegative. -/
theorem inv_nonneg {x : FiniteRatio} (h : Le zero x) : Le zero x.inv :=
  (lt_or_le x.inv zero).elim
    (fun g => False.elim (lt_iff_not_le.mp (inv_lt_zero_iff.mp g) h)) (fun g => g)

/-- The reciprocal of a nonpositive ratio is nonpositive. -/
theorem inv_nonpos {x : FiniteRatio} (h : Le x zero) : Le x.inv zero :=
  (lt_or_le zero x.inv).elim
    (fun g => False.elim (lt_iff_not_le.mp (inv_pos_iff.mp g) h)) (fun g => g)

/-- Reciprocals reverse bounds between negative ratios. -/
theorem inv_le_inv_of_neg {a b : FiniteRatio} (hb : Lt b zero) (h : Le a b) :
    Le b.inv a.inv :=
  le_of_neg_le_neg (le_congr (inv_neg a) (inv_neg b)
    (inv_le_inv_of_pos (neg_pos_of_neg hb) (neg_le_neg h)))

/-- Reciprocals reverse bounds between ratios of the same sign. -/
theorem inv_le_inv_of_same_sign {x y : FiniteRatio}
    (s : Or (And (Lt zero x) (Lt zero y)) (And (Lt x zero) (Lt y zero)))
    (h : Le x y) : Le y.inv x.inv :=
  s.elim (fun p => inv_le_inv_of_pos p.left h) (fun n => inv_le_inv_of_neg n.right h)

/-- For ratios of the same sign, the reciprocal of one is at most the other exactly when the
reciprocal of the other is at most the one. -/
theorem inv_le_comm {x y : FiniteRatio}
    (s : Or (And (Lt zero x) (Lt zero y)) (And (Lt x zero) (Lt y zero))) :
    Iff (Le x.inv y) (Le y.inv x) :=
  Iff.intro
    (fun h => le_congr (equivalent_refl y.inv) (inv_inv x) (inv_le_inv_of_same_sign
      (s.elim (fun p => Or.inl (And.intro (inv_pos_iff.mpr p.left) p.right))
        (fun n => Or.inr (And.intro (inv_lt_zero_iff.mpr n.left) n.right))) h))
    (fun h => le_congr (equivalent_refl x.inv) (inv_inv y) (inv_le_inv_of_same_sign
      (s.elim (fun p => Or.inl (And.intro (inv_pos_iff.mpr p.right) p.left))
        (fun n => Or.inr (And.intro (inv_lt_zero_iff.mpr n.right) n.left))) h))

/-- For ratios of the same sign, one is at most the reciprocal of the other exactly when the other
is at most the reciprocal of the one. -/
theorem le_inv_comm {x y : FiniteRatio}
    (s : Or (And (Lt zero x) (Lt zero y)) (And (Lt x zero) (Lt y zero))) :
    Iff (Le x y.inv) (Le y x.inv) :=
  Iff.intro
    (fun h => le_congr (inv_inv y) (equivalent_refl x.inv) (inv_le_inv_of_same_sign
      (s.elim (fun p => Or.inl (And.intro p.left (inv_pos_iff.mpr p.right)))
        (fun n => Or.inr (And.intro n.left (inv_lt_zero_iff.mpr n.right)))) h))
    (fun h => le_congr (inv_inv x) (equivalent_refl y.inv) (inv_le_inv_of_same_sign
      (s.elim (fun p => Or.inl (And.intro p.right (inv_pos_iff.mpr p.left)))
        (fun n => Or.inr (And.intro n.right (inv_lt_zero_iff.mpr n.left)))) h))

/-- One half of a ratio. -/
def half (x : FiniteRatio) : FiniteRatio := x.mul ⟨Int.one, Nat.zero.succ⟩

/-- Two halves of a ratio add up to it. -/
theorem half_add_half (x : FiniteRatio) : Equivalent (x.half.add x.half) x :=
  let h : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
  have unit : Equivalent (h.add h) one := Omega.rfl
  equivalent_trans (equivalent_symm (rationalRingLaws.mul_add x h h))
    (equivalent_trans (mul_congr (equivalent_refl x) unit) (rationalRingLaws.mul_one x))

/-- Half of a positive ratio is positive. -/
theorem half_pos {x : FiniteRatio} (h : Lt zero x) : Lt zero x.half :=
  mul_pos h (pos_of_succ Nat.zero Nat.zero.succ)

/-- Halving depends only on the value of a ratio. -/
theorem half_congr {x y : FiniteRatio} (h : Equivalent x y) : Equivalent x.half y.half :=
  mul_congr h (equivalent_refl _)

/-- A ratio whose double is at most `e` is at most half of `e`. -/
theorem le_half_of_add_self_le {x e : FiniteRatio} (h : Le (x.add x) e) : Le x e.half :=
  (lt_or_le e.half x).elim
    (fun l => False.elim (lt_iff_not_le.mp (add_lt_add_of_lt_of_le l l.left)
      (le_trans h (ge_of_equivalent (half_add_half e)))))
    (fun g => g)

/-- For a positive ratio `a`, a ratio that is at most `e / (2 a)` has a product with `a` of at most
`e / 2`. -/
theorem mul_le_half_of_pos {a w e : FiniteRatio} (ha : Lt zero a)
    (h : Le w (e.mul (a.add a).inv)) : Le (a.mul w) e.half :=
  let R := rationalRingLaws
  let d := a.add a
  have hd : Lt zero d := lt_of_lt_of_le ha (lt_add_of_pos ha a).left
  le_half_of_add_self_le (le_congr (R.add_mul a a w)
    (R.trans (mul_comm d (e.mul d.inv)) (inv_mul_cancel_right (ne_zero_of_pos hd) e))
    (mul_le_mul_of_nonneg_left hd.left h))

/-- A ratio strictly below a sum is itself a sum of two ratios strictly below the two terms. -/
theorem split_lt_add {a b x : FiniteRatio} (h : Lt x (a.add b)) :
    Exists (fun p => Exists (fun q =>
      And (Equivalent (p.add q) x) (And (Lt p a) (Lt q b)))) :=
  let R := rationalRingLaws
  let c := (a.add b).sub x
  let e := c.half
  have he : Lt zero e := half_pos (sub_pos_iff.mpr h)
  Exists.intro (a.sub e) (Exists.intro (b.sub e) (And.intro
    (R.trans (R.add_add_add_comm a e.neg b e.neg)
      (R.trans (R.add_congr (R.refl (a.add b))
        (R.trans (R.symm (R.neg_add e e)) (neg_congr (half_add_half c))))
        (sub_sub_self (a.add b) x)))
    (And.intro (sub_lt_of_pos he a) (sub_lt_of_pos he b))))

end Omega.FiniteRatio
