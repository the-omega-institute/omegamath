/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Nonnegative
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic

/-!
Omega original.

Sequences for which the level shifts of sums, products and inverses cannot be made smaller.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero natDiv dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

private abbrev two : Nat := Nat.one.succ

private theorem dyadic_le_twoPow (j s : Nat) : Le (dyadic j) (twoPow s) :=
  (FiniteRatio.natDiv_le_iff (Nat.two_pow_pos j) Nat.zero_lt_one).mpr
    (Arithmetic.mul_pos (Nat.two_pow_pos s) (Nat.two_pow_pos j))

private theorem dyadic_lt_twoPow {j s : Nat} (h : Nat.lt Nat.zero (s.add j)) :
    Lt (dyadic j) (twoPow s) :=
  (FiniteRatio.natDiv_lt_iff (Nat.two_pow_pos j) Nat.zero_lt_one).mpr
    (Eq.subst (motive := Nat.lt (Nat.one.mul Nat.one)) (Nat.pow_add two s j)
      (Arithmetic.lt_of_le_of_lt h (FiniteRatio.lt_two_pow (s.add j))))

/-! ### Sums -/

/-- The extra level of `isDyadic_add` is needed for each summand. For `[0, 2^-j]` added to itself,
if one summand is read at a level `m ≤ k`, the sum is wider than `2^-k`, whatever level `n` of the
other summand is used. -/
theorem add_shrinking_early_too_wide {k m : Nat} (l : Nat.le m k) (n : Nat) :
    And (Lt (dyadic k) ((shrinking m).add (shrinking n)).width)
      (Lt (dyadic k) ((shrinking n).add (shrinking m)).width) :=
  have value : ∀ i j, Equivalent ((shrinking i).add (shrinking j)).width
      ((dyadic i).add (dyadic j)) := fun i j =>
    equivalent_trans (width_add (shrinking i) (shrinking j))
      (FiniteRatio.add_congr (FiniteRatio.sub_zero _) (FiniteRatio.sub_zero _))
  have wide : Lt (dyadic k) ((dyadic m).add (dyadic n)) :=
    FiniteRatio.lt_of_le_of_lt (FiniteRatio.dyadic_le_iff.mpr l)
      (FiniteRatio.lt_add_of_pos (FiniteRatio.dyadic_pos n) (dyadic m))
  And.intro
    (FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (value m n)) wide)
    (FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (equivalent_trans (value n m)
      (rationalRingLaws.add_comm (dyadic n) (dyadic m)))) wide)

/-! ### Products -/

/-- The interval `[2^s - 2^-j, 2^s]` at level `j`. -/
def below (s : Nat) : Nat → RatioInterval := fun j => ⟨(twoPow s).sub (dyadic j), twoPow s⟩

private theorem below_nonneg (s j : Nat) : Le zero (below s j).lower :=
  FiniteRatio.sub_nonneg_iff.mpr (dyadic_le_twoPow j s)

/-- The intervals `[2^s - 2^-j, 2^s]` are ordered, nested and at the dyadic rate. -/
theorem isDyadic_below (s : Nat) : IsDyadic (below s) :=
  have width : ∀ j, Equivalent (below s j).width (dyadic j) := fun j =>
    FiniteRatio.sub_sub_self (twoPow s) (dyadic j)
  IsDyadic.mk
    (fun j => FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (width j)) (FiniteRatio.dyadic_pos j).left))
    (fun _ _ l => And.intro
      (FiniteRatio.add_le_add (FiniteRatio.le_refl _)
        (FiniteRatio.neg_le_neg (FiniteRatio.dyadic_le_iff.mpr l))) (FiniteRatio.le_refl _))
    (fun j => FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.abs_congr (width j))
      (FiniteRatio.abs_of_nonneg (FiniteRatio.dyadic_pos j).left)))

/-- The magnitude of `[2^s - 2^-j, 2^s]` is at most `2^s`. -/
theorem magnitude_below_le (s j : Nat) : Le (below s j).magnitude (twoPow s) :=
  have o := (isDyadic_below s).ordered j
  FiniteRatio.max_le
    (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
      (FiniteRatio.abs_of_nonneg (below_nonneg s j))) o)
    (FiniteRatio.le_of_equivalent
      (FiniteRatio.abs_of_nonneg (FiniteRatio.le_trans (below_nonneg s j) o)))

private theorem second_too_wide {s t k : Nat} (h : Nat.lt Nat.zero (t.add (k.add s))) (n : Nat) :
    Lt (dyadic k) ((below s n).mul (below t (k.add s))).width :=
  let R := rationalRingLaws
  let A := twoPow s
  let B := twoPow t
  let d := dyadic n
  let e := dyadic (k.add s)
  have same := mul_same_of_nonneg (I := below s n) (J := below t (k.add s)) (below_nonneg _ _)
    (below_nonneg _ _) ((isDyadic_below s).ordered n) ((isDyadic_below t).ordered (k.add s))
  have value : Equivalent ((below s n).mul (below t (k.add s))).width
      ((dyadic k).add (d.mul (B.sub e))) :=
    R.trans (R.sub_congr same.right same.left)
      (R.trans (FiniteRatio.mul_sub_mul A B (A.sub d) (B.sub e))
        (R.add_congr
          (R.trans (R.mul_congr (R.refl A) (FiniteRatio.sub_sub_self B e))
            (FiniteRatio.twoPow_mul_dyadic s k))
          (R.mul_congr (FiniteRatio.sub_sub_self A d) (R.refl _))))
  FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm value)
    (FiniteRatio.lt_add_of_pos (FiniteRatio.mul_pos (FiniteRatio.dyadic_pos n)
      (FiniteRatio.sub_pos_iff.mpr (dyadic_lt_twoPow h))) (dyadic k))

/-- The extra level of `isDyadic_mul` is needed for each factor and for all `s` and `t`. The
sequences `[2^s - 2^-j, 2^s]` and `[2^t - 2^-j, 2^t]` have magnitudes at most `2^s` and `2^t`. If
the first is read at level `k + t`, or the second at level `k + s`, the product is wider than
`2^-k`, whatever level `n` of the other factor is used, for all `k`, `s`, `t`
that are not all zero. -/
theorem mul_below_too_wide {s t k : Nat} (h : Nat.lt Nat.zero ((k.add s).add t)) (n : Nat) :
    And (Lt (dyadic k) ((below s (k.add t)).mul (below t n)).width)
      (Lt (dyadic k) ((below s n).mul (below t (k.add s))).width) :=
  have comm := RatioInterval.mul_comm (below t n) (below s (k.add t))
  And.intro
    (FiniteRatio.lt_congr (equivalent_refl _)
      (rationalRingLaws.sub_congr comm.right comm.left)
      (second_too_wide (s := t) (t := s) (k := k)
        (Eq.subst (motive := Nat.lt Nat.zero)
          ((congrArg (fun x : Nat => x.add t) (Nat.add_comm k s)).trans (Nat.add_assoc s k t)) h)
        n))
    (second_too_wide (Eq.subst (motive := Nat.lt Nat.zero) (Nat.add_comm (k.add s) t) h) n)

private theorem lt_width_of_inside {x : FiniteRatio} {I J : RatioInterval} (h : Lt x I.width)
    (i : Inside I J) : Lt x J.width :=
  FiniteRatio.lt_of_lt_of_le h
    (FiniteRatio.add_le_add i.right (FiniteRatio.neg_le_neg i.left))

/-- For `[2^s - 2^-j, 2^s]` times `[2^t - 2^-j, 2^t]`, every level `m ≤ k + t` of the first factor
gives a product wider than `2^-k`, whatever level `n` of the second factor is used, and so does
every level `m ≤ k + s` of the second factor with any level `n` of the first, for all `k`, `s`, `t`
that are not all zero. -/
theorem mul_below_early_too_wide {s t k : Nat} (h : Nat.lt Nat.zero ((k.add s).add t))
    (m n : Nat) :
    And (Nat.le m (k.add t) → Lt (dyadic k) ((below s m).mul (below t n)).width)
      (Nat.le m (k.add s) → Lt (dyadic k) ((below s n).mul (below t m)).width) :=
  have I := isDyadic_below s
  have J := isDyadic_below t
  have tight := mul_below_too_wide h n
  And.intro
    (fun l => lt_width_of_inside tight.left (mul_inside (I.ordered (k.add t)) (J.ordered n)
      (I.nested m (k.add t) l) (J.nested n n (Nat.le_refl n))))
    (fun l => lt_width_of_inside tight.right (mul_inside (I.ordered n) (J.ordered (k.add s))
      (I.nested n n (Nat.le_refl n)) (J.nested m (k.add s) l)))

/-! ### Inverses -/

/-- The interval `[2^-t, 2^-t + 2^-j]` at level `j`. -/
def above (t : Nat) : Nat → RatioInterval := fun j =>
  ⟨dyadic t, (dyadic t).add (dyadic j)⟩

/-- The intervals `[2^-t, 2^-t + 2^-j]` are ordered, nested and at the dyadic rate. -/
theorem isDyadic_above (t : Nat) : IsDyadic (above t) :=
  have width : ∀ j, Equivalent (above t j).width (dyadic j) := fun j =>
    FiniteRatio.add_sub_cancel_left (dyadic t) (dyadic j)
  IsDyadic.mk
    (fun j => (FiniteRatio.lt_add_of_pos (FiniteRatio.dyadic_pos j) (dyadic t)).left)
    (fun _ _ l => And.intro (FiniteRatio.le_refl _)
      (FiniteRatio.add_le_add (FiniteRatio.le_refl _) (FiniteRatio.dyadic_le_iff.mpr l)))
    (fun j => FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.abs_congr (width j))
      (FiniteRatio.abs_of_nonneg (FiniteRatio.dyadic_pos j).left)))

/-- The inverse of `[1/T, 1/T + 1/M]` has width `T² / (M + T)`. -/
private theorem width_inv_above (t j : Nat) :
    Equivalent (above t j).inv.width
      (natDiv ((two.pow t).mul (two.pow t)) ((two.pow j).add (two.pow t))) :=
  let R := rationalRingLaws
  let T := two.pow t
  let M := two.pow j
  have hT := Nat.two_pow_pos t
  have hM := Nat.two_pow_pos j
  have hS : Nat.lt Nat.zero (M.add T) := Nat.le_trans hM (Nat.le_add_right M T)
  have sum : Equivalent (above t j).upper (natDiv (M.add T) (T.mul M)) :=
    Eq.subst (motive := fun x => Equivalent (above t j).upper (natDiv x (T.mul M)))
      (Eq.map₂ Nat.add (Nat.one_mul M) (Nat.one_mul T))
      (FiniteRatio.natDiv_add Nat.one Nat.one hT hM)
  have up : Equivalent (above t j).upper.inv (natDiv (T.mul M) (M.add T)) :=
    R.trans (FiniteRatio.inv_congr sum) (FiniteRatio.natDiv_inv hS (Arithmetic.mul_pos hT hM))
  have down : Equivalent (above t j).lower.inv (natDiv T Nat.one) :=
    FiniteRatio.natDiv_inv Nat.zero_lt_one hT
  R.trans (R.sub_congr down up)
    (Eq.subst (motive := fun x => Equivalent ((natDiv T Nat.one).sub (natDiv (T.mul M) (M.add T)))
        (natDiv (T.mul T) x)) (Nat.one_mul (M.add T))
      (FiniteRatio.natDiv_sub Nat.zero_lt_one hS
        ((congrArg (fun x : Nat => x.add (T.mul T)) (Nat.mul_one (T.mul M))).trans
          (Nat.mul_add T M T).symm)))

/-- The shift `2 t` of `isDyadic_inv` cannot be lowered when `k + t ≥ 2`. The intervals
`[2^-t, 2^-t + 2^-j]` have distance `2^-t` from zero, and the inverse of any level `m < k + 2 t` is
wider than `2^-k`, for all `k` and `t` with `k + t ≥ 2`. This condition is not redundant: for
`k + t = 1` level `k + 2 t - 1` already suffices for every sequence at the dyadic rate at that
distance on one side of zero, which is not proved here. -/
theorem inv_above_too_wide {t k m : Nat} (h : Nat.le Nat.one.succ (k.add t))
    (l : Nat.lt m (k.add (t.add t))) : Lt (dyadic k) (above t m).inv.width :=
  let T := two.pow t
  let M := two.pow m
  let E := two.pow (k.add (t.add t))
  have hS : Nat.lt Nat.zero (M.add T) :=
    Nat.le_trans (Nat.two_pow_pos m) (Nat.le_add_right M T)
  have hM : Nat.le (M.mul two) E := Nat.pow_le_pow_right (Nat.zero_lt_succ Nat.one) l
  have room : Nat.le (t.succ.succ) (k.add (t.add t)) :=
    Eq.subst (motive := Nat.le t.succ.succ) (Nat.add_assoc k t t)
      (Eq.subst (motive := fun x => Nat.le x ((k.add t).add t)) (Nat.add_comm two t)
        (Nat.add_le_add_right h t))
  have hT : Nat.lt (T.mul two) E :=
    have x : Nat.lt Nat.zero (T.mul two) := Nat.two_pow_pos t.succ
    Nat.le_trans (Eq.subst (motive := Nat.lt (T.mul two)) (Nat.mul_two (T.mul two)).symm
      (Nat.add_lt_add_left x (T.mul two)))
      (Nat.pow_le_pow_right (Nat.zero_lt_succ Nat.one) room)
  have small : Nat.lt (M.add T) E := (Arithmetic.le_or_lt E (M.add T)).elim
    (fun g => False.elim (Nat.not_le_of_lt
      (Eq.subst (motive := Nat.lt ((M.mul two).add (T.mul two))) (Nat.mul_two E).symm
        (Arithmetic.lt_of_le_of_lt (Nat.add_le_add_right hM _) (Nat.add_lt_add_left hT E)))
      (Eq.subst (motive := Nat.le (E.mul two)) (Nat.add_mul M T two)
        (Nat.mul_le_mul_right two g)))) (fun g => g)
  have power : Eq E ((T.mul T).mul (two.pow k)) :=
    (Nat.pow_add two k (t.add t)).trans ((congrArg (two.pow k).mul (Nat.pow_add two t t)).trans
      (Nat.mul_comm _ _))
  FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (width_inv_above t m))
    ((FiniteRatio.natDiv_lt_iff (Nat.two_pow_pos k) hS).mpr
      (Eq.subst (motive := fun x => Nat.lt x ((T.mul T).mul (two.pow k)))
        (Nat.one_mul (M.add T)).symm (Eq.subst (motive := Nat.lt (M.add T)) power small)))

end Omega.RatioInterval.Sequence
