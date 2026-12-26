/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
public import OmegaMath.Data.FiniteRatio.NatDiv

/-!
Omega original.

The powers of two and of one half as exact finite ratios: sums, products, order, and explicit
exponents that place a given ratio between two of them.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

/-- The ratio `2^-k`. -/
def dyadic (k : Nat) : FiniteRatio := natDiv Nat.one (Nat.one.succ.pow k)

/-- The ratio `2^s`. -/
def twoPow (s : Nat) : FiniteRatio := natDiv (Nat.one.succ.pow s) Nat.one

/-- `2^-k` is positive. -/
theorem dyadic_pos (k : Nat) : Lt zero (dyadic k) := natDiv_pos Nat.zero_lt_one _

/-- `2^s` is positive. -/
theorem twoPow_pos (s : Nat) : Lt zero (twoPow s) := natDiv_pos (Nat.two_pow_pos s) _

/-- `2^-0` is one. -/
theorem dyadic_zero : Equivalent (dyadic Nat.zero) one := equivalent_refl one

/-- `2^-k * 2^-s = 2^-(k + s)`. -/
theorem dyadic_mul (k s : Nat) :
    Equivalent ((dyadic k).mul (dyadic s)) (dyadic (k.add s)) :=
  equivalent_trans (natDiv_mul Nat.one Nat.one (Nat.two_pow_pos k) (Nat.two_pow_pos s))
    (Eq.subst (motive := fun d => Equivalent
        (natDiv (Nat.one.mul Nat.one) ((Nat.one.succ.pow k).mul (Nat.one.succ.pow s)))
        (natDiv Nat.one d)) (Nat.pow_add Nat.one.succ k s).symm
      (Eq.subst (motive := fun m => Equivalent
          (natDiv m ((Nat.one.succ.pow k).mul (Nat.one.succ.pow s))) _)
        (Nat.one_mul Nat.one).symm (equivalent_refl _)))

/-- `2^-(k + 1) + 2^-(k + 1) = 2^-k`. -/
theorem dyadic_add_self (k : Nat) :
    Equivalent ((dyadic k.succ).add (dyadic k.succ)) (dyadic k) :=
  let R := rationalRingLaws
  let h := dyadic Nat.one
  have halves : Equivalent (h.add h) one := Omega.rfl
  have split : Equivalent (dyadic k.succ) ((dyadic k).mul h) :=
    equivalent_symm (dyadic_mul k Nat.one)
  R.trans (R.add_congr split split) (R.trans (R.symm (R.mul_add (dyadic k) h h))
    (R.trans (R.mul_congr (R.refl _) halves) (R.mul_one _)))

/-- `2^-m` is at most `2^-k` exactly when `k` is at most `m`. -/
theorem dyadic_le_iff {k m : Nat} : Iff (Le (dyadic m) (dyadic k)) (Nat.le k m) :=
  have cross : Iff (Le (dyadic m) (dyadic k))
      (Nat.le (Nat.one.mul (Nat.one.succ.pow k)) (Nat.one.mul (Nat.one.succ.pow m))) :=
    natDiv_le_iff (Nat.two_pow_pos m) (Nat.two_pow_pos k)
  Iff.intro
    (fun h => (Arithmetic.le_or_lt k m).elim (fun l => l) (fun l => False.elim (
      have grow : Nat.le (Nat.one.succ.pow m.succ) (Nat.one.succ.pow m) :=
        Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two l)
          (Eq.subst (motive := fun x => Nat.le x (Nat.one.succ.pow m)) (Nat.one_mul _)
            (Eq.subst (motive := Nat.le (Nat.one.mul (Nat.one.succ.pow k)))
              (Nat.one_mul (Nat.one.succ.pow m)) (cross.mp h)))
      Nat.not_le_of_lt (Eq.subst (motive := Nat.lt (Nat.one.succ.pow m)) (Nat.two_pow_succ m).symm
        (Nat.add_le_add_left (Nat.two_pow_pos m) _)) grow)))
    (fun h => cross.mpr
      (Nat.mul_le_mul_left Nat.one (Nat.pow_le_pow_right Nat.zero_lt_two h)))

/-- `2^s * 2^-(k + s) = 2^-k`. -/
theorem twoPow_mul_dyadic (s k : Nat) :
    Equivalent ((twoPow s).mul (dyadic (k.add s))) (dyadic k) :=
  let P := Nat.one.succ.pow
  equivalent_trans (natDiv_mul (P s) Nat.one Nat.zero_lt_one (Nat.two_pow_pos (k.add s)))
    ((natDiv_equivalent_iff (Arithmetic.mul_pos Nat.zero_lt_one (Nat.two_pow_pos (k.add s)))
      (Nat.two_pow_pos k)).mpr
      ((congrArg (fun x : Nat => x.mul (P k)) (Nat.mul_one (P s))).trans
        ((Nat.pow_add' Nat.one.succ k s).symm.trans
          ((Nat.one_mul (P (k.add s))).symm.trans
            (Nat.one_mul (Nat.one.mul (P (k.add s)))).symm))))

/-- The reciprocal of `2^-k` is `2^k`. -/
theorem dyadic_inv (k : Nat) : Equivalent (dyadic k).inv (twoPow k) :=
  natDiv_inv Nat.zero_lt_one (Nat.two_pow_pos k)

/-! ### Explicit exponents -/

/-- Every natural number is strictly below its power of two. -/
theorem lt_two_pow (n : Nat) : Nat.lt n (Nat.one.succ.pow n) :=
  Nat.rec (motive := fun n => Nat.lt n (Nat.one.succ.pow n)) Nat.zero_lt_one
    (fun n ih => Eq.subst (motive := Nat.lt n.succ) (Nat.two_pow_succ n).symm
      (Nat.le_trans (Nat.add_le_add_right ih Nat.one)
        (Nat.add_le_add_left (Nat.two_pow_pos n) _))) n

/-- A positive ratio with denominator `d + 1` is at least `2^-d`. -/
theorem dyadic_le_of_pos {x : FiniteRatio} (h : Lt zero x) : Le (dyadic x.denPred) x :=
  (Int.nonneg_def.mp (zero_le_iff_num_nonneg.mp h.left)).elim (fun n e =>
    let d := x.denPred
    have hn : Nat.lt Nat.zero n := Arithmetic.pos_of_ne_zero (fun z =>
      ne_zero_of_pos h (equivalent_zero_iff_num_eq_zero.mpr (e.trans (congrArg Int.ofNat z))))
    Eq.subst (motive := fun a => Le (dyadic d) ⟨a, d⟩) e.symm
      ((natDiv_le_iff (m' := n) (n' := d.succ) (Nat.two_pow_pos d)
        (Nat.succ_le_succ (Nat.zero_le d))).mpr (Nat.mul_le_mul hn (lt_two_pow d))))

/-- The absolute value of a ratio with numerator `n` is at most `2^|n|`. -/
theorem abs_le_twoPow (x : FiniteRatio) : Le x.abs (twoPow x.num.natAbs) :=
  have small : ∀ n d, Le (natDiv n d) (twoPow n) := fun n d =>
    have hd : Nat.lt Nat.zero d.pred.succ := Nat.succ_le_succ (Nat.zero_le _)
    (natDiv_le_iff (m := n) (n := d.pred.succ) hd Nat.zero_lt_one).mpr
      (Nat.mul_le_mul (Arithmetic.le_of_lt (lt_two_pow n)) hd)
  Int.rec (motive := fun a => Le (abs ⟨a, x.denPred⟩) (twoPow a.natAbs))
    (fun n => le_trans (le_of_equivalent (abs_of_nonneg (natDiv_nonneg n x.denPred.succ)))
      (small n x.denPred.succ))
    (fun n =>
      have e := abs_neg (natDiv n.succ x.denPred.succ)
      le_trans (le_of_equivalent (equivalent_trans e
        (abs_of_nonneg (natDiv_nonneg n.succ x.denPred.succ)))) (small n.succ x.denPred.succ))
    x.num

end Omega.FiniteRatio
