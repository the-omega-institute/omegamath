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

/-- A ratio that exceeds `y` by at most `K * 2 ^ -k` for every `k` is at most `y`. -/
theorem le_of_forall_dyadic {x y K : FiniteRatio}
    (h : ∀ k, Le x (y.add (K.mul (dyadic k)))) : Le x y :=
  (lt_or_le y x).elim
    (fun gap =>
      let s := K.num.natAbs
      let m := (x.sub y).denPred
      let k := m.succ.add s
      have small : Le (dyadic m) (x.sub y) :=
        dyadic_le_of_pos (sub_pos_iff.mpr gap)
      have bound : Le (x.sub y) (dyadic m.succ) :=
        le_trans (sub_le_iff_le_add.mpr (h k))
          (le_trans
            (mul_le_mul_of_nonneg_right
              (le_of_lt (dyadic_pos k))
              (le_trans (le_abs_self K) (abs_le_twoPow K)))
            (le_of_equivalent (twoPow_mul_dyadic s m.succ)))
      False.elim (Nat.lt_irrefl m
        (dyadic_le_iff.mp (le_trans small bound))))
    (fun done => done)

/-- The least natural number `s` with `x ≤ 2 ^ s`, by counting up. The search never goes beyond the
absolute value of the numerator. -/
def leastExponent (x : FiniteRatio) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero
    (fun j s => Int.rec (motive := fun _ => Nat) (fun _ => s) (fun _ => j.succ)
      ((twoPow s).sub x).num) x.num.natAbs

private theorem le_or_not_by_sign (x y : FiniteRatio) (a b : Nat) :
    let pick := Int.rec (motive := fun _ => Nat) (fun _ => a) (fun _ => b) (y.sub x).num
    Or (And (Eq pick a) (Le x y)) (And (Eq pick b) (Not (Le x y))) :=
  Int.rec (motive := fun t => (Le x y → Int.NonNeg t) → (Int.NonNeg t → Le x y) →
      let pick := Int.rec (motive := fun _ => Nat) (fun _ => a) (fun _ => b) t
      Or (And (Eq pick a) (Le x y)) (And (Eq pick b) (Not (Le x y))))
    (fun n _ back => Or.inl (And.intro rfl (back (Int.NonNeg.mk n))))
    (fun _ go _ => Or.inr (And.intro rfl (fun h =>
      (Int.nonneg_def.mp (go h)).elim (fun _ e => Int.noConfusion e))))
    (y.sub x).num (fun h => zero_le_iff_num_nonneg.mp (sub_nonneg_iff.mpr h))
    (fun h => sub_nonneg_iff.mp (zero_le_iff_num_nonneg.mpr h))

private theorem leastExponent_search (x : FiniteRatio) (n : Nat) :
    let s := Nat.rec (motive := fun _ => Nat) Nat.zero
      (fun j s => Int.rec (motive := fun _ => Nat) (fun _ => s) (fun _ => j.succ)
        ((twoPow s).sub x).num) n
    And (Or (Le x (twoPow s)) (Eq s n)) (∀ i, Nat.lt i s → Not (Le x (twoPow i))) :=
  Nat.rec (motive := fun n =>
      let s := Nat.rec (motive := fun _ => Nat) Nat.zero
        (fun j s => Int.rec (motive := fun _ => Nat) (fun _ => s) (fun _ => j.succ)
          ((twoPow s).sub x).num) n
      And (Or (Le x (twoPow s)) (Eq s n)) (∀ i, Nat.lt i s → Not (Le x (twoPow i))))
    (And.intro (Or.inr rfl) (fun i h => False.elim (Nat.not_succ_le_zero i h)))
    (fun n ih =>
      let s := Nat.rec (motive := fun _ => Nat) Nat.zero
        (fun j s => Int.rec (motive := fun _ => Nat) (fun _ => s) (fun _ => j.succ)
          ((twoPow s).sub x).num) n
      let P := fun t : Nat =>
        And (Or (Le x (twoPow t)) (Eq t n.succ)) (∀ i, Nat.lt i t → Not (Le x (twoPow i)))
      (le_or_not_by_sign x (twoPow s) s n.succ).elim
        (fun done => Eq.subst (motive := P) done.left.symm
          (And.intro (Or.inl done.right) ih.right))
        (fun more =>
          have here : Eq s n := ih.left.elim (fun h => False.elim (more.right h)) (fun e => e)
          Eq.subst (motive := P) more.left.symm (And.intro (Or.inr rfl) (fun i hi =>
            (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
              (fun l => ih.right i (Eq.subst (motive := fun t => Nat.lt i t) here.symm l))
              (fun e => Eq.subst (motive := fun t => Not (Le x (twoPow t)))
                (here.trans e.symm) more.right))))) n

/-- The least exponent of `x` satisfies `x ≤ 2 ^ s`. -/
theorem le_twoPow_leastExponent (x : FiniteRatio) : Le x (twoPow (leastExponent x)) :=
  (leastExponent_search x x.num.natAbs).left.elim (fun h => h)
    (fun e => Eq.subst (motive := fun t => Le x (twoPow t)) e.symm
      (le_trans (le_abs_self x) (abs_le_twoPow x)))

/-- No exponent below the least exponent of `x` satisfies `x ≤ 2 ^ i`. -/
theorem not_le_twoPow_of_lt_leastExponent (x : FiniteRatio) {i : Nat}
    (h : Nat.lt i (leastExponent x)) : Not (Le x (twoPow i)) :=
  (leastExponent_search x x.num.natAbs).right i h

/-- If `x ≤ 2 ^ s`, the least exponent of `x` is at most `s`. -/
theorem leastExponent_le {x : FiniteRatio} {s : Nat} (h : Le x (twoPow s)) :
    Nat.le (leastExponent x) s :=
  (Nat.lt_or_ge s (leastExponent x)).elim
    (fun l => False.elim (not_le_twoPow_of_lt_leastExponent x l h)) (fun l => l)

end Omega.FiniteRatio
