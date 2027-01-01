/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Data.FiniteRatio.Dyadic

/-!
Omega original.

The least natural number `s` with `x ≤ 2 ^ s`, computed from one division and one binary logarithm
of natural numbers. It is the same number as `leastExponent x`. That definition finds it by a
recursion as long as the numerator of `x`; here the number of steps is the number of binary digits
of the quotient. The least `n` with `2 ^ -n ≤ ε` is obtained from the reciprocal of `ε`.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

/-- The least natural number `s` with `x ≤ 2 ^ s`, that is, the base two logarithm of `x`, rounded
up, or zero if `x ≤ 1`. For `x = p / q` with natural numbers `p, q > 0` let `t` be the integer part
of `(p - 1) / q`. Then `x ≤ 2 ^ s` means `t < 2 ^ s`, and the least such `s` is the binary logarithm
of `2 t + 1`, rounded down. -/
def ceilLog2 (x : FiniteRatio) : Nat :=
  let t := Nat.div x.num.toNat.pred x.denPred.succ
  Nat.log2 (t.add t).succ

private theorem log2_le_iff {t s : Nat} :
    Iff (Nat.le (Nat.log2 (t.add t).succ) s) (Nat.lt t (Nat.one.succ.pow s)) :=
  let u := Nat.one.succ.pow s
  have double : Iff (Nat.lt (t.add t).succ (u.add u)) (Nat.lt t u) :=
    Iff.intro
      (fun h => (Nat.lt_or_ge t u).elim (fun g => g) (fun g => False.elim (Nat.lt_irrefl _
        (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt h) (Arithmetic.add_le_add g g)))))
      (fun h => Eq.subst (motive := fun m => Nat.le m (u.add u))
        (congrArg Nat.succ (Nat.succ_add t t)) (Arithmetic.add_le_add h h))
  Iff.trans (Iff.intro Nat.succ_le_succ Nat.le_of_succ_le_succ)
    (Iff.trans (Nat.log2_lt (k := s.succ) (Nat.succ_ne_zero (t.add t)))
      (Iff.trans (Eq.subst (motive := fun m => Iff (Nat.lt (t.add t).succ
        (Nat.one.succ.pow s.succ)) (Nat.lt (t.add t).succ m)) (Nat.two_pow_succ s) Iff.rfl)
        double))

private theorem pred_lt_iff {p m : Nat} (hm : Nat.lt Nat.zero m) :
    Iff (Nat.lt p.pred m) (Nat.le p m) :=
  Nat.casesOn (motive := fun p => Iff (Nat.lt p.pred m) (Nat.le p m)) p
    (Iff.intro (fun _ => Nat.zero_le m) (fun _ => hm)) (fun _ => Iff.rfl)

/-- The number `ceilLog2 x` is at most `s` exactly when `x ≤ 2 ^ s`. -/
theorem ceilLog2_le_iff {x : FiniteRatio} {s : Nat} :
    Iff (Nat.le (ceilLog2 x) s) (Le x (twoPow s)) :=
  let q := x.denPred.succ
  have hq : Nat.lt Nat.zero q := Nat.zero_lt_succ x.denPred
  have hu : Nat.lt Nat.zero (Nat.one.succ.pow s) := Nat.two_pow_pos s
  have steps : Iff (Nat.le (ceilLog2 x) s) (Nat.le x.num.toNat ((Nat.one.succ.pow s).mul q)) :=
    Iff.trans log2_le_iff (Iff.trans (Nat.div_lt_iff_lt_mul hq)
      (pred_lt_iff (Arithmetic.mul_pos hu hq)))
  Iff.trans steps (Int.rec (motive := fun a => Iff (Nat.le a.toNat ((Nat.one.succ.pow s).mul q))
      (Le ⟨a, x.denPred⟩ (twoPow s)))
    (fun p => Eq.subst (motive := fun m => Iff (Nat.le m ((Nat.one.succ.pow s).mul q))
        (Le ⟨Int.ofNat p, x.denPred⟩ (twoPow s))) (Nat.mul_one p)
      (Iff.symm (natDiv_le_iff (m := p) hq Nat.zero_lt_one)))
    (fun p => Iff.intro
      (fun _ => le_trans (le_of_not_le (fun h => Int.not_nonneg_negSucc p
        (zero_le_iff_num_nonneg.mp h))) (le_of_lt (twoPow_pos s)))
      (fun _ => Nat.zero_le _)) x.num)

/-- The computed number satisfies `x ≤ 2 ^ s`. -/
theorem le_twoPow_ceilLog2 (x : FiniteRatio) : Le x (twoPow (ceilLog2 x)) :=
  ceilLog2_le_iff.mp (Nat.le_refl _)

/-- The short computation gives the same number as the search by counting up. -/
theorem ceilLog2_eq_leastExponent (x : FiniteRatio) : Eq (ceilLog2 x) (leastExponent x) :=
  Nat.le_antisymm (ceilLog2_le_iff.mpr (le_twoPow_leastExponent x))
    (leastExponent_le (le_twoPow_ceilLog2 x))

/-- An order `n` with `K / 2 ^ n ≤ ε`, for `ε > 0`: the least `n` with `K / ε ≤ 2 ^ n`. -/
theorem mul_dyadic_ceilLog2_le (K : FiniteRatio) {ε : FiniteRatio} (hε : Lt zero ε) :
    Le (K.mul (dyadic (ceilLog2 (K.mul ε.inv)))) ε :=
  let n := ceilLog2 (K.mul ε.inv)
  have small : Le (K.mul ε.inv) (twoPow n) := le_twoPow_ceilLog2 _
  have cancel : Equivalent ((K.mul ε.inv).mul ε) K :=
    inv_mul_cancel_right (ne_zero_of_pos hε) K
  have product : Le K ((twoPow n).mul ε) :=
    le_congr cancel (equivalent_refl _)
      (mul_le_mul_of_nonneg_right (le_of_lt hε) small)
  le_congr (equivalent_refl _)
    (equivalent_trans (mul_congr
        (equivalent_trans (mul_comm _ _) (mul_congr (equivalent_refl ε)
          (equivalent_symm (dyadic_inv n)))) (equivalent_refl _))
      (inv_mul_cancel_right
        (ne_zero_of_pos (dyadic_pos n)) ε))
    (mul_le_mul_of_nonneg_right (le_of_lt (dyadic_pos n))
      product)

/-- The least natural number `n` with `2 ^ -n ≤ ε`, for `ε > 0`. It is computed from the reciprocal
of `ε` with one division and one binary logarithm of natural numbers. -/
def dyadicLevel (ε : FiniteRatio) : Nat := ceilLog2 ε.inv

/-- For `ε > 0` the number `dyadicLevel ε` is at most `n` exactly when `2 ^ -n ≤ ε`. -/
theorem dyadicLevel_le_iff {ε : FiniteRatio} (hε : Lt zero ε) {n : Nat} :
    Iff (Nat.le (dyadicLevel ε) n) (Le (dyadic n) ε) :=
  Iff.trans ceilLog2_le_iff (Iff.intro
    (fun h => le_congr
      (equivalent_trans (inv_congr (equivalent_symm (dyadic_inv n))) (inv_inv (dyadic n)))
      (inv_inv ε) (inv_le_inv_of_pos (inv_pos_iff.mpr hε) h))
    (fun h => le_congr (equivalent_refl _) (dyadic_inv n)
      (inv_le_inv_of_pos (dyadic_pos n) h)))

/-- For `ε > 0` the computed level satisfies `2 ^ -n ≤ ε`. -/
theorem dyadic_dyadicLevel_le {ε : FiniteRatio} (hε : Lt zero ε) :
    Le (dyadic (dyadicLevel ε)) ε := (dyadicLevel_le_iff hε).mp (Nat.le_refl _)

/-- A smaller positive number has the same or a greater level. -/
theorem dyadicLevel_anti {ε δ : FiniteRatio} (hε : Lt zero ε) (h : Le ε δ) :
    Nat.le (dyadicLevel δ) (dyadicLevel ε) :=
  (dyadicLevel_le_iff (lt_of_lt_of_le hε h)).mpr (le_trans (dyadic_dyadicLevel_le hε) h)

/-- The level of a positive number that is at most `2 ^ -n` is at least `n`. -/
theorem le_dyadicLevel {ε : FiniteRatio} (hε : Lt zero ε) {n : Nat} (h : Le ε (dyadic n)) :
    Nat.le n (dyadicLevel ε) :=
  dyadic_le_iff.mp (le_trans (dyadic_dyadicLevel_le hε) h)

end Omega.FiniteRatio
