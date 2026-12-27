/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

Integer powers of exact ratios, and the value of a natural number as an exact ratio.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

open Omega

/-- A natural number as an exact ratio. -/
def ofNat (n : Nat) : FiniteRatio := ofInt (Int.ofNat n)

/-- A positive natural number is a positive ratio. -/
theorem ofNat_pos {n : Nat} (h : Nat.lt Nat.zero n) : Lt zero (ofNat n) :=
  Nat.rec (motive := fun n => Nat.lt Nat.zero n → Lt zero (ofNat n))
    (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h))
    (fun k _ _ => And.intro
      (zero_le_iff_num_nonneg.mpr (Int.nonneg_def.mpr (Exists.intro k.succ rfl)))
      (fun h => Int.ofNat_succ_ne_zero k
        (equivalent_zero_iff_num_eq_zero.mp (equivalent_symm h)))) n h

/-- The powers of a ratio with an integer exponent; a negative exponent gives the reciprocal. -/
def zpow (x : FiniteRatio) (z : Int) : FiniteRatio :=
  Int.rec (motive := fun _ => FiniteRatio) (fun n => rationalRing.powNat x n)
    (fun n => (rationalRing.powNat x n.succ).inv) z

/-- Powers of a positive ratio with natural exponents are positive. -/
theorem powNat_pos {x : FiniteRatio} (h : Lt zero x) (n : Nat) :
    Lt zero (rationalRing.powNat x n) :=
  Nat.rec (motive := fun n => Lt zero (rationalRing.powNat x n)) zero_lt_one
    (fun _ ih => mul_pos h ih) n

/-- Powers of a positive ratio with integer exponents are positive. -/
theorem zpow_pos {x : FiniteRatio} (h : Lt zero x) (z : Int) : Lt zero (zpow x z) :=
  Int.rec (motive := fun z => Lt zero (zpow x z)) (powNat_pos h)
    (fun n => inv_pos_iff.mpr (powNat_pos h n.succ)) z

/-- A nonzero ratio has a positive absolute value. -/
theorem abs_pos {x : FiniteRatio} (h : Not (Equivalent x zero)) : Lt zero x.abs :=
  And.intro (abs_nonneg x) (fun e => (max_cases x x.neg).elim
    (fun c => h (equivalent_trans (equivalent_symm (neg_neg x)) (equivalent_trans
      (neg_congr (Eq.subst (motive := fun y => Equivalent y zero) c.left (equivalent_symm e)))
      neg_zero)))
    (fun c => h (Eq.subst (motive := fun y => Equivalent y zero) c.left (equivalent_symm e))))

/-- A product of nonzero ratios is nonzero. -/
theorem mul_ne_zero {x y : FiniteRatio} (hx : Not (Equivalent x zero))
    (hy : Not (Equivalent y zero)) : Not (Equivalent (x.mul y) zero) :=
  fun h => (mul_eq_zero_iff.mp h).elim hx hy

end Omega.FiniteRatio
