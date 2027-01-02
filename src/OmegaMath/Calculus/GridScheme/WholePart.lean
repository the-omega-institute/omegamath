/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.NatDiv
public import OmegaMath.Calculus.GridScheme.Bounds

/-!
Omega original.

The integer part of a nonnegative rational number as a natural number.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {x y : FiniteRatio}

/-- The integer part of a nonnegative rational number, and zero for a negative one. -/
def wholePart (x : FiniteRatio) : Nat := Nat.div x.num.toNat x.denPred.succ

/-- The integer part of a nonnegative rational number is at most the number. -/
theorem wholePart_le (h : Le zero x) : Le (ofNat (wholePart x)) x :=
  let d := x.denPred.succ
  Int.rec (motive := fun n => Int.NonNeg n → Le (ofNat (Nat.div n.toNat d)) ⟨n, x.denPred⟩)
    (fun p _ => (FiniteRatio.natDiv_le_iff (m := Nat.div p d) (n := Nat.one) (m' := p) (n' := d)
        Nat.zero_lt_one (Nat.zero_lt_succ x.denPred)).mpr
      (Nat.le_trans (Nat.div_mul_le_self p d) (Nat.le_of_eq (Nat.mul_one p).symm)))
    (fun p g => False.elim (Int.not_nonneg_negSucc p g)) x.num
    (FiniteRatio.zero_le_iff_num_nonneg.mp h)

/-- A rational number is less than one plus its integer part. -/
theorem lt_wholePart_succ (x : FiniteRatio) : Lt x (ofNat (wholePart x).succ) :=
  let d := x.denPred.succ
  have hd : Nat.lt Nat.zero d := Nat.zero_lt_succ x.denPred
  Int.rec (motive := fun n => Lt ⟨n, x.denPred⟩ (ofNat (Nat.div n.toNat d).succ))
    (fun p => (FiniteRatio.natDiv_lt_iff (m := p) (n := d) (m' := (Nat.div p d).succ)
        (n' := Nat.one) hd Nat.zero_lt_one).mpr
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one p))
        ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (Nat.div p d)))))
    (fun p => FiniteRatio.lt_of_lt_of_le (FiniteRatio.lt_iff_not_le.mpr
        (fun g => Int.not_nonneg_negSucc p (FiniteRatio.zero_le_iff_num_nonneg.mp g)))
      (ofNat_nonneg (Nat.div (Int.negSucc p).toNat d).succ)) x.num

/-- A rational number is at most one plus its integer part. -/
theorem le_wholePart_succ (x : FiniteRatio) : Le x (ofNat (wholePart x).succ) :=
  (lt_wholePart_succ x).left

/-- The integer part does not decrease on the nonnegative numbers. -/
theorem wholePart_mono (hx : Le zero x) (h : Le x y) : Nat.le (wholePart x) (wholePart y) :=
  Nat.le_of_lt_succ (Nat.lt_of_not_le (fun g => FiniteRatio.lt_iff_not_le.mp (lt_wholePart_succ y)
    (le_trans (ofNat_le g) (le_trans (wholePart_le hx) h))))

end Omega.GridScheme
