/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.Basic
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

The integers and the exact finite ratios as linearly ordered commutative rings.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The Boolean test whether an integer is nonnegative. -/
def intNonnegTest (t : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun _ => Bool.true) (fun _ => Bool.false) t

/-- The test returns true exactly on the nonnegative integers. -/
theorem intNonnegTest_iff (t : Int) : Iff (Eq (intNonnegTest t) Bool.true) (Int.NonNeg t) :=
  Int.rec (motive := fun t => Iff (Eq (intNonnegTest t) Bool.true) (Int.NonNeg t))
    (fun n => Iff.intro (fun _ => Int.NonNeg.mk n) (fun _ => rfl))
    (fun n => Iff.intro (fun h => Bool.noConfusion h)
      (fun h => False.elim (Int.not_nonneg_negSucc n h))) t

/-- The integers with their usual operations and order. -/
def intOrdered : OrderedRingOps Int Eq where
  ring := intRing
  le := Int.le
  leTest := fun a b => intNonnegTest (b.sub a)

/-- Strict order of the integers is failure of the reverse bound. -/
theorem intOrdered_lt_iff {a b : Int} : Iff (intOrdered.lt a b) (a.lt b) := Int.not_le

/-- The integers form a linearly ordered commutative ring. -/
theorem intOrderedLaws : intOrdered.Laws :=
  And.intro intRingLaws
    (And.intro (fun a b => intNonnegTest_iff (b.sub a))
      (And.intro (And.intro (fun _ _ h => Int.le_of_eq h)
          (And.intro (fun _ _ _ h g => Int.le_trans h g)
            (And.intro (fun _ _ h g => Int.le_antisymm h g) Int.le_total)))
        (And.intro (fun _ _ c h => Int.add_le_add_left h c)
          (And.intro (fun _ _ ha hb => Int.not_le.mpr (Int.mul_pos (Int.not_le.mp ha)
              (Int.not_le.mp hb)))
            (Int.not_le.mpr (Int.ofNat_succ_pos Nat.zero))))))

/-- The exact finite ratios with their usual operations and order. -/
def ratioOrdered : OrderedRingOps FiniteRatio FiniteRatio.Equivalent where
  ring := rationalRing
  le := FiniteRatio.Le
  leTest := fun x y => intNonnegTest (y.sub x).num

/-- Strict order of ratios is failure of the reverse bound. -/
theorem ratioOrdered_lt_iff {x y : FiniteRatio} : Iff (ratioOrdered.lt x y) (FiniteRatio.Lt x y) :=
  FiniteRatio.lt_iff_not_le.symm

/-- The exact finite ratios form a linearly ordered commutative ring. -/
theorem ratioOrderedLaws : ratioOrdered.Laws :=
  And.intro rationalRingLaws
    (And.intro (fun x y => (intNonnegTest_iff (y.sub x).num).trans
        (LagrangeSchur.ratio_le_iff_nonneg_sub x y).symm)
      (And.intro (And.intro (fun _ _ h => FiniteRatio.le_of_equivalent h)
          (And.intro (fun _ _ _ h g => FiniteRatio.le_trans h g)
            (And.intro (fun _ _ h g => FiniteRatio.le_antisymm h g) FiniteRatio.le_total)))
        (And.intro (fun _ _ c h => FiniteRatio.add_le_add_left h c)
          (And.intro (fun _ _ ha hb => ratioOrdered_lt_iff.mpr
              (FiniteRatio.mul_pos (ratioOrdered_lt_iff.mp ha) (ratioOrdered_lt_iff.mp hb)))
            (ratioOrdered_lt_iff.mpr FiniteRatio.zero_lt_one)))))

/-- The lesser of two ratios is the one chosen by the order interface. -/
theorem ratioOrdered_min (x y : FiniteRatio) : Eq (ratioOrdered.min x y) (FiniteRatio.min x y) :=
  Int.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => FiniteRatio) y x (intNonnegTest t))
    (FiniteRatio.bySign t x y)) (fun _ => rfl) (fun _ => rfl) (y.sub x).num

/-- The greater of two ratios is the one chosen by the order interface. -/
theorem ratioOrdered_max (x y : FiniteRatio) : Eq (ratioOrdered.max x y) (FiniteRatio.max x y) :=
  Int.rec (motive := fun t => Eq (Bool.rec (motive := fun _ => FiniteRatio) x y (intNonnegTest t))
    (FiniteRatio.bySign t y x)) (fun _ => rfl) (fun _ => rfl) (y.sub x).num

/-- The absolute value of a ratio is the one chosen by the order interface. -/
theorem ratioOrdered_abs (x : FiniteRatio) : Eq (ratioOrdered.abs x) (FiniteRatio.abs x) :=
  ratioOrdered_max x x.neg

end Omega
