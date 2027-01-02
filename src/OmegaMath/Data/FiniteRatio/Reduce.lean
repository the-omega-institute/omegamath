/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Dvd
public import OmegaInit.Data.Nat.Gcd
public import OmegaMath.Algebra.Semiring.Polynomial.Degree
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

Lowest terms of a finite ratio, and the Boolean test whether its numerator is zero.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteRatio

/-- The Boolean test whether a ratio is zero. -/
def isZero (x : FiniteRatio) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun n => Nat.rec (motive := fun _ => Bool) .true
    (fun _ _ => .false) n) (fun _ => .false) x.num

/-- The test succeeds exactly for the ratios equal to zero. -/
theorem isZero_iff (x : FiniteRatio) : Iff (Eq x.isZero .true) (Equivalent x zero) :=
  have no {p : Prop} (h : Eq Bool.false Bool.true) : p :=
    False.elim (Bool.ne_false_of_eq_true h rfl)
  have numerator (a : Int) (d : Nat) :
      Iff (Eq (isZero ⟨a, d⟩) .true) (Eq a Int.zero) :=
    Int.rec (motive := fun a => Iff (Eq (isZero ⟨a, d⟩) .true) (Eq a Int.zero))
      (fun n => Nat.rec (motive := fun n => Iff (Eq (isZero ⟨Int.ofNat n, d⟩) .true)
          (Eq (Int.ofNat n) Int.zero)) (Iff.intro (fun _ => rfl) (fun _ => rfl))
        (fun n _ => Iff.intro no
          (fun h => False.elim (Int.ofNat_succ_ne_zero n h))) n)
      (fun _ => Iff.intro no (fun h => no (congrArg (fun a : Int => Int.rec
        (motive := fun _ => Bool) (fun _ => .true) (fun _ => .false) a) h))) a
  Iff.intro (fun h => equivalent_zero_iff_num_eq_zero.mpr ((numerator x.num x.denPred).mp h))
    (fun h => (numerator x.num x.denPred).mpr (equivalent_zero_iff_num_eq_zero.mp h))

/-- Numerator and denominator divided by a number. -/
def divideBy (g : Nat) (x : FiniteRatio) : FiniteRatio :=
  ⟨Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.div n g))
      (fun n => (Int.ofNat (Nat.div n.succ g)).neg) x.num,
    Nat.pred (Nat.div x.denPred.succ g)⟩

/-- The same ratio in lowest terms. -/
def reduce (x : FiniteRatio) : FiniteRatio :=
  divideBy (Nat.gcd (Int.natAbs x.num) x.denPred.succ) x

/-- Dividing numerator and denominator by a common divisor does not change a ratio. -/
theorem divideBy_equivalent (g : Nat) (x : FiniteRatio) (hn : Arithmetic.Dvd g (Int.natAbs x.num))
    (hd : Arithmetic.Dvd g x.denPred.succ) : Equivalent (divideBy g x) x :=
  have denominator (d : Nat) (h : Arithmetic.Dvd g d.succ) :
      Eq (g.mul (Nat.pred (Nat.div d.succ g)).succ) d.succ :=
    have whole : Eq (g.mul (Nat.div d.succ g)) d.succ := Nat.mul_div_cancel' h
    Nat.rec (motive := fun q => Eq (g.mul q) d.succ → Eq (g.mul (Nat.pred q).succ) d.succ)
      (fun e => False.elim (Nat.succ_ne_zero d e.symm)) (fun _ _ e => e)
      (Nat.div d.succ g) whole
  have cross (n d : Nat) (hn : Arithmetic.Dvd g n) (hd : Arithmetic.Dvd g d.succ) :
      Eq ((Nat.div n g).mul d.succ) (n.mul (Nat.pred (Nat.div d.succ g)).succ) :=
    let q := Nat.div n g
    let e := (Nat.pred (Nat.div d.succ g)).succ
    (congrArg (Nat.mul q) (denominator d hd).symm).trans
      ((Nat.mul_assoc q g e).symm.trans
        (congrArg (fun m => Nat.mul m e)
          ((Nat.mul_comm q g).trans (Nat.mul_div_cancel' hn))))
  have signed (a : Int) (d : Nat) : Arithmetic.Dvd g (Int.natAbs a) → Arithmetic.Dvd g d.succ →
      Equivalent (divideBy g ⟨a, d⟩) ⟨a, d⟩ :=
    Int.rec (motive := fun a => Arithmetic.Dvd g (Int.natAbs a) → Arithmetic.Dvd g d.succ →
        Equivalent (divideBy g ⟨a, d⟩) ⟨a, d⟩)
      (fun n hn hd => congrArg Int.ofNat (cross n d hn hd))
      (fun n hn hd => neg_congr (a := ⟨Int.ofNat (Nat.div n.succ g),
          Nat.pred (Nat.div d.succ g)⟩) (b := ⟨Int.ofNat n.succ, d⟩)
        (congrArg Int.ofNat (cross n.succ d hn hd))) a
  signed x.num x.denPred hn hd

/-- The ratio in lowest terms is the same ratio. -/
theorem reduce_equivalent (x : FiniteRatio) : Equivalent x.reduce x :=
  divideBy_equivalent _ x (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- The Boolean test for zero on the finite ratios, with reduction to lowest terms. -/
def zeroTest : rationalRing.toCommSemiringOps.ZeroTest := ⟨isZero, reduce, isZero_iff,
  reduce_equivalent⟩

end Omega.FiniteRatio
