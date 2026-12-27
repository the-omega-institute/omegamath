/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Data.Int

/-!
Omega original.

The invertible natural numbers and integers: a factor of one is `1` in the natural numbers, and
`1` or `-1` in the integers.
-/

@[expose] public section

namespace Omega

/-- A natural number that divides one is one. -/
theorem Nat.eq_one_of_mul_eq_one {a b : Nat} (h : Eq (a.mul b) Nat.zero.succ) :
    Eq a Nat.zero.succ :=
  (Nat.rec (motive := fun a => Eq (a.mul b) Nat.zero.succ → Eq a Nat.zero.succ)
    (fun h => False.elim (Nat.succ_ne_zero Nat.zero (h.symm.trans (Nat.zero_mul b))))
    (fun a _ => Nat.rec
      (motive := fun b => Eq (a.succ.mul b) Nat.zero.succ → Eq a.succ Nat.zero.succ)
      (fun h => False.elim (Nat.succ_ne_zero Nat.zero (h.symm.trans (Nat.mul_zero a.succ))))
      (fun j _ h =>
        have e := (Nat.mul_succ a.succ j).trans (Nat.add_succ (a.succ.mul j) a)
        congrArg Nat.succ
          (Nat.eq_zero_of_add_eq_zero (Nat.succ.inj (e.symm.trans h))).right) b) a) h

/-- An integer has absolute value one exactly when it is `1` or `-1`. -/
theorem Int.natAbs_eq_one_iff {a : Int} :
    Iff (Eq a.natAbs Nat.zero.succ) (Or (Eq a Int.one) (Eq a Int.one.neg)) :=
  Iff.intro
    (Int.rec (motive := fun a =>
        Eq a.natAbs Nat.zero.succ → Or (Eq a Int.one) (Eq a Int.one.neg))
      (fun _ h => Or.inl (congrArg Int.ofNat h))
      (fun _ h => Or.inr (congrArg Int.negSucc (Nat.succ.inj h))) a)
    (fun h => h.elim (congrArg Int.natAbs) (congrArg Int.natAbs))

end Omega

namespace Nat
export _root_.Omega.Nat (eq_one_of_mul_eq_one)
end Nat

namespace Int
export _root_.Omega.Int (natAbs_eq_one_iff)
end Int
