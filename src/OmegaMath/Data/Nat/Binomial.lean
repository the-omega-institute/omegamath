/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Basic

/-!
Omega original.

Binomial coefficients of natural numbers, defined by Pascal's rule.
-/

noncomputable section

@[expose] public section

namespace Omega.Nat

/-- The number of ways to choose `k` of `n` things, by Pascal's rule on `n`. -/
def binomial : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun k => Nat.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ _ => Nat.zero) k)
    (fun _ row k => Nat.rec (motive := fun _ => Nat) Nat.zero.succ
      (fun j _ => (row j).add (row j.succ)) k)

/-- There is one way to choose nothing. -/
theorem binomial_zero_right (n : Nat) : Eq (binomial n Nat.zero) Nat.zero.succ :=
  Nat.rec (motive := fun n => Eq (binomial n Nat.zero) Nat.zero.succ) rfl (fun _ _ => rfl) n

/-- Pascal's rule. -/
theorem binomial_succ_succ (n k : Nat) :
    Eq (binomial n.succ k.succ) ((binomial n k).add (binomial n k.succ)) := rfl

/-- There is no way to choose more things than there are. -/
theorem binomial_eq_zero_of_lt {n k : Nat} (h : Nat.lt n k) : Eq (binomial n k) Nat.zero :=
  Nat.rec (motive := fun n => ∀ k, Nat.lt n k → Eq (binomial n k) Nat.zero)
    (fun k => Nat.rec (motive := fun k => Nat.lt Nat.zero k → Eq (binomial Nat.zero k) Nat.zero)
      (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h)) (fun _ _ _ => rfl) k)
    (fun n ih k => Nat.rec
      (motive := fun k => Nat.lt n.succ k → Eq (binomial n.succ k) Nat.zero)
      (fun h => False.elim (Nat.not_succ_le_zero n.succ h))
      (fun k _ h => (congrArg (fun t => Nat.add t (binomial n k.succ))
        (ih k (Nat.le_of_succ_le_succ h))).trans (congrArg (Nat.add Nat.zero)
          (ih k.succ (Nat.le.step (Nat.le_of_succ_le_succ h))))) k) n k h

/-- There is one way to choose everything. -/
theorem binomial_self (n : Nat) : Eq (binomial n n) Nat.zero.succ :=
  Nat.rec (motive := fun n => Eq (binomial n n) Nat.zero.succ) rfl
    (fun n ih => (congrArg (fun t => Nat.add t (binomial n n.succ)) ih).trans
      (congrArg (Nat.add Nat.zero.succ) (binomial_eq_zero_of_lt (Nat.le_refl n.succ)))) n

/-- Pascal's rule with its boundary values determines the binomial coefficients: any function with
these three properties agrees with `binomial` everywhere. -/
theorem eq_binomial_of_pascal {c : Nat → Nat → Nat}
    (right : ∀ n, Eq (c n Nat.zero) Nat.zero.succ)
    (left : ∀ k : Nat, Eq (c Nat.zero k.succ) Nat.zero)
    (rule : ∀ n k : Nat, Eq (c n.succ k.succ) ((c n k).add (c n k.succ))) (n k : Nat) :
    Eq (c n k) (binomial n k) :=
  Nat.rec (motive := fun n => ∀ k, Eq (c n k) (binomial n k))
    (fun k => Nat.rec (motive := fun k => Eq (c Nat.zero k) (binomial Nat.zero k))
      (right Nat.zero) (fun k _ => left k) k)
    (fun n ih k => Nat.rec (motive := fun k => Eq (c n.succ k) (binomial n.succ k))
      (right n.succ)
      (fun k _ => (rule n k).trans ((congrArg (fun t => Nat.add t (c n k.succ)) (ih k)).trans
        (congrArg (Nat.add (binomial n k)) (ih k.succ)))) k) n k

end Omega.Nat

namespace Nat
export _root_.Omega.Nat (binomial binomial_zero_right binomial_succ_succ binomial_eq_zero_of_lt
  binomial_self eq_binomial_of_pascal)
end Nat
