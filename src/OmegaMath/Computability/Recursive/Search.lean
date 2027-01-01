/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.WF
public import OmegaMath.Computability.Recursive.Arithmetic

/-!
Omega original.

Search through the natural numbers. From the mere existence of a zero of a function the least zero
is found by trying one number after the other. If the function is computable in a further parameter,
for a class closed under search, so is the least zero.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing
open Coding (nat)

/-- The search for a zero of `p` passes from `n` to `n + 1` where `p n` is not zero. -/
def NextTrial (p : Nat → Nat) (m n : Nat) : Prop := And (Eq m n.succ) (Not (Eq (p n) Nat.zero))

/-- The search from a number below a zero ends. -/
theorem nextTrial_ends {p : Nat → Nat} (d : Nat) :
    ∀ n, Eq (p (n.add d)) Nat.zero → Acc (NextTrial p) n :=
  Nat.rec (motive := fun d => ∀ n, Eq (p (n.add d)) Nat.zero → Acc (NextTrial p) n)
    (fun n e => Acc.intro n (fun _ next => False.elim (next.right e)))
    (fun d ih n e => Acc.intro n (fun _ next =>
      Eq.subst (motive := Acc (NextTrial p)) next.left.symm
        (ih n.succ ((congrArg p (Nat.succ_add n d)).trans e)))) d

/-- One step of the search, for the value `t` of `p` at `n`. -/
def searchStep (p : Nat → Nat) (n : Nat) (later : ∀ m, NextTrial p m n → Nat) (t : Nat)
    (e : Eq (p n) t) : Nat :=
  Nat.rec (motive := fun t => Eq (p n) t → Nat) (fun _ => n)
    (fun _ _ e => later n.succ (And.intro rfl (fun z => Nat.noConfusion (e.symm.trans z)))) t e

/-- The first zero of `p` from `n` on. -/
def searchFrom (p : Nat → Nat) (n : Nat) (ends : Acc (NextTrial p) n) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun n _ later => searchStep p n later (p n) rfl) ends

/-- The least zero of a function that has a zero. -/
def leastZero (p : Nat → Nat) (h : Exists (fun n => Eq (p n) Nat.zero)) : Nat :=
  searchFrom p Nat.zero (h.elim (fun d e =>
    nextTrial_ends d Nat.zero ((congrArg p (Nat.zero_add d)).trans e)))

/-- **Search finds the least zero** of every function that has a zero. -/
theorem isLeastZero_leastZero {p : Nat → Nat} (h : Exists (fun n => Eq (p n) Nat.zero)) :
    IsLeastZero p (leastZero p h) :=
  have general : ∀ n (ends : Acc (NextTrial p) n),
      (∀ k, Nat.lt k n → Not (Eq (p k) Nat.zero)) → IsLeastZero p (searchFrom p n ends) :=
    fun _ ends => Acc.rec (motive := fun n ends =>
        (∀ k, Nat.lt k n → Not (Eq (p k) Nat.zero)) → IsLeastZero p (searchFrom p n ends))
      (fun n acc ih before =>
        have step : ∀ t (e : Eq (p n) t), IsLeastZero p
            (searchStep p n (fun m next => searchFrom p m (acc m next)) t e) := fun t =>
          Nat.rec (motive := fun t => ∀ e : Eq (p n) t, IsLeastZero p
              (searchStep p n (fun m next => searchFrom p m (acc m next)) t e))
            (fun e => And.intro e before)
            (fun _ _ e =>
              have ne : Not (Eq (p n) Nat.zero) := fun z => Nat.noConfusion (e.symm.trans z)
              ih n.succ (And.intro rfl ne) (fun k l =>
                (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l)).elim (before k)
                  (fun e => Eq.subst (motive := fun k => Not (Eq (p k) Nat.zero)) e.symm ne))) t
        step (p n) rfl) ends
  general Nat.zero _ (fun k l => False.elim (Nat.not_lt_zero k l))

/-- **Search stays in the class.** Let the class be closed under search and let it recode the
parameter. If `p` is computable and `p (x, ·)` has a zero for every `x`, then the least zero is
computable in `x`. -/
theorem computable_search {C : (Nat → Nat) → Prop} (h : SearchClosed C) {X : Type u}
    {c : Coding X} (hc : c.Recodes C) {p : Prod X Nat → Nat}
    (hp : Computable C (c.prod nat) nat p)
    (ends : ∀ x, Exists (fun y => Eq (p (Prod.mk x y)) Nat.zero)) :
    Computable C c nat (fun x => leastZero (fun y => p (Prod.mk x y)) (ends x)) :=
  computable_leastZero h hc hp (fun x => isLeastZero_leastZero (ends x))

end Omega.Computability
