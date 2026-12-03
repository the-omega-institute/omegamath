/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

Multiplicative congruence and first-term splitting for the existing ordered range fold.
The two offset identities are the factorizations used in cleared-denominator induction.
No new fold, product carrier, or inverse interface is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.RangeProduct

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)
include law

/-- Pointwise ring congruence induces congruence of every finite range product. -/
theorem prod_congr (f g : Nat → A) (h : ∀ i, r.eqv (f i) (g i)) (n : Nat) :
    r.eqv (sumRange r.one r.mul f n) (sumRange r.one r.mul g n) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.one r.mul f n) (sumRange r.one r.mul g n))
    (law.refl r.one)
    (fun i ih => law.mul_congr ih (h i)) n

/-- Split f(0) from a product with n+1 terms, preserving the original order. -/
theorem prod_succ_head (f : Nat → A) (n : Nat) :
    r.eqv (sumRange r.one r.mul f n.succ)
      (r.mul (f Nat.zero) (sumRange r.one r.mul (fun j => f j.succ) n)) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.one r.mul f n.succ)
      (r.mul (f Nat.zero) (sumRange r.one r.mul (fun j => f j.succ) n)))
    (law.trans (law.one_mul (f Nat.zero)) (law.symm (law.mul_one (f Nat.zero))))
    (fun i ih =>
      law.trans (law.mul_congr ih (law.refl (f i.succ)))
        (law.mul_assoc (f Nat.zero)
          (sumRange r.one r.mul (fun j => f j.succ) i) (f i.succ))) n

/-- The last factor placed on the left; right append is the definition of sumRange. -/
theorem prod_succ_tail (f : Nat → A) (n : Nat) :
    r.eqv (sumRange r.one r.mul f n.succ)
      (r.mul (f n) (sumRange r.one r.mul f n)) :=
  law.mul_comm (sumRange r.one r.mul f n) (f n)

/-- For P_n(l) with n+1 factors, P_(n+1)(l) = u(l+n+1) P_n(l). -/
theorem prod_succ_offset_tail (u : Nat → A) (n l : Nat) :
    r.eqv
      (sumRange r.one r.mul (fun j => u (l.add j)) n.succ.succ)
      (r.mul (u (l.add n.succ))
        (sumRange r.one r.mul (fun j => u (l.add j)) n.succ)) :=
  prod_succ_tail r law (fun j => u (l.add j)) n.succ

/-- For P_n(l) with n+1 factors, P_(n+1)(l) = u(l) P_n(l+1). -/
theorem prod_succ_offset_head (u : Nat → A) (n l : Nat) :
    r.eqv
      (sumRange r.one r.mul (fun j => u (l.add j)) n.succ.succ)
      (r.mul (u l)
        (sumRange r.one r.mul (fun j => u (l.succ.add j)) n.succ)) :=
  have head : r.eqv (u (l.add Nat.zero)) (u l) :=
    Eq.subst (motive := fun i => r.eqv (u i) (u l))
      (Nat.add_zero l).symm (law.refl (u l))
  have shifted : ∀ j, r.eqv (u (l.add j.succ)) (u (l.succ.add j)) :=
    fun j =>
      let index : Eq (l.add j.succ) (l.succ.add j) :=
        (Nat.add_succ l j).trans (Nat.succ_add l j).symm
      Eq.subst (motive := fun i => r.eqv (u i) (u (l.succ.add j)))
        index.symm (law.refl (u (l.succ.add j)))
  law.trans (prod_succ_head r law (fun j => u (l.add j)) n.succ)
    (law.mul_congr head
      (prod_congr r law (fun j => u (l.add j.succ))
        (fun j => u (l.succ.add j)) shifted n.succ))

end Omega.RangeProduct
