/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

Ring congruence and distributivity for ordered finite sums, including a first-term split.
-/

noncomputable section
@[expose] public section

namespace Omega.RangeRing

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)
include law

/-- Pointwise ring congruence induces congruence of every finite range sum. -/
theorem sum_congr (f g : Nat → A) (h : ∀ i, r.eqv (f i) (g i)) (n : Nat) :
    r.eqv (sumRange r.zero r.add f n) (sumRange r.zero r.add g n) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.zero r.add f n) (sumRange r.zero r.add g n))
    (law.refl r.zero)
    (fun i ih => law.add_congr ih (h i)) n

/-- A pointwise sum splits into the sum of its two finite sums. -/
theorem sum_add (f g : Nat → A) (n : Nat) :
    r.eqv (sumRange r.zero r.add (fun i => r.add (f i) (g i)) n)
      (r.add (sumRange r.zero r.add f n) (sumRange r.zero r.add g n)) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.zero r.add (fun i => r.add (f i) (g i)) n)
      (r.add (sumRange r.zero r.add f n) (sumRange r.zero r.add g n)))
    (law.symm (law.add_zero r.zero))
    (fun i ih =>
      law.trans (law.add_congr ih (law.refl (r.add (f i) (g i))))
        (law.add_add_add_comm (sumRange r.zero r.add f i)
          (sumRange r.zero r.add g i) (f i) (g i))) n

/-- Negation commutes with the finite range sum, up to ring congruence. -/
theorem sum_neg (f : Nat → A) (n : Nat) :
    r.eqv (sumRange r.zero r.add (fun i => r.neg (f i)) n)
      (r.neg (sumRange r.zero r.add f n)) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.zero r.add (fun i => r.neg (f i)) n)
      (r.neg (sumRange r.zero r.add f n)))
    (law.symm law.neg_zero)
    (fun i ih =>
      law.trans (law.add_congr ih (law.refl (r.neg (f i))))
        (law.symm (law.neg_add (sumRange r.zero r.add f i) (f i)))) n

/-- A pointwise difference splits into the difference of finite sums. -/
theorem sum_sub (f g : Nat → A) (n : Nat) :
    r.eqv (sumRange r.zero r.add (fun i => r.sub (f i) (g i)) n)
      (r.sub (sumRange r.zero r.add f n) (sumRange r.zero r.add g n)) :=
  law.trans (sum_add r law f (fun i => r.neg (g i)) n)
    (law.add_congr (law.refl (sumRange r.zero r.add f n)) (sum_neg r law g n))

/-- A constant right factor can be moved outside the finite range sum.
Commutativity and sum_congr give the corresponding left-factor form. -/
theorem sum_mul_right (f : Nat → A) (a : A) (n : Nat) :
    r.eqv (sumRange r.zero r.add (fun i => r.mul (f i) a) n)
      (r.mul (sumRange r.zero r.add f n) a) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.zero r.add (fun i => r.mul (f i) a) n)
      (r.mul (sumRange r.zero r.add f n) a))
    (law.symm (law.zero_mul a))
    (fun i ih =>
      law.trans (law.add_congr ih (law.refl (r.mul (f i) a)))
        (law.symm (law.add_mul (sumRange r.zero r.add f i) (f i) a))) n

/-- Split off f(0); the remaining sum uses the shifted index i+1.
The order is f(0) followed by the tail, matching the original ordered sum. -/
theorem sum_succ_head (f : Nat → A) (n : Nat) :
    r.eqv (sumRange r.zero r.add f n.succ)
      (r.add (f Nat.zero) (sumRange r.zero r.add (fun i => f i.succ) n)) :=
  Nat.rec (motive := fun n =>
    r.eqv (sumRange r.zero r.add f n.succ)
      (r.add (f Nat.zero) (sumRange r.zero r.add (fun i => f i.succ) n)))
    (law.trans (law.zero_add (f Nat.zero)) (law.symm (law.add_zero (f Nat.zero))))
    (fun i ih =>
      law.trans (law.add_congr ih (law.refl (f i.succ)))
        (law.add_assoc (f Nat.zero)
          (sumRange r.zero r.add (fun j => f j.succ) i) (f i.succ))) n

end Omega.RangeRing
