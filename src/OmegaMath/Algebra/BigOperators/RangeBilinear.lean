/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

Bilinearity of finite range folds. Products and linearity of rectangular range sums.
Only the existing sumRange is used; no matrix, sample, or finite-set carrier is added.
-/

noncomputable section
@[expose] public section

namespace Omega.RangeBilinear

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)
include law

theorem sum_mul_left (a : A) (f : Nat → A) (n : Nat) :
    r.eqv (sumRange r.zero r.add (fun i => r.mul a (f i)) n)
      (r.mul a (sumRange r.zero r.add f n)) :=
  law.trans
    (RangeRing.sum_congr r law (fun i => r.mul a (f i)) (fun i => r.mul (f i) a)
      (fun i => law.mul_comm a (f i)) n)
    (law.trans (RangeRing.sum_mul_right r law f a n)
      (law.mul_comm (sumRange r.zero r.add f n) a))

/-- Ordered rectangular product sum, with every pair of positions included. -/
theorem sum_mul_sum (f g : Nat → A) (n m : Nat) :
    r.eqv
      (sumRange r.zero r.add (fun i =>
        sumRange r.zero r.add (fun j => r.mul (f i) (g j)) m) n)
      (r.mul (sumRange r.zero r.add f n) (sumRange r.zero r.add g m)) :=
  law.trans
    (RangeRing.sum_congr r law _ _ (fun i => sum_mul_left r law (f i) g m) n)
    (RangeRing.sum_mul_right r law f (sumRange r.zero r.add g m) n)

theorem sum_zero (n : Nat) : r.eqv (sumRange r.zero r.add (fun _ => r.zero) n) r.zero :=
  Nat.rec (motive := fun n => r.eqv (sumRange r.zero r.add (fun _ => r.zero) n) r.zero)
    (law.refl r.zero)
    (fun _ ih => law.trans (law.add_congr ih (law.refl r.zero)) (law.add_zero r.zero)) n

theorem sum_sum_add (f g : Nat → Nat → A) (n m : Nat) :
    r.eqv
      (sumRange r.zero r.add (fun i =>
        sumRange r.zero r.add (fun j => r.add (f i j) (g i j)) m) n)
      (r.add
        (sumRange r.zero r.add (fun i => sumRange r.zero r.add (f i) m) n)
        (sumRange r.zero r.add (fun i => sumRange r.zero r.add (g i) m) n)) :=
  law.trans
    (RangeRing.sum_congr r law _ _ (fun i => RangeRing.sum_add r law (f i) (g i) m) n)
    (RangeRing.sum_add r law
      (fun i => sumRange r.zero r.add (f i) m)
      (fun i => sumRange r.zero r.add (g i) m) n)

theorem sum_sum_sub (f g : Nat → Nat → A) (n m : Nat) :
    r.eqv
      (sumRange r.zero r.add (fun i =>
        sumRange r.zero r.add (fun j => r.sub (f i j) (g i j)) m) n)
      (r.sub
        (sumRange r.zero r.add (fun i => sumRange r.zero r.add (f i) m) n)
        (sumRange r.zero r.add (fun i => sumRange r.zero r.add (g i) m) n)) :=
  law.trans
    (RangeRing.sum_congr r law _ _ (fun i => RangeRing.sum_sub r law (f i) (g i) m) n)
    (RangeRing.sum_sub r law
      (fun i => sumRange r.zero r.add (f i) m)
      (fun i => sumRange r.zero r.add (g i) m) n)

theorem sum_sum_scale (a : A) (f : Nat → Nat → A) (n m : Nat) :
    r.eqv
      (sumRange r.zero r.add (fun i =>
        sumRange r.zero r.add (fun j => r.mul a (f i j)) m) n)
      (r.mul a (sumRange r.zero r.add (fun i => sumRange r.zero r.add (f i) m) n)) :=
  law.trans
    (RangeRing.sum_congr r law _ _ (fun i => sum_mul_left r law a (f i) m) n)
    (sum_mul_left r law a (fun i => sumRange r.zero r.add (f i) m) n)

end Omega.RangeBilinear
