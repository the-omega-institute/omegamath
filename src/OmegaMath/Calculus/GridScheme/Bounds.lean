/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Basic
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Data.FiniteRatio.MinMax
public import OmegaMath.Data.FiniteRatio.Power

/-!
Omega original.

Bounds of rational numbers that are checked by a polynomial identity, bounds of absolute values,
and finite sums of rational numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofInt ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add)

/-! ### Certificates -/

/-- Equal expressions have equal values. -/
theorem eqv_of_eq {a b : FiniteRatio} (h : Eq a b) : Equivalent a b :=
  Eq.subst (motive := Equivalent a) h (equivalent_refl a)

/-- A bound `a ≤ b` follows from a bound `x ≤ y` and the identity `a + y = b + x`. -/
theorem le_of_certificate {a b x y : FiniteRatio} (h : Le x y)
    (e : Equivalent (a.add y) (b.add x)) : Le a b :=
  FiniteRatio.le_of_add_le_add_right (z := y)
    (le_congr (equivalent_symm e) (equivalent_refl _) (FiniteRatio.add_le_add_left h b))

/-- An equality `a = b` follows from an equality `x = y` and the identity `a + y = b + x`. -/
theorem eqv_of_certificate {a b x y : FiniteRatio} (h : Equivalent x y)
    (e : Equivalent (a.add y) (b.add x)) : Equivalent a b :=
  FiniteRatio.le_antisymm (le_of_certificate (FiniteRatio.le_of_equivalent h) e)
    (le_of_certificate (FiniteRatio.ge_of_equivalent h) (equivalent_symm e))

/-! ### Absolute values -/

/-- If `x ≤ m` and `-x ≤ m`, the absolute value of `x` is at most `m`. -/
theorem abs_le {x m : FiniteRatio} (h : Le x m) (g : Le x.neg m) : Le x.abs m :=
  FiniteRatio.max_le h g

/-- A bound of the absolute value bounds the number. -/
theorem le_of_abs_le {x m : FiniteRatio} (h : Le x.abs m) : Le x m :=
  le_trans (FiniteRatio.le_abs_self x) h

/-- A bound of the absolute value bounds the negative of the number. -/
theorem neg_le_of_abs_le {x m : FiniteRatio} (h : Le x.abs m) : Le x.neg m :=
  le_trans (FiniteRatio.neg_le_abs x) h

/-- A number with an absolute value of at most `m` shows that `m` is nonnegative. -/
theorem nonneg_of_abs_le {x m : FiniteRatio} (h : Le x.abs m) : Le zero m :=
  le_trans (FiniteRatio.abs_nonneg x) h

/-- Equal numbers have the same bounds of the absolute value. -/
theorem abs_le_congr {x y m : FiniteRatio} (e : Equivalent x y) (h : Le x.abs m) : Le y.abs m :=
  le_congr (FiniteRatio.abs_congr e) (equivalent_refl m) h

/-- The absolute value of a sum is at most the sum of bounds of the two terms. -/
theorem abs_add_le {x y a b : FiniteRatio} (h : Le x.abs a) (g : Le y.abs b) :
    Le (x.add y).abs (a.add b) :=
  le_trans (FiniteRatio.abs_add_le x y) (add_le_add h g)

/-- The absolute value of a negative has the same bounds. -/
theorem abs_neg_le {x a : FiniteRatio} (h : Le x.abs a) : Le x.neg.abs a :=
  le_congr (equivalent_symm (FiniteRatio.abs_neg x)) (equivalent_refl a) h

/-- The absolute value of a difference is at most the sum of bounds of the two terms. -/
theorem abs_sub_le {x y a b : FiniteRatio} (h : Le x.abs a) (g : Le y.abs b) :
    Le (x.sub y).abs (a.add b) :=
  abs_add_le h (abs_neg_le g)

/-- A nonnegative factor multiplies a bound of an absolute value. -/
theorem abs_mul_le {c x a : FiniteRatio} (hc : Le zero c) (h : Le x.abs a) :
    Le (c.mul x).abs (c.mul a) :=
  le_congr (equivalent_symm (FiniteRatio.abs_mul_of_nonneg_left hc x)) (equivalent_refl _)
    (FiniteRatio.mul_le_mul_of_nonneg_left hc h)

/-- Squares are nonnegative. -/
theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (FiniteRatio.le_total zero x).elim (fun h => FiniteRatio.mul_nonneg h h)
    (fun h =>
      have g : Le zero x.neg := FiniteRatio.neg_le_neg h
      le_congr (equivalent_refl zero) (prove rationalRing rationalRingLaws (.cons x (Variables.nil
          rationalRing)) (.mul (.neg e0) (.neg e0)) (.mul e0 e0) rfl)
        (FiniteRatio.mul_nonneg g g))

/-- Half of a bound between doubled numbers. -/
theorem le_of_add_self_le {x y : FiniteRatio} (h : Le (x.add x) (y.add y)) : Le x y :=
  (FiniteRatio.lt_or_le y x).elim
    (fun g => False.elim (FiniteRatio.lt_iff_not_le.mp
      (FiniteRatio.add_lt_add_of_lt_of_le g g.left) h)) (fun g => g)

/-- Half of a bound of a doubled absolute value. -/
theorem abs_le_of_add_self {x m : FiniteRatio} (h : Le (x.add x).abs (m.add m)) : Le x.abs m :=
  abs_le (le_of_add_self_le (le_of_abs_le h))
    (le_of_add_self_le (le_congr (rationalRingLaws.neg_add x x) (equivalent_refl _)
      (neg_le_of_abs_le h)))

/-! ### Natural numbers and sums -/

/-- The number one half. -/
def oneHalf : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩

/-- Two halves are one. -/
theorem oneHalf_add : Equivalent (oneHalf.add oneHalf) one := Omega.rfl

/-- One half is positive. -/
theorem oneHalf_pos : Lt zero oneHalf :=
  FiniteRatio.lt_congr (equivalent_refl zero) (FiniteRatio.one_mul oneHalf)
    (FiniteRatio.half_pos FiniteRatio.zero_lt_one)

/-- The value of `n + 1` is the value of `n` plus one. -/
theorem ofNat_succ (n : Nat) : Equivalent (ofNat n.succ) ((ofNat n).add one) :=
  IntRatio.Equivalent.symm (IntRatio.value_add_same (Int.ofNat n) Int.one Nat.zero.succ)

/-- The value of `i + 1` is the value of `i` plus one. -/
theorem ofInt_succ (i : Int) : Equivalent (ofInt (i.add Int.one)) ((ofInt i).add one) :=
  IntRatio.Equivalent.symm (IntRatio.value_add_same i Int.one Nat.zero.succ)

/-- The value of `i - 1` is the value of `i` minus one. -/
theorem ofInt_pred (i : Int) : Equivalent (ofInt (i.sub Int.one)) ((ofInt i).sub one) :=
  IntRatio.Equivalent.symm (IntRatio.value_add_same i Int.one.neg Nat.zero.succ)

/-- The value of a natural number is nonnegative. -/
theorem ofNat_nonneg (n : Nat) : Le zero (ofNat n) :=
  FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk n)

/-- The value `p + 1` is positive. -/
theorem ofNat_succ_pos (p : Nat) : Lt zero (ofNat p.succ) :=
  FiniteRatio.ofNat_pos (Nat.zero_lt_succ p)

/-- The value of a natural number grows with the number. -/
theorem ofNat_le {m n : Nat} (h : Nat.le m n) : Le (ofNat m) (ofNat n) :=
  (Nat.le.dest h).elim (fun d e => Eq.subst (motive := fun n => Le (ofNat m) (ofNat n)) e
    (Nat.rec (motive := fun d => Le (ofNat m) (ofNat (m.add d))) (le_refl _)
      (fun d ih => le_trans ih ((le_of_certificate (add_le_add (FiniteRatio.ge_of_equivalent
          (ofNat_succ (m.add d))) FiniteRatio.zero_le_one) (prove rationalRing rationalRingLaws
          (.cons (ofNat (m.add d)) (.cons (ofNat (m.add d).succ) (Variables.nil rationalRing)))
          (.add e0 (.add e1 .one)) (.add e1 (.add (.add e0 .one) .zero)) rfl)))) d))

/-- The sum of nonnegative numbers is nonnegative. -/
theorem add_nonneg {a b : FiniteRatio} (ha : Le zero a) (hb : Le zero b) : Le zero (a.add b) :=
  le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _) (add_le_add ha hb)

/-- The sum of `f k` over `k < n`. -/
def sum (f : Nat → FiniteRatio) (n : Nat) : FiniteRatio := sumRange zero FiniteRatio.add f n

/-- Termwise bounds of finite sums add up. -/
theorem sum_le_sum {f g : Nat → FiniteRatio} {n : Nat}
    (h : ∀ k, Nat.lt k n → Le (f k) (g k)) : Le (sum f n) (sum g n) :=
  Nat.rec (motive := fun n => (∀ k, Nat.lt k n → Le (f k) (g k)) → Le (sum f n) (sum g n))
    (fun _ => le_refl zero)
    (fun n ih h => add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (h n (Nat.lt_succ_self n))) n h

/-- The absolute value of a finite sum is at most the sum of bounds of its terms. -/
theorem abs_sum_le {f g : Nat → FiniteRatio} {n : Nat}
    (h : ∀ k, Nat.lt k n → Le (f k).abs (g k)) : Le (sum f n).abs (sum g n) :=
  Nat.rec (motive := fun n => (∀ k, Nat.lt k n → Le (f k).abs (g k)) →
      Le (sum f n).abs (sum g n))
    (fun _ => le_refl zero)
    (fun n ih h => abs_add_le (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (h n (Nat.lt_succ_self n))) n h

/-- Termwise equal finite sums are equal. -/
theorem sum_congr {f g : Nat → FiniteRatio} {n : Nat}
    (h : ∀ k, Nat.lt k n → Equivalent (f k) (g k)) : Equivalent (sum f n) (sum g n) :=
  FiniteRatio.le_antisymm (sum_le_sum (fun k hk => FiniteRatio.le_of_equivalent (h k hk)))
    (sum_le_sum (fun k hk => FiniteRatio.ge_of_equivalent (h k hk)))

/-- The sum of `n` equal terms is `n` times the term. -/
theorem sum_const (c : FiniteRatio) (n : Nat) :
    Equivalent (sum (fun _ => c) n) ((ofNat n).mul c) :=
  Nat.rec (motive := fun n => Equivalent (sum (fun _ => c) n) ((ofNat n).mul c))
    (equivalent_symm (FiniteRatio.zero_mul c))
    (fun n ih => eqv_of_certificate (add_congr ih (FiniteRatio.mul_congr (equivalent_symm
        (ofNat_succ n)) (equivalent_refl c))) (prove rationalRing rationalRingLaws (.cons
        (sum (fun _ => c) n) (.cons c (.cons (ofNat n) (.cons (ofNat n.succ) (Variables.nil
        rationalRing))))) (.add (.add e0 e1) (.add (.mul e2 e1) (.mul e3 e1))) (.add (.mul e3 e1)
        (.add e0 (.mul (.add e2 .one) e1))) rfl)) n

/-- A sum of nonnegative terms is nonnegative. -/
theorem sum_nonneg {f : Nat → FiniteRatio} {n : Nat} (h : ∀ k, Nat.lt k n → Le zero (f k)) :
    Le zero (sum f n) :=
  Nat.rec (motive := fun n => (∀ k, Nat.lt k n → Le zero (f k)) → Le zero (sum f n))
    (fun _ => le_refl zero)
    (fun n ih h => add_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (h n (Nat.lt_succ_self n))) n h

end Omega.GridScheme
