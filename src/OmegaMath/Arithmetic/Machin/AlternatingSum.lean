/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Basic
public import OmegaMath.Data.FiniteRatio.MinMax

/-!
Omega original.

Two consecutive partial sums of an alternating series of exact ratios bracket each other. The
gap between them is one term, and for strictly decreasing terms the brackets shrink. A positive
combination of one bracket with the reflection of another gives a strictly nested sequence of
intervals whose width is the same combination of the two terms.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.Machin

open FiniteRatio (Le Lt Equivalent zero one min max)
open Polynomial (Variables Expr e0 e1 e2 e3 e4 e5)

/-- The sign `(-1)^k`. -/
def sign (k : Nat) : FiniteRatio := Nat.rec one (fun _ s => s.neg) k

/-- The alternating sum `t 0 - t 1 + t 2 - ...` of the first `M` terms. -/
def partialSum (t : Nat → FiniteRatio) (M : Nat) : FiniteRatio :=
  Nat.rec zero (fun k s => s.add ((sign k).mul (t k))) M

/-- The smaller of the sums of `M` and of `M + 1` terms. -/
def lowerSum (t : Nat → FiniteRatio) (M : Nat) : FiniteRatio :=
  min (partialSum t M) (partialSum t M.succ)

/-- The larger of the sums of `M` and of `M + 1` terms. -/
def upperSum (t : Nat → FiniteRatio) (M : Nat) : FiniteRatio :=
  max (partialSum t M) (partialSum t M.succ)

/-- The interval with endpoints `p · lowerSum s M - q · upperSum t M` and
`p · upperSum s M - q · lowerSum t M`. -/
def envelope (p q : FiniteRatio) (s t : Nat → FiniteRatio) (M : Nat) : RatioInterval :=
  ⟨(p.mul (lowerSum s M)).sub (q.mul (upperSum t M)),
    (p.mul (upperSum s M)).sub (q.mul (lowerSum t M))⟩

private def Even (M : Nat) : Prop := Equivalent (sign M) one
private def Odd (M : Nat) : Prop := Equivalent (sign M) one.neg

private theorem odd_succ {M : Nat} (h : Even M) : Odd M.succ := rationalRingLaws.neg_congr h

private theorem even_succ {M : Nat} (h : Odd M) : Even M.succ :=
  rationalRingLaws.trans (rationalRingLaws.neg_congr h) (rationalRingLaws.neg_neg one)

private theorem parity (M : Nat) : Or (Even M) (Odd M) :=
  Nat.rec (motive := fun M => Or (Even M) (Odd M)) (Or.inl (rationalRingLaws.refl one))
    (fun _ ih => ih.elim (fun h => Or.inr (odd_succ h)) (fun h => Or.inl (even_succ h))) M

private theorem min_of_le {x y : FiniteRatio} (h : Le x y) : Equivalent (min x y) x :=
  FiniteRatio.le_antisymm (FiniteRatio.min_le_left x y)
    (FiniteRatio.le_min (FiniteRatio.le_refl x) h)

private theorem max_of_le {x y : FiniteRatio} (h : Le x y) : Equivalent (max x y) y :=
  FiniteRatio.le_antisymm (FiniteRatio.max_le h (FiniteRatio.le_refl y))
    (FiniteRatio.le_max_right x y)

variable {t : Nat → FiniteRatio}

private theorem sum_even {M : Nat} (h : Even M) :
    Equivalent (partialSum t M.succ) ((partialSum t M).add (t M)) :=
  let law := rationalRingLaws
  law.add_congr (law.refl (partialSum t M))
    (law.trans (law.mul_congr h (law.refl (t M))) (law.one_mul (t M)))

private theorem sum_odd {M : Nat} (h : Odd M) :
    Equivalent (partialSum t M.succ) ((partialSum t M).sub (t M)) :=
  let law := rationalRingLaws
  law.add_congr (law.refl (partialSum t M))
    (law.trans (law.mul_congr h (law.refl (t M)))
      (law.trans (law.neg_mul one (t M)) (law.neg_congr (law.one_mul (t M)))))

private theorem le_add {e : FiniteRatio} (h : Le zero e) (x : FiniteRatio) : Le x (x.add e) :=
  FiniteRatio.le_congr (rationalRingLaws.add_zero x) (rationalRingLaws.refl _)
    (FiniteRatio.add_le_add_left h x)

private theorem sub_le {e : FiniteRatio} (h : Le zero e) (x : FiniteRatio) : Le (x.sub e) x :=
  FiniteRatio.le_congr (rationalRingLaws.refl _) (rationalRingLaws.add_zero x)
    (FiniteRatio.add_le_add_left (FiniteRatio.neg_nonpos h) x)

private theorem bounds_even {M : Nat} (h : Even M) (nonneg : Le zero (t M)) :
    And (Equivalent (lowerSum t M) (partialSum t M))
      (Equivalent (upperSum t M) (partialSum t M.succ)) :=
  have order : Le (partialSum t M) (partialSum t M.succ) :=
    FiniteRatio.le_congr (rationalRingLaws.refl _) (rationalRingLaws.symm (sum_even h))
      (le_add nonneg (partialSum t M))
  And.intro (min_of_le order) (max_of_le order)

private theorem bounds_odd {M : Nat} (h : Odd M) (nonneg : Le zero (t M)) :
    And (Equivalent (lowerSum t M) (partialSum t M.succ))
      (Equivalent (upperSum t M) (partialSum t M)) :=
  let law := rationalRingLaws
  have order : Le (partialSum t M.succ) (partialSum t M) :=
    FiniteRatio.le_congr (law.symm (sum_odd h)) (law.refl _) (sub_le nonneg (partialSum t M))
  And.intro (law.trans (FiniteRatio.min_comm _ _) (min_of_le order))
    (law.trans (FiniteRatio.max_comm _ _) (max_of_le order))

/-- When the term `t M` is nonnegative, the gap between the sums of `M` and `M + 1` terms is
`t M`. -/
theorem upperSum_sub_lowerSum {M : Nat} (nonneg : Le zero (t M)) :
    Equivalent ((upperSum t M).sub (lowerSum t M)) (t M) :=
  let law := rationalRingLaws
  let s := partialSum t M
  (parity M).elim
    (fun h =>
      have b := bounds_even h nonneg
      law.trans (law.sub_congr (law.trans b.right (sum_even h)) b.left)
        (FiniteRatio.add_sub_cancel_left s (t M)))
    (fun h =>
      have b := bounds_odd h nonneg
      law.trans (law.sub_congr b.right (law.trans b.left (sum_odd h)))
        (FiniteRatio.sub_sub_self s (t M)))

/-- The term after index `M` is positive and strictly smaller than the one at `M`. -/
def Drops (t : Nat → FiniteRatio) (M : Nat) : Prop := And (Lt zero (t M.succ)) (Lt (t M.succ) (t M))

private theorem nonneg_of_drops {M : Nat} (h : Drops t M) : Le zero (t M) :=
  FiniteRatio.le_trans h.left.left h.right.left

private theorem step_even {M : Nat} (h : Even M) (drops : Drops t M) :
    And (Lt (lowerSum t M) (lowerSum t M.succ))
      (Equivalent (upperSum t M.succ) (upperSum t M)) :=
  let law := rationalRingLaws
  let s := partialSum t M
  have now := bounds_even h (nonneg_of_drops drops)
  have later := bounds_odd (odd_succ h) drops.left.left
  have next : Equivalent (partialSum t M.succ.succ) (s.add ((t M).sub (t M.succ))) :=
    law.trans (sum_odd (odd_succ h)) (law.trans (law.sub_congr (sum_even h) (law.refl _))
      (law.add_assoc s (t M) (t M.succ).neg))
  And.intro
    (FiniteRatio.lt_congr (law.symm now.left) (law.symm (law.trans later.left next))
      (FiniteRatio.lt_add_of_pos (FiniteRatio.sub_pos_iff.mpr drops.right) s))
    (law.trans later.right (law.symm now.right))

private theorem step_odd {M : Nat} (h : Odd M) (drops : Drops t M) :
    And (Equivalent (lowerSum t M.succ) (lowerSum t M))
      (Lt (upperSum t M.succ) (upperSum t M)) :=
  let law := rationalRingLaws
  let s := partialSum t M
  have now := bounds_odd h (nonneg_of_drops drops)
  have later := bounds_even (even_succ h) drops.left.left
  let vars := Variables.cons s (Variables.cons (t M) (Variables.cons (t M.succ)
    (Variables.nil rationalRing)))
  have next : Equivalent (partialSum t M.succ.succ) (s.sub ((t M).sub (t M.succ))) :=
    law.trans (sum_even (even_succ h)) (law.trans (law.add_congr (sum_odd h) (law.refl _))
      (Polynomial.prove rationalRing law vars ((e0.sub e1).add e2) (e0.sub (e1.sub e2)) rfl))
  And.intro (law.trans later.left (law.symm now.left))
    (FiniteRatio.lt_congr (law.symm (law.trans later.right next)) (law.symm now.right)
      (FiniteRatio.sub_lt_of_pos (FiniteRatio.sub_pos_iff.mpr drops.right) s))

/-- For positive, strictly decreasing terms, passing from `M` to `M + 1` strictly improves one of
the two bracketing sums and leaves the other unchanged. -/
theorem bracket_step {M : Nat} (drops : Drops t M) :
    Or (And (Lt (lowerSum t M) (lowerSum t M.succ))
        (Equivalent (upperSum t M.succ) (upperSum t M)))
      (And (Equivalent (lowerSum t M.succ) (lowerSum t M))
        (Lt (upperSum t M.succ) (upperSum t M))) :=
  (parity M).elim (fun h => Or.inl (step_even h drops)) (fun h => Or.inr (step_odd h drops))

variable {p q : FiniteRatio} {s : Nat → FiniteRatio}

/-- The width of the combined bracket is the same combination of the two terms. -/
theorem envelope_width {M : Nat} (hs : Le zero (s M)) (ht : Le zero (t M)) :
    Equivalent (envelope p q s t M).width ((p.mul (s M)).add (q.mul (t M))) :=
  let law := rationalRingLaws
  let vars := Variables.cons p (Variables.cons q (Variables.cons (lowerSum s M)
    (Variables.cons (upperSum s M) (Variables.cons (lowerSum t M)
      (Variables.cons (upperSum t M) (Variables.nil rationalRing))))))
  law.trans (Polynomial.prove rationalRing law vars
      (((e0.mul e3).sub (e1.mul e4)).sub ((e0.mul e2).sub (e1.mul e5)))
      ((e0.mul (e3.sub e2)).add (e1.mul (e5.sub e4))) rfl)
    (law.add_congr (law.mul_congr (law.refl p) (upperSum_sub_lowerSum hs))
      (law.mul_congr (law.refl q) (upperSum_sub_lowerSum ht)))

private theorem sub_lt_sub_left {a a' b b' : FiniteRatio} (h : Lt a a') (g : Le b' b) :
    Lt (a.sub b) (a'.sub b') := FiniteRatio.add_lt_add_of_lt_of_le h (FiniteRatio.neg_le_neg g)

private theorem sub_lt_sub_right {a a' b b' : FiniteRatio} (h : Le a a') (g : Lt b' b) :
    Lt (a.sub b) (a'.sub b') :=
  FiniteRatio.lt_congr (rationalRingLaws.add_comm b.neg a) (rationalRingLaws.add_comm b'.neg a')
    (FiniteRatio.add_lt_add_of_lt_of_le (FiniteRatio.neg_lt_neg g) h)

/-- For positive weights and positive, strictly decreasing terms, the combined bracket at `M + 1`
lies strictly inside the one at `M`, and its lower endpoint is strictly below its upper one. -/
theorem envelope_strict {M : Nat} (hp : Lt zero p) (hq : Lt zero q) (hs : Drops s M)
    (ht : Drops t M) :
    And (Lt (envelope p q s t M).lower (envelope p q s t M.succ).lower)
      (And (Lt (envelope p q s t M.succ).lower (envelope p q s t M.succ).upper)
        (Lt (envelope p q s t M.succ).upper (envelope p q s t M).upper)) :=
  let law := rationalRingLaws
  let same {k x y : FiniteRatio} (h : Equivalent x y) : Le (k.mul x) (k.mul y) :=
    FiniteRatio.le_of_equivalent (law.mul_congr (law.refl k) h)
  have positive : Lt (envelope p q s t M.succ).lower (envelope p q s t M.succ).upper :=
    FiniteRatio.sub_pos_iff.mp (FiniteRatio.lt_congr (law.add_zero zero)
      (law.symm (envelope_width hs.left.left ht.left.left))
      (FiniteRatio.add_lt_add_of_lt_of_le (FiniteRatio.mul_pos hp hs.left)
        (FiniteRatio.mul_pos hq ht.left).left))
  have ends : And (Lt (envelope p q s t M).lower (envelope p q s t M.succ).lower)
      (Lt (envelope p q s t M.succ).upper (envelope p q s t M).upper) :=
    (parity M).elim
      (fun h =>
        have a := step_even h hs
        have b := step_even h ht
        And.intro (sub_lt_sub_left (FiniteRatio.mul_lt_mul_of_pos_left hp a.left) (same b.right))
          (sub_lt_sub_right (same a.right) (FiniteRatio.mul_lt_mul_of_pos_left hq b.left)))
      (fun h =>
        have a := step_odd h hs
        have b := step_odd h ht
        And.intro
          (sub_lt_sub_right (same (law.symm a.left))
            (FiniteRatio.mul_lt_mul_of_pos_left hq b.right))
          (sub_lt_sub_left (FiniteRatio.mul_lt_mul_of_pos_left hp a.right)
            (same (law.symm b.left))))
  And.intro ends.left (And.intro positive ends.right)

/-- For positive weights and positive, strictly decreasing terms, every later bracket lies inside
every earlier one. -/
theorem envelope_nested (hp : Lt zero p) (hq : Lt zero q) (hs : ∀ M, Drops s M)
    (ht : ∀ M, Drops t M) : RatioInterval.Sequence.Nested (envelope p q s t) :=
  let I := envelope p q s t
  fun k _ h => Nat.le.rec (motive := fun m _ => RatioInterval.Inside (I m) (I k))
    (And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_refl _))
    (fun {_} _ ih =>
      have step := envelope_strict hp hq (hs _) (ht _)
      And.intro (FiniteRatio.le_trans ih.left step.left.left)
        (FiniteRatio.le_trans step.right.right.left ih.right)) h

end Omega.Arithmetic.Machin
