/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Exponential.Basic
public import OmegaMath.Calculus.Functions.IrrationalValues.EvenSeries

/-!
Omega original.

Partial sums of the series of the exponential function and of the cosine on the scale of factorials.
A rational number in the value of order `n` at `x` differs from the partial sum of order `n` by at
most `C b ^ n / n!`. The partial sums of even order of the cosine at `x`, and of
`exp(x) + exp(-x)`, are partial sums of `Σ y ^ k / (2 k)!` with `y = -x ^ 2` and `y = x ^ 2`.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point magnitude)
open RatioPolynomial (ratios ratiosLaws)
open JetSeq (factorial factorial_succ)
open LinearForms (evenSum evenFactorial)

/-- The partial sum of order `n + 1` adds the term of degree `n + 1`. -/
theorem partialSum_succ (a : Nat → FiniteRatio) (n : Nat) (x : FiniteRatio) :
    Equivalent (partialSum a n.succ x)
      ((partialSum a n x).add ((a n.succ).mul (ratios.pow x n.succ))) :=
  Nat.rec (motive := fun n => ∀ a : Nat → FiniteRatio, Equivalent (partialSum a n.succ x)
      ((partialSum a n x).add ((a n.succ).mul (ratios.pow x n.succ))))
    (fun a => prove rationalRing rationalRingLaws
      (.cons (a Nat.zero) (.cons (a Nat.one) (.cons x (.nil rationalRing))))
      (e0.add (e2.mul (e1.add (e2.mul .zero))))
      ((e0.add (e2.mul .zero)).add (e1.mul (e2.mul .one))) rfl)
    (fun n ih a => proveOf rationalRingLaws
      (.cons (a Nat.zero) (.cons x (.cons (partialSum (tail a) n.succ x)
        (.cons (partialSum (tail a) n x) (.cons (a n.succ.succ) (.cons (ratios.pow x n.succ)
          (.nil rationalRing)))))))
      (e0.add (e1.mul e2)) ((e0.add (e1.mul e3)).add (e4.mul (e1.mul e5)))
      e1 e2 (e3.add (e4.mul e5)) (ih (tail a)) rfl) n a

/-! ### The distance of a value from the partial sum -/

private theorem factorial_mul_natDiv (k n : Nat) :
    Equivalent ((ofNat (factorial n)).mul (natDiv k (factorial n))) (ofNat k) :=
  have positive : Nat.lt Nat.zero (factorial n) := Nat.zero_lt_succ _
  equivalent_trans (FiniteRatio.natDiv_mul (factorial n) k Nat.zero_lt_one positive)
    ((FiniteRatio.natDiv_equivalent_iff (Arithmetic.mul_pos Nat.zero_lt_one positive)
      Nat.zero_lt_one).mpr ((Nat.mul_one _).trans ((Nat.mul_comm _ _).trans
        (congrArg k.mul (Nat.one_mul _).symm))))

private theorem abs_sub_le_width {J : RatioInterval} {p q : FiniteRatio} (hp : Inside (point p) J)
    (hq : Inside (point q) J) : Le (p.sub q).abs J.width :=
  FiniteRatio.abs_le_iff.mpr (And.intro
    (FiniteRatio.le_congr (FiniteRatio.equivalent_symm (FiniteRatio.neg_sub J.upper J.lower))
      (equivalent_refl _) (FiniteRatio.add_le_add hp.left (FiniteRatio.neg_le_neg hq.right)))
    (FiniteRatio.add_le_add hp.right (FiniteRatio.neg_le_neg hq.left)))

private theorem ofNat_le {a b : Nat} (h : Nat.le a b) : Le (ofNat a) (ofNat b) :=
  (FiniteRatio.natDiv_le_iff Nat.zero_lt_one Nat.zero_lt_one).mpr (Nat.mul_le_mul_right Nat.one h)

/-- There are natural numbers `C` and `b` such that every rational number `r` in the value of order
`n` at `x` satisfies `n! |r - Σ_{k ≤ n} s k x ^ k / k!| ≤ C b ^ n`. -/
theorem exists_error_le {s : Nat → FiniteRatio} (h : Bounded s) {D : RatioInterval}
    {x : FiniteRatio} (hx : Inside (point x) D) : Exists fun C : Nat => Exists fun b : Nat =>
      ∀ (n : Nat) (r : FiniteRatio), Overlap ((dividedExtension h D).value x n) (point r) →
        Le ((ofNat (factorial n)).mul (r.sub (partialSum (divided s) n x)).abs)
          (ofNat (C.mul (b.pow n))) :=
  let b := reach D
  let c := b.mul Nat.one.succ
  let T := c.pow c
  have hb : Nat.lt Nat.zero b := reach_pos D
  have hc : Nat.lt Nat.zero c := Arithmetic.mul_pos hb (Nat.zero_lt_succ Nat.one)
  Exists.intro (T.add T) (Exists.intro b (fun n _ g =>
    let t := dividedTail h hb
    let F := ofNat (factorial n)
    let e := dividedError c n
    let B := natDiv b Nat.one
    let J := (dividedExtension h D).value x n
    let X := ofNat (c.pow (c.sub n))
    have oJ : Ordered J := (dividedExtension h D).ordered_value hx n
    have size : Le (magnitude (point x)) B := FiniteRatio.le_trans
      (RatioInterval.magnitude_le_of_inside (RatioInterval.ordered_point x) hx)
      (magnitude_le_reach D)
    have sum : Inside (point (partialSum (divided s) n x)) J :=
      (RatioInterval.mem_iff_of_ordered oJ).mp (partialSum_mem_dividedExtension h
        (RatioInterval.ordered_point x) hx (RatioInterval.mem_point x) (Nat.le_refl n))
    have narrow : Le J.width ((ratios.pow B n).mul (e.add e)) :=
      FiniteRatio.le_trans (width_enclosure_le (divided s) t.bounds.nonneg
        (RatioInterval.ordered_point x) size n) (FiniteRatio.le_of_equivalent
          (equivalent_trans (FiniteRatio.add_congr (equivalent_trans
            (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.sub_self x))
            (FiniteRatio.mul_zero _)) (equivalent_refl _)) (rationalRingLaws.zero_add _)))
    have positive : Le zero F := FiniteRatio.natDiv_nonneg (factorial n) Nat.one
    have scaled : Equivalent (F.mul ((ratios.pow B n).mul (e.add e)))
        ((ratios.pow B n).mul (X.add X)) :=
      proveOf rationalRingLaws (.cons F (.cons (ratios.pow B n) (.cons e (.cons X
          (.nil rationalRing))))) (e0.mul (e1.mul (e2.add e2))) (e1.mul (e3.add e3))
        (e1.add e1) (e0.mul e2) e3 (factorial_mul_natDiv _ n) rfl
    have small : Le X (ofNat T) := ofNat_le (Nat.pow_le_pow_right hc (Nat.sub_le c n))
    have double : Equivalent (ofNat (T.add T)) ((ofNat T).add (ofNat T)) :=
      prove intRing intRingLaws (.cons (Int.ofNat T) (.nil intRing)) ((e0.add e0).mul .one)
        (((e0.mul .one).add (e0.mul .one)).mul .one) rfl
    have total : Equivalent ((ratios.pow B n).mul ((ofNat T).add (ofNat T)))
        (ofNat ((T.add T).mul (b.pow n))) :=
      equivalent_trans (FiniteRatio.mul_comm _ _)
        (FiniteRatio.mul_congr (equivalent_symm double) (pow_natDiv b n))
    FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_left positive
        (FiniteRatio.le_trans (abs_sub_le_width (And.intro g.left g.right) sum) narrow))
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent scaled) (FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_left
          (FiniteRatio.le_trans (FiniteRatio.natDiv_nonneg (b.pow n) Nat.one)
            (FiniteRatio.ge_of_equivalent (pow_natDiv b n)))
          (FiniteRatio.add_le_add small small)) (FiniteRatio.le_of_equivalent total)))))

/-! ### Partial sums of even order -/

private theorem even_part {G u : Nat → FiniteRatio} {k y : FiniteRatio}
    (start : Equivalent (G Nat.zero) k)
    (step : ∀ n : Nat, Equivalent (G n.succ)
      ((G n).add ((u n.succ).mul (natDiv Nat.one (factorial n.succ)))))
    (odd : ∀ m : Nat, Equivalent (u (m.add m).succ) zero)
    (even : ∀ m : Nat, Equivalent (u (m.add m)) (k.mul (ratios.pow y m))) (m : Nat) :
    Equivalent (G (m.add m)) (k.mul (evenSum y m)) :=
  Nat.rec (motive := fun m => Equivalent (G (m.add m)) (k.mul (evenSum y m)))
    (equivalent_trans start (equivalent_symm (rationalRingLaws.mul_one k)))
    (fun m ih =>
      let i := (m.add m).succ
      let t := natDiv Nat.one (factorial i)
      let t' := natDiv Nat.one (evenFactorial m.succ)
      have before : Equivalent (G (m.succ.add m)) (k.mul (evenSum y m)) :=
        Eq.subst (motive := fun j => Equivalent (G j) (k.mul (evenSum y m)))
          (Nat.succ_add m m).symm (equivalent_trans (step (m.add m))
            (proveOf₂ rationalRingLaws (.cons (G (m.add m)) (.cons (u i) (.cons t
              (.cons (k.mul (evenSum y m)) (.nil rationalRing))))) (e0.add (e1.mul e2)) e3
              .one e0 e3 e2 e1 .zero ih (odd m) rfl))
      equivalent_trans (step (m.succ.add m)) (proveOf₂ rationalRingLaws
        (.cons (G (m.succ.add m)) (.cons (u (m.succ.add m.succ)) (.cons t' (.cons k
          (.cons (evenSum y m) (.cons (ratios.pow y m.succ) (.nil rationalRing)))))))
        (e0.add (e1.mul e2)) (e3.mul (e4.add (e5.mul e2)))
        .one e0 (e3.mul e4) e2 e1 (e3.mul e5) before (even m.succ) rfl)) m

private theorem term_arrange (s t p : FiniteRatio) :
    Equivalent ((s.mul t).mul p) ((s.mul p).mul t) :=
  prove rationalRing rationalRingLaws (.cons s (.cons t (.cons p (.nil rationalRing))))
    ((e0.mul e1).mul e2) ((e0.mul e2).mul e1) rfl

private theorem even_signs (x : FiniteRatio) (m : Nat) :
    And (Equivalent ((cosSigns (m.add m)).mul (ratios.pow x (m.add m)))
        (one.mul (ratios.pow (x.mul x).neg m)))
      (Equivalent (sinSigns (m.add m)) zero) :=
  Nat.rec (motive := fun m => And
      (Equivalent ((cosSigns (m.add m)).mul (ratios.pow x (m.add m)))
        (one.mul (ratios.pow (x.mul x).neg m)))
      (Equivalent (sinSigns (m.add m)) zero))
    (And.intro (equivalent_refl _) (equivalent_refl _))
    (fun m ih =>
      let n := m.add m
      Eq.subst (motive := fun j : Nat => And
          (Equivalent ((cosSigns j.succ).mul (ratios.pow x j.succ))
            (one.mul (ratios.pow (x.mul x).neg m.succ)))
          (Equivalent (sinSigns j.succ) zero))
        (Nat.succ_add m m).symm (And.intro
          (proveOf rationalRingLaws (.cons (cosSigns n) (.cons x (.cons (ratios.pow x n)
            (.cons (ratios.pow (x.mul x).neg m) (.nil rationalRing)))))
            (e0.neg.mul (e1.mul (e1.mul e2))) (Expr.one.mul ((e1.mul e1).neg.mul e3))
            (e1.mul e1).neg (e0.mul e2) (Expr.one.mul e3) ih.left rfl)
          (equivalent_trans (FiniteRatio.neg_congr ih.right) FiniteRatio.neg_zero))) m

/-- The partial sum of order `2 m` of the cosine at `x` is `Σ_{k ≤ m} (-x ^ 2) ^ k / (2 k)!`. -/
theorem partialSum_cos_even (x : FiniteRatio) (m : Nat) :
    Equivalent (partialSum (divided cosSigns) (m.add m) x) (evenSum (x.mul x).neg m) :=
  equivalent_trans (even_part (G := fun n => partialSum (divided cosSigns) n x)
    (u := fun n => (cosSigns n).mul (ratios.pow x n)) (k := one) (y := (x.mul x).neg)
    (equivalent_trans (FiniteRatio.add_congr (rationalRingLaws.mul_one _) (FiniteRatio.mul_zero x))
      (rationalRingLaws.add_zero _))
    (fun n => equivalent_trans (partialSum_succ (divided cosSigns) n x)
      (FiniteRatio.add_congr (equivalent_refl _) (term_arrange _ _ _)))
    (fun m => equivalent_trans (FiniteRatio.mul_congr (equivalent_trans
        (FiniteRatio.neg_congr (even_signs x m).right) FiniteRatio.neg_zero) (equivalent_refl _))
      (FiniteRatio.zero_mul _))
    (fun m => (even_signs x m).left) m) (FiniteRatio.one_mul _)

private theorem pow_even {x z : FiniteRatio} (h : Equivalent (x.mul x) z) (m : Nat) :
    Equivalent (ratios.pow x (m.add m)) (ratios.pow z m) :=
  Nat.rec (motive := fun m => Equivalent (ratios.pow x (m.add m)) (ratios.pow z m))
    (equivalent_refl one)
    (fun m ih => Eq.subst (motive := fun j : Nat => Equivalent (ratios.pow x j.succ)
        (ratios.pow z m.succ)) (Nat.succ_add m m).symm
      (equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc x x _))
        (FiniteRatio.mul_congr h ih))) m

/-- The partial sums of order `2 m` of the exponential function at `x` and at `-x` add up to
`2 Σ_{k ≤ m} (x ^ 2) ^ k / (2 k)!`. -/
theorem partialSum_exp_even (x : FiniteRatio) (m : Nat) :
    Equivalent ((partialSum (divided ones) (m.add m) x).add
      (partialSum (divided ones) (m.add m) x.neg)) ((one.add one).mul (evenSum (x.mul x) m)) :=
  have square : Equivalent (x.neg.mul x.neg) (x.mul x) :=
    prove rationalRing rationalRingLaws (.cons x (.nil rationalRing)) (e0.neg.mul e0.neg)
      (e0.mul e0) rfl
  let u : Nat → FiniteRatio := fun n => (ratios.pow x n).add (ratios.pow x.neg n)
  even_part (G := fun n => (partialSum (divided ones) n x).add (partialSum (divided ones) n x.neg))
    (u := u) (k := one.add one) (y := x.mul x)
    (prove rationalRing rationalRingLaws (.cons x (.nil rationalRing))
      (((Expr.one.mul .one).add (e0.mul .zero)).add
        ((Expr.one.mul .one).add (e0.neg.mul .zero))) (Expr.one.add .one) rfl)
    (fun n =>
      let t := natDiv Nat.one (factorial n.succ)
      equivalent_trans (FiniteRatio.add_congr (partialSum_succ (divided ones) n x)
          (partialSum_succ (divided ones) n x.neg))
        (prove rationalRing rationalRingLaws (.cons (partialSum (divided ones) n x)
          (.cons (partialSum (divided ones) n x.neg) (.cons t (.cons (ratios.pow x n.succ)
            (.cons (ratios.pow x.neg n.succ) (.nil rationalRing))))))
          ((e0.add ((Expr.one.mul e2).mul e3)).add (e1.add ((Expr.one.mul e2).mul e4)))
          ((e0.add e1).add ((e3.add e4).mul e2)) rfl))
    (fun m => proveOf₂ rationalRingLaws (.cons x (.cons (ratios.pow x (m.add m))
        (.cons (ratios.pow x.neg (m.add m)) (.cons (ratios.pow (x.mul x) m)
          (.nil rationalRing)))))
      ((e0.mul e1).add (e0.neg.mul e2)) .zero e0 e1 e3 e0.neg e2 e3
      (pow_even (equivalent_refl _) m) (pow_even square m) rfl)
    (fun m => proveOf₂ rationalRingLaws (.cons (ratios.pow x (m.add m))
        (.cons (ratios.pow x.neg (m.add m)) (.cons (ratios.pow (x.mul x) m) (.nil rationalRing))))
      (e0.add e1) ((Expr.one.add .one).mul e2) .one e0 e2 .one e1 e2
      (pow_even (equivalent_refl _) m) (pow_even square m) rfl) m

end Omega.PowerSeries
