/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.OrderedRing.TransportedReadings

/-!
Omega original.

The attainable differences of transported readings over the exact finite ratios.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation}

private theorem clear_half (law : o.Laws) {t h : A}
    (hh : o.ring.eqv (o.ring.add h h) o.ring.one) :
    And (Iff (o.le (o.ring.mul o.ring.two t) o.ring.one) (o.le t h))
      (Iff (o.le (o.ring.square (o.ring.sub (o.ring.mul o.ring.two t) o.ring.one))
          (o.ring.mul (o.ring.add o.ring.two o.ring.two)
            (o.ring.sub o.ring.one (o.ring.square t))))
        (o.le (o.ring.square (o.ring.sub t h)) (o.ring.sub o.ring.one (o.ring.square t)))) :=
  let vars := Variables.cons t (.cons h (.nil o.ring))
  let m := (Expr.two.mul e0).sub .one
  let s := Expr.one.sub e0.square
  let z := (e1.add e1).sub .one
  let k := ((Expr.four.mul (e0.sub e1)).add z)
  have zero : o.ZeroAt vars z := law.zeroAt_sub hh
  have two : o.NonnegAt vars .two := law.nonnegAt_of_pos law.posAt_two
  And.intro
    (Iff.intro
      (fun g => law.le_of_nonnegAt (vars := vars) (a := e0) (b := e1)
        (law.nonnegAt_cancel law.posAt_two (law.nonnegAt_of (law.nonnegAt_add
          (law.nonnegAt_sub (vars := vars) (a := Expr.two.mul e0) (b := .one) g)
          (law.nonnegAt_of_zero zero)) Omega.rfl)))
      (fun g => law.le_of_nonnegAt (vars := vars) (a := Expr.two.mul e0) (b := .one)
        (law.nonnegAt_of (law.nonnegAt_add
          (law.nonnegAt_mul two (law.nonnegAt_sub (vars := vars) (a := e0) (b := e1) g))
          (law.nonnegAt_of_zero (law.zeroAt_mul zero Expr.one.neg))) Omega.rfl)))
    (Iff.intro
      (fun g => law.le_of_nonnegAt (vars := vars) (a := (e0.sub e1).square) (b := s)
        (law.nonnegAt_cancel law.posAt_four (law.nonnegAt_of (law.nonnegAt_add
          (law.nonnegAt_sub (vars := vars) (a := m.square) (b := Expr.four.mul s) g)
          (law.nonnegAt_of_zero (law.zeroAt_mul zero k))) Omega.rfl)))
      (fun g => law.le_of_nonnegAt (vars := vars) (a := m.square) (b := Expr.four.mul s)
        (law.nonnegAt_of (law.nonnegAt_add
          (law.nonnegAt_mul (law.nonnegAt_of_pos law.posAt_four)
            (law.nonnegAt_sub (vars := vars) (a := (e0.sub e1).square) (b := s) g))
          (law.nonnegAt_of_zero (law.zeroAt_mul zero k.neg))) Omega.rfl)))

private theorem clear_quarter (law : o.Laws) {t f q : A}
    (hf : o.ring.eqv (o.ring.mul (o.ring.add o.ring.two o.ring.two) f)
      (o.ring.add o.ring.one (o.ring.add o.ring.two o.ring.two))) :
    Iff (o.le (o.ring.mul (o.ring.square (o.ring.add o.ring.two o.ring.two)) q)
        (o.ring.square (o.ring.sub (o.ring.add o.ring.one (o.ring.add o.ring.two o.ring.two))
          (o.ring.mul (o.ring.add o.ring.two o.ring.two) t))))
      (o.le q (o.ring.square (o.ring.sub f t))) :=
  let vars := Variables.cons t (.cons f (.cons q (.nil o.ring)))
  let five := (Expr.one.add Expr.four).sub (Expr.four.mul e0)
  let z := (Expr.four.mul e1).sub (Expr.one.add Expr.four)
  let k := ((Expr.two.mul Expr.four).mul (e1.sub e0)).sub z
  have zero : o.ZeroAt vars z := law.zeroAt_sub hf
  have pos : o.PosAt vars Expr.four.square := law.posAt_mul law.posAt_four law.posAt_four
  Iff.intro
    (fun g => law.le_of_nonnegAt (vars := vars) (a := e2) (b := (e1.sub e0).square)
      (law.nonnegAt_cancel pos (law.nonnegAt_of (law.nonnegAt_add
        (law.nonnegAt_sub (vars := vars) (a := Expr.four.square.mul e2) (b := five.square) g)
        (law.nonnegAt_of_zero (law.zeroAt_mul zero k))) Omega.rfl)))
    (fun g => law.le_of_nonnegAt (vars := vars) (a := Expr.four.square.mul e2) (b := five.square)
      (law.nonnegAt_of (law.nonnegAt_add
        (law.nonnegAt_mul (law.nonnegAt_of_pos pos)
          (law.nonnegAt_sub (vars := vars) (a := e2) (b := (e1.sub e0).square) g))
        (law.nonnegAt_of_zero (law.zeroAt_mul zero k.neg))) Omega.rfl))

end Omega.OrderedRingOps

namespace Omega.FiniteRatio

/-- Every positive ratio has an inverse. -/
theorem positiveInverses : ratioOrdered.PositiveInverses := fun a h =>
  Exists.intro a.inv (mul_inv_cancel_of_ne (ne_zero_of_pos (ratioOrdered_lt_iff.mp h)))

/-- The ratio one half. -/
def oneHalf : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩

/-- The ratio five quarters. -/
def fiveQuarters : FiniteRatio :=
  ⟨Int.ofNat Nat.zero.succ.succ.succ.succ.succ, Nat.zero.succ.succ.succ⟩

/-- Let `t` be a nonnegative ratio. Nonnegative ratios `a`, `b`, `c`, `e`, `s` with
`a - b = d` that make the normalized five-point form nonnegative at all ratio weights exist exactly
when `d² ≤ (1 - t²)²` for `t ≤ 1/2`, `d² ≤ (5/4 - t)²` for `t > 1/2` with `(t - 1/2)² ≤ 1 - t²`, and
`d² ≤ (2 t - 1)² (1 - t²)` for `t > 1/2` with `(t - 1/2)² > 1 - t²`.
Both sides fail when `t > 1`. -/
theorem exists_transported_readings_iff (t d : FiniteRatio) (ht : Le zero t) :
    Iff
      (Exists fun a : FiniteRatio => Exists fun b : FiniteRatio => Exists fun c : FiniteRatio =>
        Exists fun e : FiniteRatio => Exists fun s : FiniteRatio =>
          And (And (And (Le zero a) (Le zero b)) (And (Le zero c) (And (Le zero e) (Le zero s))))
            (And (Equivalent (a.sub b) d)
              (∀ x y z w v : FiniteRatio, Le zero
                (OrderedRingOps.transportedForm rationalRing t a b c e s x y z w v))))
      (And (Le t oneHalf → Le d.square (one.sub t.square).square)
        (And
          (Not (Le t oneHalf) → Le (t.sub oneHalf).square (one.sub t.square) →
            Le d.square (fiveQuarters.sub t).square)
          (Not (Le t oneHalf) → Not (Le (t.sub oneHalf).square (one.sub t.square)) →
            Le d.square (((t.add t).sub one).square.mul (one.sub t.square))))) :=
  let L := ratioOrderedLaws
  let R := rationalRingLaws
  have half := OrderedRingOps.clear_half L (t := t) (h := oneHalf) Omega.rfl
  have quarter := OrderedRingOps.clear_quarter L (t := t) (f := fiveQuarters) (q := d.square)
    Omega.rfl
  have double : Equivalent (rationalRing.two.mul t) (t.add t) :=
    R.trans (R.add_mul one one t) (R.add_congr (R.one_mul t) (R.one_mul t))
  have last : Equivalent
      ((rationalRing.sub (rationalRing.two.mul t) one).square.mul (one.sub t.square))
      (((t.add t).sub one).square.mul (one.sub t.square)) :=
    have e := R.add_congr double (R.refl one.neg)
    R.mul_congr (R.mul_congr e e) (R.refl _)
  (OrderedRingOps.exists_transported_readings_iff_cap L positiveInverses t d ht).trans
    (Iff.intro
      (fun cap => And.intro (fun k => cap.left (half.left.mpr k))
        (And.intro
          (fun k g => quarter.mp (cap.right.left (fun j => k (half.left.mp j))
            (half.right.mpr g)))
          (fun k g => le_congr (R.refl _) last (cap.right.right (fun j => k (half.left.mp j))
            (fun j => g (half.right.mp j))))))
      (fun cap => And.intro (fun k => cap.left (half.left.mp k))
        (And.intro
          (fun k g => quarter.mpr (cap.right.left (fun j => k (half.left.mpr j))
            (half.right.mp g)))
          (fun k g => le_congr (R.refl _) (R.symm last)
            (cap.right.right (fun j => k (half.left.mpr j)) (fun j => g (half.right.mpr j)))))))

end Omega.FiniteRatio
