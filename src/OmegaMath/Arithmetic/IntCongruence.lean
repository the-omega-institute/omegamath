/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.Coprime
public import OmegaMath.Data.Int

/-!
Omega original.

Divisibility and congruence of integers. Two integers are congruent for a modulus when the
modulus divides their difference, so congruence for modulus zero is equality. The rules cover
sums, products, powers, products of coprime moduli and remainders of natural numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- The power of an integer with a natural-number exponent. -/
def intPow (a : Int) (e : Nat) : Int :=
  Nat.rec Int.one (fun _ p => p.mul a) e

/-- Divisibility of integers. -/
def IntDvd (a b : Int) : Prop := Exists (fun k : Int => Eq b (a.mul k))

/-- Congruence of integers: the modulus divides the difference. -/
def IntCong (m x y : Int) : Prop := IntDvd m (x.sub y)

/-! ### Divisibility of integers -/

private theorem sub_add_sub (a b c : Int) : Eq ((a.sub b).add (b.sub c)) (a.sub c) :=
  (Int.add_assoc a b.neg (b.sub c)).trans
    (congrArg a.add (Int.neg_add_cancel_left b c.neg))

/-- Every integer divides itself. -/
theorem intDvd_refl (m : Int) : IntDvd m m := Exists.intro Int.one (Int.mul_one m).symm

/-- Every integer divides zero. -/
theorem intDvd_zero (m : Int) : IntDvd m Int.zero := Exists.intro Int.zero (Int.mul_zero m).symm

/-- A common divisor of two integers divides their sum. -/
theorem intDvd_add {m x y : Int} (hx : IntDvd m x) (hy : IntDvd m y) :
    IntDvd m (x.add y) :=
  hx.elim (fun s hs => hy.elim (fun t ht =>
    Exists.intro (s.add t) ((Eq.map₂ Int.add hs ht).trans (Int.mul_add m s t).symm)))

/-- A common divisor of two integers divides their difference. -/
theorem intDvd_sub {m x y : Int} (hx : IntDvd m x) (hy : IntDvd m y) :
    IntDvd m (x.sub y) :=
  hx.elim (fun s hs => hy.elim (fun t ht =>
    Exists.intro (s.sub t) ((Eq.map₂ Int.sub hs ht).trans (Int.mul_sub m s t).symm)))

/-- A divisor of an integer divides its multiples, with the new factor on the right. -/
theorem intDvd_mul_right {m x : Int} (hx : IntDvd m x) (y : Int) :
    IntDvd m (x.mul y) :=
  hx.elim (fun s hs => Exists.intro (s.mul y)
    ((congrArg (fun t : Int => t.mul y) hs).trans (Int.mul_assoc m s y)))

/-- A divisor of an integer divides its multiples, with the new factor on the left. -/
theorem intDvd_mul_left {m x : Int} (hx : IntDvd m x) (y : Int) :
    IntDvd m (y.mul x) :=
  Eq.subst (motive := IntDvd m) (Int.mul_comm x y) (intDvd_mul_right hx y)

/-- Divisibility of integers is transitive. -/
theorem intDvd_trans {a b c : Int} (h : IntDvd a b) (g : IntDvd b c) : IntDvd a c :=
  g.elim (fun k hk => Eq.subst (motive := IntDvd a) hk.symm (intDvd_mul_right h k))

/-- A natural number divides an integer exactly when it divides the absolute value. -/
theorem intDvd_ofNat_iff (a : Nat) (x : Int) : Iff (IntDvd (Int.ofNat a) x) (Dvd a x.natAbs) :=
  Iff.intro
    (fun h => h.elim (fun k hk => Exists.intro k.natAbs
      ((congrArg Int.natAbs hk).trans (Int.natAbs_mul (Int.ofNat a) k))))
    (fun h => h.elim (fun k hk =>
      have value : Eq (Int.ofNat x.natAbs) ((Int.ofNat a).mul (Int.ofNat k)) :=
        congrArg Int.ofNat hk
      (Int.natAbs_eq x).elim
        (fun e => Exists.intro (Int.ofNat k) (e.trans value))
        (fun e => Exists.intro (Int.ofNat k).neg (e.trans ((congrArg Int.neg value).trans
          (Int.mul_neg (Int.ofNat a) (Int.ofNat k)).symm)))))

/-- Divisibility of natural numbers is the same among the integers. -/
theorem intDvd_ofNat_ofNat_iff (a b : Nat) :
    Iff (IntDvd (Int.ofNat a) (Int.ofNat b)) (Dvd a b) := intDvd_ofNat_iff a (Int.ofNat b)

/-- A product of coprime numbers divides an integer exactly when both factors do. -/
theorem intDvd_mul_iff_of_coprime {m k : Nat} (hg : Eq (gcd m k) Nat.one) (x : Int) :
    Iff (IntDvd (Int.ofNat (m.mul k)) x)
      (And (IntDvd (Int.ofNat m) x) (IntDvd (Int.ofNat k) x)) :=
  have product := mul_dvd_iff_of_gcd_eq_one hg x.natAbs
  Iff.intro
    (fun h =>
      have both := product.mp ((intDvd_ofNat_iff (m.mul k) x).mp h)
      And.intro ((intDvd_ofNat_iff m x).mpr both.left) ((intDvd_ofNat_iff k x).mpr both.right))
    (fun h => (intDvd_ofNat_iff (m.mul k) x).mpr (product.mpr
      (And.intro ((intDvd_ofNat_iff m x).mp h.left) ((intDvd_ofNat_iff k x).mp h.right))))

/-- Coprime numbers that both divide an integer have a product that divides it. -/
theorem intDvd_mul_of_coprime {m k : Nat} (hg : Eq (gcd m k) Nat.one) {x : Int}
    (hm : IntDvd (Int.ofNat m) x) (hk : IntDvd (Int.ofNat k) x) :
    IntDvd (Int.ofNat (m.mul k)) x :=
  (intDvd_mul_iff_of_coprime hg x).mpr (And.intro hm hk)

/-! ### Congruence of integers -/

/-- Every integer is congruent to itself. -/
theorem intCong_refl (m x : Int) : IntCong m x x :=
  Exists.intro Int.zero ((Int.sub_self x).trans (Int.mul_zero m).symm)

/-- Equal integers are congruent for every modulus. -/
theorem intCong_of_eq (m : Int) {x y : Int} (h : Eq x y) : IntCong m x y :=
  Eq.subst (motive := IntCong m x) h (intCong_refl m x)

/-- Congruence is symmetric. -/
theorem intCong_symm {m x y : Int} (h : IntCong m x y) : IntCong m y x :=
  h.elim (fun k hk => Exists.intro k.neg
    ((Int.neg_sub x y).symm.trans ((congrArg Int.neg hk).trans (Int.mul_neg m k).symm)))

/-- Congruence is transitive. -/
theorem intCong_trans {m x y z : Int} (h : IntCong m x y) (g : IntCong m y z) : IntCong m x z :=
  Eq.subst (motive := IntDvd m) (sub_add_sub x y z) (intDvd_add h g)

/-- Congruences for the same modulus add. -/
theorem intCong_add {m x y u v : Int} (h : IntCong m x y) (g : IntCong m u v) :
    IntCong m (x.add u) (y.add v) :=
  have rearrange : Eq ((x.sub y).add (u.sub v)) ((x.add u).sub (y.add v)) :=
    (Int.add_add_add_comm x y.neg u v.neg).trans (congrArg (x.add u).add Int.neg_add.symm)
  Eq.subst (motive := IntDvd m) rearrange (intDvd_add h g)

/-- Congruent integers have congruent negatives. -/
theorem intCong_neg {m x y : Int} (h : IntCong m x y) : IntCong m x.neg y.neg :=
  Eq.subst (motive := IntDvd m)
    ((Int.neg_sub x y).symm.trans (Int.neg_add (a := x) (b := y.neg)))
    (intCong_symm h)

/-- Congruences for the same modulus subtract. -/
theorem intCong_sub {m x y u v : Int} (h : IntCong m x y) (g : IntCong m u v) :
    IntCong m (x.sub u) (y.sub v) := intCong_add h (intCong_neg g)

/-- Congruences for the same modulus multiply. -/
theorem intCong_mul {m x y u v : Int} (h : IntCong m x y) (g : IntCong m u v) :
    IntCong m (x.mul u) (y.mul v) :=
  intCong_trans (y := y.mul u)
    (Eq.subst (motive := IntDvd m) (Int.sub_mul x y u) (intDvd_mul_right h u))
    (Eq.subst (motive := IntDvd m) (Int.mul_sub y u v) (intDvd_mul_left g y))

/-- Congruent integers have congruent powers. -/
theorem intCong_pow {m x y : Int} (h : IntCong m x y) (e : Nat) :
    IntCong m (intPow x e) (intPow y e) :=
  Nat.rec (motive := fun e => IntCong m (intPow x e) (intPow y e))
    (intCong_refl m Int.one) (fun _ ih => intCong_mul ih h) e

/-- A congruence remains true for every integer divisor of its modulus. -/
theorem intCong_of_intDvd {d m x y : Int} (hd : IntDvd d m) (h : IntCong m x y) :
    IntCong d x y := intDvd_trans hd h

/-- A congruence remains true for every divisor of its modulus. -/
theorem intCong_of_dvd {d m : Nat} (hd : Dvd d m) {x y : Int} (h : IntCong (Int.ofNat m) x y) :
    IntCong (Int.ofNat d) x y :=
  intDvd_trans ((intDvd_ofNat_ofNat_iff d m).mpr hd) h

/-- Congruence for modulus zero is equality. -/
theorem intCong_zero_iff (x y : Int) : Iff (IntCong Int.zero x y) (Eq x y) :=
  Iff.intro (fun h => h.elim (fun k hk => Int.sub_eq_zero.mp (hk.trans (Int.zero_mul k))))
    (intCong_of_eq Int.zero)

/-- All integers are congruent for modulus one. -/
theorem intCong_one (x y : Int) : IntCong Int.one x y :=
  Exists.intro (x.sub y) (Int.one_mul (x.sub y)).symm

/-- Congruence to zero is divisibility. -/
theorem intCong_zero_right_iff (m x : Int) : Iff (IntCong m x Int.zero) (IntDvd m x) :=
  Iff.intro (Eq.subst (motive := IntDvd m) (Int.sub_zero x))
    (Eq.subst (motive := IntDvd m) (Int.sub_zero x).symm)

/-- Congruence for a product of coprime moduli is congruence for both factors. -/
theorem intCong_mul_iff_of_coprime {m k : Nat} (hg : Eq (gcd m k) Nat.one) (x y : Int) :
    Iff (IntCong (Int.ofNat (m.mul k)) x y)
      (And (IntCong (Int.ofNat m) x y) (IntCong (Int.ofNat k) x y)) :=
  intDvd_mul_iff_of_coprime hg (x.sub y)

/-- A factor coprime to the modulus cancels from a congruence. -/
theorem intCong_mul_left_iff_of_coprime {m : Nat} {c : Int} (hg : Eq (gcd m c.natAbs) Nat.one)
    (x y : Int) : Iff (IntCong (Int.ofNat m) (c.mul x) (c.mul y)) (IntCong (Int.ofNat m) x y) :=
  Iff.intro
    (fun h => (intDvd_ofNat_iff m (x.sub y)).mpr (dvd_of_dvd_mul_of_gcd_eq_one hg
      (Eq.subst (motive := Dvd m) (Int.natAbs_mul c (x.sub y))
        ((intDvd_ofNat_iff m (c.mul (x.sub y))).mp
          (Eq.subst (motive := IntDvd (Int.ofNat m)) (Int.mul_sub c x y).symm h)))))
    (intCong_mul (intCong_refl _ c))

/-- A factor on the right that is coprime to the modulus cancels from a congruence. -/
theorem intCong_mul_right_iff_of_coprime {m : Nat} {c : Int} (hg : Eq (gcd m c.natAbs) Nat.one)
    (x y : Int) : Iff (IntCong (Int.ofNat m) (x.mul c) (y.mul c)) (IntCong (Int.ofNat m) x y) :=
  Eq.subst (motive := fun u => Iff (IntCong (Int.ofNat m) u (y.mul c)) (IntCong (Int.ofNat m) x y))
    (Int.mul_comm c x)
    (Eq.subst (motive := fun v => Iff (IntCong (Int.ofNat m) (c.mul x) v)
      (IntCong (Int.ofNat m) x y)) (Int.mul_comm c y) (intCong_mul_left_iff_of_coprime hg x y))

/-! ### Powers -/

/-- Integer powers of a natural number are its natural-number powers. -/
theorem intPow_ofNat (a e : Nat) : Eq (intPow (Int.ofNat a) e) (Int.ofNat (Nat.pow a e)) :=
  Nat.rec (motive := fun e => Eq (intPow (Int.ofNat a) e) (Int.ofNat (Nat.pow a e)))
    (congrArg Int.ofNat (Nat.pow_zero a).symm)
    (fun k ih => (congrArg (fun t : Int => t.mul (Int.ofNat a)) ih).trans
      (congrArg Int.ofNat (Nat.pow_succ (n := a) (m := k)).symm)) e

/-- The first power of an integer is the integer. -/
theorem intPow_one (a : Int) : Eq (intPow a Nat.one) a := Int.one_mul a

/-! ### Remainders -/

/-- A natural number is congruent to its remainder. -/
theorem intCong_remainder (n m : Nat) (hm : Nat.lt Nat.zero m) :
    IntCong (Int.ofNat m) (Int.ofNat n) (Int.ofNat (divMod n m).remainder) :=
  let s := divMod n m
  Exists.intro (Int.ofNat s.quotient)
    ((congrArg (fun t : Nat => (Int.ofNat t).sub (Int.ofNat s.remainder))
      (divMod_spec n m hm).left).trans
        (Int.add_sub_cancel (Int.ofNat (m.mul s.quotient)) (Int.ofNat s.remainder)))

/-- The remainder of an integer, negative ones included, for a positive modulus. -/
def intResidue (x : Int) (m : Nat) : Nat :=
  (divMod (Int.rec (fun k => k) (fun k => m.pred.mul k.succ) x) m).remainder

/-- The remainder of an integer is below the modulus. -/
theorem intResidue_lt (x : Int) {m : Nat} (hm : Nat.lt Nat.zero m) :
    Nat.lt (intResidue x m) m := (divMod_spec _ m hm).right

/-- Every integer is congruent to its remainder. -/
theorem intCong_intResidue (x : Int) {m : Nat} (hm : Nat.lt Nat.zero m) :
    IntCong (Int.ofNat m) x (Int.ofNat (intResidue x m)) :=
  Int.rec (motive := fun x => IntCong (Int.ofNat m) x (Int.ofNat (intResidue x m)))
    (fun k => intCong_remainder k m hm)
    (fun k =>
      have natural : Nat.lt Nat.zero m → IntCong (Int.ofNat m) (Int.negSucc k)
          (Int.ofNat (m.pred.mul k.succ)) :=
        Nat.rec (motive := fun m => Nat.lt Nat.zero m → IntCong (Int.ofNat m) (Int.negSucc k)
            (Int.ofNat (m.pred.mul k.succ)))
          (fun h => False.elim (lt_irrefl Nat.zero h))
          (fun m _ _ => intCong_symm (Exists.intro (Int.ofNat k.succ)
            (congrArg Int.ofNat (Nat.succ_mul m k.succ).symm))) m
      intCong_trans (natural hm) (intCong_remainder (m.pred.mul k.succ) m hm)) x

private theorem remainder_of_difference {x y k m : Nat} (hm : Nat.lt Nat.zero m)
    (h : Eq ((Int.ofNat x).sub (Int.ofNat y)) (Int.ofNat (m.mul k))) :
    Eq (divMod x m).remainder (divMod y m).remainder :=
  have total : Eq x ((m.mul k).add y) := Int.ofNat_inj.mp
    ((Int.sub_add_cancel (Int.ofNat x) (Int.ofNat y)).symm.trans
      (congrArg (fun t : Int => t.add (Int.ofNat y)) h))
  (congrArg (fun t : Nat => (divMod t m).remainder)
    (total.trans (Nat.add_comm (m.mul k) y))).trans (divMod_remainder_add_mul y k m hm)

/-- Two natural numbers differ by an integer multiple of a positive modulus exactly when
they have the same remainder. -/
theorem intDvd_sub_iff_remainder_eq (x y m : Nat) (hm : Nat.lt Nat.zero m) :
    Iff (IntDvd (Int.ofNat m) ((Int.ofNat x).sub (Int.ofNat y)))
      (Eq (divMod x m).remainder (divMod y m).remainder) :=
  Iff.intro
    (fun h => h.elim (fun k => Int.rec
      (motive := fun k => Eq ((Int.ofNat x).sub (Int.ofNat y)) ((Int.ofNat m).mul k) →
        Eq (divMod x m).remainder (divMod y m).remainder)
      (fun _ e => remainder_of_difference hm e)
      (fun k e => (remainder_of_difference (k := k.succ) hm
        ((Int.neg_sub (Int.ofNat x) (Int.ofNat y)).symm.trans ((congrArg Int.neg e).trans
          (Int.mul_neg (Int.ofNat m) (Int.negSucc k)).symm))).symm) k))
    (fun h => intCong_trans (intCong_remainder x m hm)
      (Eq.subst (motive := fun r => IntCong (Int.ofNat m) (Int.ofNat r) (Int.ofNat y)) h.symm
        (intCong_symm (intCong_remainder y m hm))))

private theorem divMod_zero (n : Nat) : Eq (divMod n Nat.zero) (DivMod.mk Nat.zero n) :=
  Nat.rec (motive := fun n => Eq (divMod n Nat.zero) (DivMod.mk Nat.zero n)) rfl
    (fun _ ih => congrArg (DivMod.step Nat.zero) ih) n

/-- Two natural numbers are congruent exactly when they have the same remainder. This includes
modulus zero, where the remainder of a number is the number itself. -/
theorem intCong_ofNat_iff_remainder_eq (x y m : Nat) :
    Iff (IntCong (Int.ofNat m) (Int.ofNat x) (Int.ofNat y))
      (Eq (divMod x m).remainder (divMod y m).remainder) :=
  (eq_zero_or_pos m).elim
    (fun h => Eq.subst (motive := fun m => Iff (IntCong (Int.ofNat m) (Int.ofNat x) (Int.ofNat y))
        (Eq (divMod x m).remainder (divMod y m).remainder)) h.symm
      (have rx := congrArg DivMod.remainder (divMod_zero x)
       have ry := congrArg DivMod.remainder (divMod_zero y)
       Iff.intro
        (fun e => rx.trans ((Int.ofNat_inj.mp ((intCong_zero_iff _ _).mp e)).trans ry.symm))
        (fun e => (intCong_zero_iff _ _).mpr
          (congrArg Int.ofNat (rx.symm.trans (e.trans ry))))))
    (fun h => intDvd_sub_iff_remainder_eq x y m h)

/-- Two natural numbers below the modulus are congruent only when they are equal. -/
theorem eq_of_intCong_of_lt {x y m : Nat} (hx : Nat.lt x m) (hy : Nat.lt y m)
    (h : IntCong (Int.ofNat m) (Int.ofNat x) (Int.ofNat y)) : Eq x y :=
  (divMod_remainder_of_lt hx).symm.trans
    (((intCong_ofNat_iff_remainder_eq x y m).mp h).trans (divMod_remainder_of_lt hy))

/-- The remainder of a power, computed by reducing after every multiplication. -/
def powRemainder (m r e : Nat) : Nat :=
  Nat.rec (divMod Nat.one m).remainder (fun _ y => (divMod (y.mul r) m).remainder) e

/-- Reducing after every multiplication gives the remainder of the whole power. -/
theorem powRemainder_eq (m r e : Nat) (hm : Nat.lt Nat.zero m) :
    Eq (powRemainder m r e) (divMod (Nat.pow r e) m).remainder :=
  Nat.rec (motive := fun e => Eq (powRemainder m r e) (divMod (Nat.pow r e) m).remainder)
    (congrArg (fun t => (divMod t m).remainder) (Nat.pow_zero r).symm)
    (fun k ih =>
      let p := Nat.pow r k
      let s := divMod p m
      have expand : Eq (p.mul r) ((s.remainder.mul r).add (m.mul (s.quotient.mul r))) :=
        (congrArg (fun t : Nat => t.mul r) (divMod_spec p m hm).left).trans
          ((Nat.add_mul (m.mul s.quotient) s.remainder r).trans
            ((congrArg (fun t : Nat => t.add (s.remainder.mul r))
              (Nat.mul_assoc m s.quotient r)).trans (Nat.add_comm _ _)))
      (congrArg (fun t : Nat => (divMod (t.mul r) m).remainder) ih).trans
        ((divMod_remainder_add_mul (s.remainder.mul r) (s.quotient.mul r) m hm).symm.trans
          (congrArg (fun t => (divMod t m).remainder)
            (expand.symm.trans (Nat.pow_succ (n := r) (m := k)).symm)))) e

namespace NatList

/-- The product of pairwise coprime numbers divides an integer exactly when each does. -/
theorem intDvd_prod_iff {s : NatList} (hs : PairwiseCoprime s) (x : Int) :
    Iff (IntDvd (Int.ofNat s.prod) x) (∀ m, Mem m s → IntDvd (Int.ofNat m) x) :=
  NatList.rec (motive := fun s => PairwiseCoprime s →
      Iff (IntDvd (Int.ofNat s.prod) x) (∀ m, Mem m s → IntDvd (Int.ofNat m) x))
    (fun _ => Iff.intro (fun _ _ h => False.elim h)
      (fun _ => Exists.intro x (Int.one_mul x).symm))
    (fun head tail ih h =>
      have split := intDvd_mul_iff_of_coprime ((gcd_prod_eq_one_iff head tail).mpr h.left) x
      Iff.intro
        (fun d m hm => hm.elim
          (fun e => Eq.subst (motive := fun k => IntDvd (Int.ofNat k) x) e.symm (split.mp d).left)
          ((ih h.right).mp (split.mp d).right m))
        (fun d => split.mpr (And.intro (d head (Or.inl rfl))
          ((ih h.right).mpr (fun m hm => d m (Or.inr hm)))))) s hs

/-- The product of pairwise coprime numbers divides exactly their common multiples. -/
theorem prod_dvd_iff {s : NatList} (hs : PairwiseCoprime s) (n : Nat) :
    Iff (Dvd s.prod n) (∀ m, Mem m s → Dvd m n) :=
  have whole := intDvd_prod_iff hs (Int.ofNat n)
  Iff.intro
    (fun h m hm => (intDvd_ofNat_ofNat_iff m n).mp
      (whole.mp ((intDvd_ofNat_ofNat_iff s.prod n).mpr h) m hm))
    (fun h => (intDvd_ofNat_ofNat_iff s.prod n).mp
      (whole.mpr (fun m hm => (intDvd_ofNat_ofNat_iff m n).mpr (h m hm))))

/-- Congruence modulo a product of pairwise coprime numbers is congruence modulo each. -/
theorem intCong_prod_iff {s : NatList} (hs : PairwiseCoprime s) (x y : Int) :
    Iff (IntCong (Int.ofNat s.prod) x y) (∀ m, Mem m s → IntCong (Int.ofNat m) x y) :=
  intDvd_prod_iff hs (x.sub y)

end NatList

end Omega.Arithmetic
