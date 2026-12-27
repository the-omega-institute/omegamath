/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.Valuation
public import OmegaMath.Data.FiniteRatio.Power

/-!
Omega original.

The integer exponent of a prime in an exact ratio: the exponent in the numerator minus the
exponent in the denominator. It depends only on the value of the ratio, is additive on products
and, taken over all primes, determines the absolute value of a nonzero ratio.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

private theorem cross_sub {a b c d : Int} (h : Eq (a.add d) (c.add b)) :
    Eq (a.sub b) (c.sub d) :=
  have shift (x y z : Int) : Eq ((x.add z).sub (y.add z)) (x.sub y) :=
    (congrArg (Int.add (x.add z)) Int.neg_add).trans
      ((Int.add_add_add_comm x z y.neg z.neg).trans
        ((congrArg (Int.add (x.sub y)) (Int.add_right_neg z)).trans (Int.add_zero _)))
  (shift a b d).symm.trans ((Eq.map₂ Int.sub h (Int.add_comm b d)).trans (shift c d b))

private theorem uncross_sub {a b c d : Int} (h : Eq (a.sub b) (c.sub d)) :
    Eq (a.add d) (c.add b) :=
  have restore (x y z : Int) : Eq ((x.sub y).add (y.add z)) (x.add z) :=
    (Int.add_assoc _ y z).symm.trans (congrArg (fun t : Int => t.add z) (Int.sub_add_cancel x y))
  (restore a b d).symm.trans ((Eq.map₂ Int.add h (Int.add_comm b d)).trans (restore c d b))

/-- The exponent of `p` in an exact ratio: its exponent in the numerator minus its exponent in
the denominator, and by convention zero for the ratio zero. When `p` is not prime the value
depends on the chosen fraction and not only on the ratio: for `p = 4` it is one for `4/2` and
zero for `2/1`. For a prime it does not depend on the fraction, by `ratioValuation_congr`. -/
def ratioValuation (p : Nat) (x : FiniteRatio) : Int :=
  Nat.rec (motive := fun _ => Int) Int.zero (fun k _ =>
    (Int.ofNat (valuation p k.succ)).sub (Int.ofNat (valuation p x.denPred.succ))) x.num.natAbs

/-- A nonzero ratio has a numerator of positive size. -/
theorem num_natAbs_pos {x : FiniteRatio} (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    Nat.lt Nat.zero x.num.natAbs :=
  pos_of_ne_zero (fun e => h (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr
    (Int.natAbs_eq_zero.mp e)))

/-- For a nonzero ratio the exponent is the difference of the exponents in the numerator and in
the denominator of the fraction that represents it, reduced or not. For a number `p` that is not
prime this difference may change with the fraction. -/
theorem ratioValuation_eq_sub (p : Nat) {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    Eq (ratioValuation p x) ((Int.ofNat (valuation p x.num.natAbs)).sub
      (Int.ofNat (valuation p x.denPred.succ))) :=
  Nat.rec (motive := fun n => Nat.lt Nat.zero n → Eq (Nat.rec (motive := fun _ => Int) Int.zero
      (fun k _ => (Int.ofNat (valuation p k.succ)).sub
        (Int.ofNat (valuation p x.denPred.succ))) n)
      ((Int.ofNat (valuation p n)).sub (Int.ofNat (valuation p x.denPred.succ))))
    (fun h => False.elim (lt_irrefl Nat.zero h)) (fun _ _ _ => rfl) x.num.natAbs
    (num_natAbs_pos h)

/-- The ratio zero has all exponents zero, by convention. -/
theorem ratioValuation_of_zero (p : Nat) {x : FiniteRatio}
    (h : FiniteRatio.Equivalent x FiniteRatio.zero) : Eq (ratioValuation p x) Int.zero :=
  Eq.subst (motive := fun n => Eq (Nat.rec (motive := fun _ => Int) Int.zero
      (fun k _ => (Int.ofNat (valuation p k.succ)).sub
        (Int.ofNat (valuation p x.denPred.succ))) n) Int.zero)
    (Int.natAbs_eq_zero.mpr (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp h)).symm rfl

private theorem natAbs_cross {x y : FiniteRatio} (h : FiniteRatio.Equivalent x y) :
    Eq (x.num.natAbs.mul y.denPred.succ) (y.num.natAbs.mul x.denPred.succ) :=
  (Int.natAbs_mul x.num (IntRatio.denominator y.denPred)).symm.trans
    ((congrArg Int.natAbs h).trans (Int.natAbs_mul y.num (IntRatio.denominator x.denPred)))

/-- **The exponent is well defined.** It depends only on the value of the ratio, not on the
fraction that represents it. For fractions of the ratio zero this holds by the convention that
all exponents are zero. -/
theorem ratioValuation_congr {p : Nat} (hp : IsPrime p) {x y : FiniteRatio}
    (h : FiniteRatio.Equivalent x y) : Eq (ratioValuation p x) (ratioValuation p y) :=
  (FiniteRatio.equivalent_or_not x FiniteRatio.zero).elim
    (fun hx => (ratioValuation_of_zero p hx).trans (ratioValuation_of_zero p
      (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm h) hx)).symm)
    (fun hx =>
      have hy : Not (FiniteRatio.Equivalent y FiniteRatio.zero) :=
        fun e => hx (FiniteRatio.equivalent_trans h e)
      have sums : Eq ((valuation p x.num.natAbs).add (valuation p y.denPred.succ))
          ((valuation p y.num.natAbs).add (valuation p x.denPred.succ)) :=
        (valuation_mul hp (num_natAbs_pos hx) (Nat.succ_le_succ (Nat.zero_le _))).symm.trans
          ((congrArg (valuation p) (natAbs_cross h)).trans
            (valuation_mul hp (num_natAbs_pos hy) (Nat.succ_le_succ (Nat.zero_le _))))
      (ratioValuation_eq_sub p hx).trans
        ((cross_sub (a := Int.ofNat (valuation p x.num.natAbs))
          (b := Int.ofNat (valuation p x.denPred.succ))
          (c := Int.ofNat (valuation p y.num.natAbs))
          (d := Int.ofNat (valuation p y.denPred.succ)) (congrArg Int.ofNat sums)).trans
            (ratioValuation_eq_sub p hy).symm))

/-- **The exponent of a prime is additive** on products of nonzero ratios. -/
theorem ratioValuation_mul {p : Nat} (hp : IsPrime p) {x y : FiniteRatio}
    (hx : Not (FiniteRatio.Equivalent x FiniteRatio.zero))
    (hy : Not (FiniteRatio.Equivalent y FiniteRatio.zero)) :
    Eq (ratioValuation p (x.mul y)) ((ratioValuation p x).add (ratioValuation p y)) :=
  let a := Int.ofNat (valuation p x.num.natAbs)
  let b := Int.ofNat (valuation p x.denPred.succ)
  let c := Int.ofNat (valuation p y.num.natAbs)
  let d := Int.ofNat (valuation p y.denPred.succ)
  have top : Eq (valuation p (x.mul y).num.natAbs)
      ((valuation p x.num.natAbs).add (valuation p y.num.natAbs)) :=
    (congrArg (valuation p) (Int.natAbs_mul x.num y.num)).trans
      (valuation_mul hp (num_natAbs_pos hx) (num_natAbs_pos hy))
  have bottom : Eq (valuation p (x.mul y).denPred.succ)
      ((valuation p x.denPred.succ).add (valuation p y.denPred.succ)) :=
    (congrArg (valuation p) (IntRatio.nat_denominator_mul x.denPred y.denPred).symm).trans
      (valuation_mul hp (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _)))
  have split : Eq ((a.add c).sub (b.add d)) ((a.sub b).add (c.sub d)) :=
    (congrArg (Int.add (a.add c)) Int.neg_add).trans (Int.add_add_add_comm a c b.neg d.neg)
  (ratioValuation_eq_sub p (FiniteRatio.mul_ne_zero hx hy)).trans
    ((Eq.map₂ Int.sub (congrArg Int.ofNat top) (congrArg Int.ofNat bottom)).trans
      (split.trans (Eq.map₂ Int.add (ratioValuation_eq_sub p hx).symm
        (ratioValuation_eq_sub p hy).symm)))

/-- For a positive number seen as a ratio the exponent is the exponent in that number. -/
theorem ratioValuation_ofNat {p : Nat} (hp : IsPrime p) {n : Nat} (hn : Nat.lt Nat.zero n) :
    Eq (ratioValuation p (FiniteRatio.ofNat n)) (Int.ofNat (valuation p n)) :=
  (ratioValuation_eq_sub p (FiniteRatio.ne_zero_of_pos (FiniteRatio.ofNat_pos hn))).trans
    ((congrArg (fun k : Nat => (Int.ofNat (valuation p n)).sub (Int.ofNat k))
      (valuation_one hp.left)).trans (Int.sub_zero _))

/-- All exponents of the ratio one are zero. -/
theorem ratioValuation_one {p : Nat} (hp : IsPrime p) :
    Eq (ratioValuation p FiniteRatio.one) Int.zero :=
  (ratioValuation_ofNat hp (Nat.le_refl Nat.one)).trans
    (congrArg Int.ofNat (valuation_one hp.left))

/-- A ratio and its negative have the same exponents. -/
theorem ratioValuation_neg (p : Nat) (x : FiniteRatio) :
    Eq (ratioValuation p x.neg) (ratioValuation p x) :=
  congrArg (fun n : Nat => Nat.rec (motive := fun _ => Int) Int.zero (fun k _ =>
    (Int.ofNat (valuation p k.succ)).sub (Int.ofNat (valuation p x.denPred.succ))) n)
    (Int.natAbs_neg x.num)

/-- A ratio and its absolute value have the same exponents. -/
theorem ratioValuation_abs (p : Nat) (x : FiniteRatio) :
    Eq (ratioValuation p x.abs) (ratioValuation p x) :=
  (FiniteRatio.max_cases x x.neg).elim
    (fun h => (congrArg (ratioValuation p) h.left).trans (ratioValuation_neg p x))
    (fun h => congrArg (ratioValuation p) h.left)

/-- The reciprocal of a ratio has the opposite exponents. For the ratio zero, whose reciprocal is
zero in this library, this holds only by the conventions for zero. -/
theorem ratioValuation_inv {p : Nat} (hp : IsPrime p) (x : FiniteRatio) :
    Eq (ratioValuation p x.inv) (ratioValuation p x).neg :=
  (FiniteRatio.equivalent_or_not x FiniteRatio.zero).elim
    (fun h => (ratioValuation_of_zero p (FiniteRatio.inv_zero h)).trans
      (congrArg Int.neg (ratioValuation_of_zero p h)).symm)
    (fun h => (Int.neg_eq_of_add_eq_zero
      ((ratioValuation_mul hp h (fun e => h (FiniteRatio.inv_eq_zero_iff.mp e))).symm.trans
        ((ratioValuation_congr hp (FiniteRatio.mul_inv_cancel_of_ne h)).trans
          (ratioValuation_one hp)))).symm)

/-- The exponent of a prime in an integer power of a positive ratio is the exponent in the
base times the power. -/
theorem ratioValuation_zpow {p : Nat} (hp : IsPrime p) {x : FiniteRatio}
    (hx : FiniteRatio.Lt FiniteRatio.zero x) (z : Int) :
    Eq (ratioValuation p (x.zpow z)) (z.mul (ratioValuation p x)) :=
  let v := ratioValuation p x
  have natural (n : Nat) :
      Eq (ratioValuation p (rationalRing.powNat x n)) ((Int.ofNat n).mul v) :=
    Nat.rec (motive := fun n => Eq (ratioValuation p (rationalRing.powNat x n))
        ((Int.ofNat n).mul v))
      ((ratioValuation_one hp).trans (Int.zero_mul v).symm)
      (fun n ih => (ratioValuation_mul hp (FiniteRatio.ne_zero_of_pos hx)
        (FiniteRatio.ne_zero_of_pos (FiniteRatio.powNat_pos hx n))).trans
          ((congrArg v.add ih).trans ((Int.add_comm v _).trans
            ((congrArg (Int.add ((Int.ofNat n).mul v)) (Int.one_mul v).symm).trans
              (Int.add_mul (Int.ofNat n) Int.one v).symm)))) n
  Int.rec (motive := fun z => Eq (ratioValuation p (x.zpow z)) (z.mul v)) natural
    (fun n => (ratioValuation_inv hp _).trans ((congrArg Int.neg (natural n.succ)).trans
      (Int.neg_mul (Int.ofNat n.succ) v).symm)) z

/-- The exponent of a prime in its own integer power is the exponent of that power. -/
theorem ratioValuation_prime_zpow {p : Nat} (hp : IsPrime p) (z : Int) :
    Eq (ratioValuation p ((FiniteRatio.ofNat p).zpow z)) z :=
  (ratioValuation_zpow hp (FiniteRatio.ofNat_pos hp.pos) z).trans
    ((congrArg z.mul ((ratioValuation_ofNat hp hp.pos).trans
      (congrArg Int.ofNat (valuation_self hp.left)))).trans (Int.mul_one z))

/-- The exponent of a prime in an integer power of a different prime is zero. -/
theorem ratioValuation_prime_zpow_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : Not (Eq p q)) (z : Int) :
    Eq (ratioValuation p ((FiniteRatio.ofNat q).zpow z)) Int.zero :=
  (ratioValuation_zpow hp (FiniteRatio.ofNat_pos hq.pos) z).trans
    ((congrArg z.mul ((ratioValuation_ofNat hp hq.pos).trans
      (congrArg Int.ofNat (valuation_prime_of_ne hp hq h)))).trans (Int.mul_zero z))

/-- **Positive ratios are determined by their exponents.** Two positive ratios have the same
value exactly when every prime has the same exponent in both. -/
theorem equivalent_iff_ratioValuation_eq {x y : FiniteRatio}
    (hx : FiniteRatio.Lt FiniteRatio.zero x) (hy : FiniteRatio.Lt FiniteRatio.zero y) :
    Iff (FiniteRatio.Equivalent x y)
      (∀ p, IsPrime p → Eq (ratioValuation p x) (ratioValuation p y)) :=
  Iff.intro (fun h _ hp => ratioValuation_congr hp h)
    (fun h =>
      have ex := FiniteRatio.ne_zero_of_pos hx
      have ey := FiniteRatio.ne_zero_of_pos hy
      have positive (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
      have form {w : FiniteRatio} (hw : FiniteRatio.Lt FiniteRatio.zero w) :
          Eq w.num (Int.ofNat w.num.natAbs) :=
        Int.eq_natAbs_of_nonneg (Eq.subst (motive := Int.NonNeg) (Int.sub_zero w.num).symm
          (FiniteRatio.zero_le_iff_num_nonneg.mp hw.left))
      have cross : Eq (x.num.natAbs.mul y.denPred.succ) (y.num.natAbs.mul x.denPred.succ) :=
        (eq_iff_valuation_eq (mul_pos (num_natAbs_pos ex) (positive _))
          (mul_pos (num_natAbs_pos ey) (positive _))).mpr (fun p hp =>
            (valuation_mul hp (num_natAbs_pos ex) (positive _)).trans
              ((Int.ofNat_inj.mp (uncross_sub ((ratioValuation_eq_sub p ex).symm.trans
                ((h p hp).trans (ratioValuation_eq_sub p ey))))).trans
                (valuation_mul hp (num_natAbs_pos ey) (positive _)).symm))
      (congrArg (fun a : Int => a.mul (IntRatio.denominator y.denPred)) (form hx)).trans
        ((congrArg Int.ofNat cross).trans
          (congrArg (fun a : Int => a.mul (IntRatio.denominator x.denPred)) (form hy)).symm))

/-- **Nonzero ratios are determined by their exponents up to sign.** Two nonzero ratios have the
same absolute value exactly when every prime has the same exponent in both. -/
theorem abs_equivalent_iff_ratioValuation_eq {x y : FiniteRatio}
    (hx : Not (FiniteRatio.Equivalent x FiniteRatio.zero))
    (hy : Not (FiniteRatio.Equivalent y FiniteRatio.zero)) :
    Iff (FiniteRatio.Equivalent x.abs y.abs)
      (∀ p, IsPrime p → Eq (ratioValuation p x) (ratioValuation p y)) :=
  let base := equivalent_iff_ratioValuation_eq (FiniteRatio.abs_pos hx) (FiniteRatio.abs_pos hy)
  Iff.intro
    (fun h p hp => (ratioValuation_abs p x).symm.trans
      ((base.mp h p hp).trans (ratioValuation_abs p y)))
    (fun h => base.mpr (fun p hp => (ratioValuation_abs p x).trans
      ((h p hp).trans (ratioValuation_abs p y).symm)))

/-- A prime with a nonzero exponent in a ratio is at most the sum of the sizes of the numerator
and the denominator. -/
theorem le_of_ratioValuation_ne_zero {p : Nat} (hp : IsPrime p) {x : FiniteRatio}
    (h : Not (Eq (ratioValuation p x) Int.zero)) :
    Nat.le p (x.num.natAbs.add x.denPred.succ) :=
  have hx : Not (FiniteRatio.Equivalent x FiniteRatio.zero) :=
    fun e => h (ratioValuation_of_zero p e)
  have positive := num_natAbs_pos hx
  have bottom : Nat.lt Nat.zero x.denPred.succ := Nat.succ_le_succ (Nat.zero_le _)
  (eq_zero_or_pos (valuation p x.num.natAbs)).elim
    (fun a => (eq_zero_or_pos (valuation p x.denPred.succ)).elim
      (fun b => False.elim (h ((ratioValuation_eq_sub p hx).trans
        (Eq.map₂ (fun m n : Nat => (Int.ofNat m).sub (Int.ofNat n)) a b))))
      (fun b => Nat.le_trans
        (le_of_dvd_of_pos ((valuation_pos_iff_dvd hp.left bottom).mp b) bottom)
        (Eq.subst (motive := Nat.le x.denPred.succ) (Nat.add_comm x.denPred.succ x.num.natAbs)
          (Nat.add_le_add_left (Nat.zero_le _) x.denPred.succ))))
    (fun a => Nat.le_trans
      (le_of_dvd_of_pos ((valuation_pos_iff_dvd hp.left positive).mp a) positive)
      (Nat.add_le_add_left (Nat.zero_le _) x.num.natAbs))

/-! ### Products of prime powers with integer exponents -/

/-- The product of the ratios `f p` over the entries `p` of a list. -/
def ratioProd (f : Nat → FiniteRatio) (s : NatList) : FiniteRatio :=
  NatList.rec FiniteRatio.one (fun p _ rest => (f p).mul rest) s

/-- A product of positive ratios is positive. -/
theorem ratioProd_pos {f : Nat → FiniteRatio} {s : NatList}
    (h : ∀ p, NatList.Mem p s → FiniteRatio.Lt FiniteRatio.zero (f p)) :
    FiniteRatio.Lt FiniteRatio.zero (ratioProd f s) :=
  NatList.rec (motive := fun s => (∀ p, NatList.Mem p s →
      FiniteRatio.Lt FiniteRatio.zero (f p)) → FiniteRatio.Lt FiniteRatio.zero (ratioProd f s))
    (fun _ => FiniteRatio.zero_lt_one)
    (fun p _ ih h => FiniteRatio.mul_pos (h p (Or.inl rfl)) (ih (fun q m => h q (Or.inr m)))) s h

/-- A product changes by an equivalent value when its factors do. -/
theorem ratioProd_congr {f g : Nat → FiniteRatio} {s : NatList}
    (h : ∀ p, NatList.Mem p s → FiniteRatio.Equivalent (f p) (g p)) :
    FiniteRatio.Equivalent (ratioProd f s) (ratioProd g s) :=
  NatList.rec (motive := fun s => (∀ p, NatList.Mem p s → FiniteRatio.Equivalent (f p) (g p)) →
      FiniteRatio.Equivalent (ratioProd f s) (ratioProd g s))
    (fun _ => FiniteRatio.equivalent_refl _)
    (fun p _ ih h => FiniteRatio.mul_congr (h p (Or.inl rfl)) (ih (fun q m => h q (Or.inr m))))
    s h

/-- The product `∏ p ^ e(p)` over the entries of a list, with integer exponents. -/
def primePowerProduct (e : Nat → Int) (s : NatList) : FiniteRatio :=
  ratioProd (fun p => (FiniteRatio.ofNat p).zpow (e p)) s

/-- A product of integer powers of primes is positive. -/
theorem primePowerProduct_pos (e : Nat → Int) {s : NatList} (hs : NatList.AllPrime s) :
    FiniteRatio.Lt FiniteRatio.zero (primePowerProduct e s) :=
  ratioProd_pos (fun p m => FiniteRatio.zpow_pos (FiniteRatio.ofNat_pos (hs p m).pos) (e p))

/-- **Exponents of a product of integer prime powers.** For different primes, a listed prime has
its prescribed exponent in the product and every other prime has exponent zero. -/
theorem ratioValuation_primePowerProduct (e : Nat → Int) {s : NatList}
    (hs : NatList.AllPrime s) (distinct : NatList.Distinct s) {p : Nat} (hp : IsPrime p) :
    And (NatList.Mem p s → Eq (ratioValuation p (primePowerProduct e s)) (e p))
      (Not (NatList.Mem p s) → Eq (ratioValuation p (primePowerProduct e s)) Int.zero) :=
  NatList.rec (motive := fun s => NatList.AllPrime s → NatList.Distinct s →
      And (NatList.Mem p s → Eq (ratioValuation p (primePowerProduct e s)) (e p))
        (Not (NatList.Mem p s) → Eq (ratioValuation p (primePowerProduct e s)) Int.zero))
    (fun _ _ => And.intro (fun m => False.elim m) (fun _ => ratioValuation_one hp))
    (fun q t ih hs hd =>
      have hq : IsPrime q := hs q (Or.inl rfl)
      have split := ratioValuation_mul hp
        (FiniteRatio.ne_zero_of_pos (FiniteRatio.zpow_pos (FiniteRatio.ofNat_pos hq.pos) (e q)))
        (FiniteRatio.ne_zero_of_pos (primePowerProduct_pos e hs.tail))
      have rest := ih hs.tail hd.right
      have other (ne : Not (Eq p q)) :
          Eq (ratioValuation p (primePowerProduct e (NatList.cons q t)))
            (ratioValuation p (primePowerProduct e t)) :=
        split.trans ((congrArg (fun x : Int => x.add (ratioValuation p (primePowerProduct e t)))
          (ratioValuation_prime_zpow_of_ne hp hq ne (e q))).trans (Int.zero_add _))
      And.intro
        (fun m => (NatList.eq_or_ne p q).elim
          (fun eq =>
            have absent : Not (NatList.Mem p t) := Eq.subst
              (motive := fun x => Not (NatList.Mem x t)) eq.symm hd.left
            split.trans ((Eq.map₂ Int.add
              (Eq.subst (motive := fun x =>
                  Eq (ratioValuation p ((FiniteRatio.ofNat x).zpow (e x))) (e p)) eq
                (ratioValuation_prime_zpow hp (e p))) (rest.right absent)).trans
                  (Int.add_zero _)))
          (fun ne => (other ne).trans (rest.left (m.elim (fun eq => False.elim (ne eq))
            (fun m => m)))))
        (fun n => (other (fun eq => n (Or.inl eq))).trans
          (rest.right (fun m => n (Or.inr m)))))
    s hs distinct

end Omega.Arithmetic
