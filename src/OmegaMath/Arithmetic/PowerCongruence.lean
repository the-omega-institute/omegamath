/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.GCD

/-!
Omega original.

Congruences between two fixed powers of every integer. A modulus passes exactly when a
finite check of its residues passes, and coprime moduli can be checked separately. For the
exponents thirteen and one, the moduli that pass are the divisors of 2 * 3 * 5 * 7 * 13 = 2730.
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

/-- The modulus `m` divides `n ^ a - n ^ b` for every integer `n`. -/
def PowerCongruence (m a b : Nat) : Prop :=
  ∀ n : Int, IntDvd (Int.ofNat m) ((intPow n a).sub (intPow n b))

/-! ## Integer congruences -/

private def Cong (m x y : Int) : Prop := IntDvd m (x.sub y)

private theorem sub_add_sub (a b c : Int) : Eq ((a.sub b).add (b.sub c)) (a.sub c) :=
  (Int.add_assoc a b.neg (b.sub c)).trans
    (congrArg a.add (Int.neg_add_cancel_left b c.neg))

private theorem sub_add_cancel (a b : Int) : Eq ((a.sub b).add b) a :=
  (Int.add_assoc a b.neg b).trans ((congrArg a.add (Int.add_left_neg b)).trans (Int.add_zero a))

private theorem add_sub_cancel (a b : Int) : Eq ((a.add b).sub b) a :=
  (Int.add_assoc a b b.neg).trans ((congrArg a.add (Int.add_right_neg b)).trans (Int.add_zero a))

private theorem neg_sub (a b : Int) : Eq (a.sub b).neg (b.sub a) :=
  (Int.neg_add (a := a) (b := b.neg)).trans
    ((congrArg a.neg.add (Int.neg_neg b)).trans (Int.add_comm a.neg b))

private theorem intDvd_add {m x y : Int} (hx : IntDvd m x) (hy : IntDvd m y) :
    IntDvd m (x.add y) :=
  hx.elim (fun s hs => hy.elim (fun t ht =>
    Exists.intro (s.add t) ((Eq.map₂ Int.add hs ht).trans (Int.mul_add m s t).symm)))

private theorem intDvd_sub {m x y : Int} (hx : IntDvd m x) (hy : IntDvd m y) :
    IntDvd m (x.sub y) :=
  hx.elim (fun s hs => hy.elim (fun t ht =>
    Exists.intro (s.sub t) ((Eq.map₂ Int.sub hs ht).trans (Int.mul_sub m s t).symm)))

private theorem intDvd_mul_right {m x : Int} (hx : IntDvd m x) (y : Int) :
    IntDvd m (x.mul y) :=
  hx.elim (fun s hs => Exists.intro (s.mul y)
    ((congrArg (fun t : Int => t.mul y) hs).trans (Int.mul_assoc m s y)))

private theorem intDvd_mul_left {m x : Int} (hx : IntDvd m x) (y : Int) :
    IntDvd m (y.mul x) :=
  Eq.subst (motive := IntDvd m) (Int.mul_comm x y) (intDvd_mul_right hx y)

private theorem intDvd_trans {a b c : Int} (h : IntDvd a b) (g : IntDvd b c) : IntDvd a c :=
  g.elim (fun k hk => Eq.subst (motive := IntDvd a) hk.symm (intDvd_mul_right h k))

private theorem cong_refl (m x : Int) : Cong m x x :=
  Exists.intro Int.zero ((Int.sub_self x).trans (Int.mul_zero m).symm)

private theorem cong_symm {m x y : Int} (h : Cong m x y) : Cong m y x :=
  h.elim (fun k hk => Exists.intro k.neg
    ((neg_sub x y).symm.trans ((congrArg Int.neg hk).trans (Int.mul_neg m k).symm)))

private theorem cong_trans {m x y z : Int} (h : Cong m x y) (g : Cong m y z) : Cong m x z :=
  Eq.subst (motive := IntDvd m) (sub_add_sub x y z) (intDvd_add h g)

private theorem cong_mul {m x y u v : Int} (h : Cong m x y) (g : Cong m u v) :
    Cong m (x.mul u) (y.mul v) :=
  cong_trans (y := y.mul u)
    (Eq.subst (motive := IntDvd m) (Int.sub_mul x y u) (intDvd_mul_right h u))
    (Eq.subst (motive := IntDvd m) (Int.mul_sub y u v) (intDvd_mul_left g y))

private theorem cong_pow {m x y : Int} (h : Cong m x y) (e : Nat) :
    Cong m (intPow x e) (intPow y e) :=
  Nat.rec (motive := fun e => Cong m (intPow x e) (intPow y e))
    (cong_refl m Int.one) (fun _ ih => cong_mul ih h) e

/-- Integer powers of a natural number are its natural-number powers. -/
theorem intPow_ofNat (a e : Nat) : Eq (intPow (Int.ofNat a) e) (Int.ofNat (Nat.pow a e)) :=
  Nat.rec (motive := fun e => Eq (intPow (Int.ofNat a) e) (Int.ofNat (Nat.pow a e)))
    (congrArg Int.ofNat (Nat.pow_zero a).symm)
    (fun k ih => (congrArg (fun t : Int => t.mul (Int.ofNat a)) ih).trans
      (congrArg Int.ofNat (Nat.pow_succ (n := a) (m := k)).symm)) e

/-- The first power of an integer is the integer. -/
theorem intPow_one (a : Int) : Eq (intPow a Nat.one) a := Int.one_mul a

/-! ## Residues -/

private theorem cong_remainder (n m : Nat) (hm : Nat.lt Nat.zero m) :
    Cong (Int.ofNat m) (Int.ofNat n) (Int.ofNat (divMod n m).remainder) :=
  let s := divMod n m
  Exists.intro (Int.ofNat s.quotient)
    ((congrArg (fun t : Nat => (Int.ofNat t).sub (Int.ofNat s.remainder))
      (divMod_spec n m hm).left).trans
        (add_sub_cancel (Int.ofNat (m.mul s.quotient)) (Int.ofNat s.remainder)))

private theorem cong_natural (n : Int) (m : Nat) :
    Exists (fun x : Nat => Cong (Int.ofNat m.succ) n (Int.ofNat x)) :=
  Int.rec (motive := fun n => Exists (fun x : Nat => Cong (Int.ofNat m.succ) n (Int.ofNat x)))
    (fun k => Exists.intro k (cong_refl _ _))
    (fun k => Exists.intro (m.mul k.succ) (cong_symm (Exists.intro (Int.ofNat k.succ)
      (congrArg Int.ofNat (Nat.succ_mul m k.succ).symm)))) n

private theorem cong_residue (n : Int) (m : Nat) (hm : Nat.lt Nat.zero m) :
    Exists (fun r : Nat => And (Nat.lt r m) (Cong (Int.ofNat m) n (Int.ofNat r))) :=
  Nat.rec (motive := fun m => Nat.lt Nat.zero m →
      Exists (fun r : Nat => And (Nat.lt r m) (Cong (Int.ofNat m) n (Int.ofNat r))))
    (fun h => False.elim (lt_irrefl Nat.zero h))
    (fun m _ h => (cong_natural n m).elim (fun x hx =>
      Exists.intro (divMod x m.succ).remainder
        (And.intro (divMod_spec x m.succ h).right (cong_trans hx (cong_remainder x m.succ h)))))
    m hm

/-- Adding a multiple of the divisor leaves the remainder unchanged. -/
theorem divMod_remainder_add_mul (x k m : Nat) (hm : Nat.lt Nat.zero m) :
    Eq (divMod (x.add (m.mul k)) m).remainder (divMod x m).remainder :=
  let s := divMod x m
  let y := x.add (m.mul k)
  have split : Eq y ((m.mul (s.quotient.add k)).add s.remainder) :=
    (congrArg (fun t : Nat => t.add (m.mul k)) (divMod_spec x m hm).left).trans
      ((Nat.add_right_comm (m.mul s.quotient) s.remainder (m.mul k)).trans
        (congrArg (fun t : Nat => t.add s.remainder) (Nat.mul_add m s.quotient k).symm))
  divMod_remainder_unique ((divMod_spec y m hm).left.symm.trans split)
    (divMod_spec y m hm).right (divMod_spec x m hm).right

private theorem remainder_of_difference {x y k m : Nat} (hm : Nat.lt Nat.zero m)
    (h : Eq ((Int.ofNat x).sub (Int.ofNat y)) (Int.ofNat (m.mul k))) :
    Eq (divMod x m).remainder (divMod y m).remainder :=
  have total : Eq x ((m.mul k).add y) := Int.ofNat_inj.mp
    ((sub_add_cancel (Int.ofNat x) (Int.ofNat y)).symm.trans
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
        ((neg_sub (Int.ofNat x) (Int.ofNat y)).symm.trans ((congrArg Int.neg e).trans
          (Int.mul_neg (Int.ofNat m) (Int.negSucc k)).symm))).symm) k))
    (fun h => cong_trans (cong_remainder x m hm)
      (Eq.subst (motive := fun r => Cong (Int.ofNat m) (Int.ofNat r) (Int.ofNat y)) h.symm
        (cong_symm (cong_remainder y m hm))))

/-- For a positive modulus, two powers of every integer agree exactly when they leave the
same remainder at every natural number below the modulus. -/
theorem powerCongruence_iff_remainders (m a b : Nat) (hm : Nat.lt Nat.zero m) :
    Iff (PowerCongruence m a b) (∀ r, Nat.lt r m →
      Eq (divMod (Nat.pow r a) m).remainder (divMod (Nat.pow r b) m).remainder) :=
  Iff.intro
    (fun h r _ => (intDvd_sub_iff_remainder_eq (Nat.pow r a) (Nat.pow r b) m hm).mp
      (Eq.subst (motive := IntDvd (Int.ofNat m))
        (Eq.map₂ Int.sub (intPow_ofNat r a) (intPow_ofNat r b)) (h (Int.ofNat r))))
    (fun h n => (cong_residue n m hm).elim (fun r hr =>
      have middle : Cong (Int.ofNat m) (intPow (Int.ofNat r) a) (intPow (Int.ofNat r) b) :=
        Eq.subst (motive := IntDvd (Int.ofNat m))
          (Eq.map₂ Int.sub (intPow_ofNat r a) (intPow_ofNat r b)).symm
          ((intDvd_sub_iff_remainder_eq (Nat.pow r a) (Nat.pow r b) m hm).mpr (h r hr.left))
      cong_trans (cong_pow hr.right a) (cong_trans middle (cong_symm (cong_pow hr.right b)))))

/-! ## The finite check -/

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

/-- Compare the two power remainders at every natural number below `bound`. -/
def powerCheckBelow (m a b bound : Nat) : Bool :=
  Nat.rec Bool.true (fun r passed =>
    Bool.rec Bool.false passed (natEq (powRemainder m r a) (powRemainder m r b))) bound

/-- Compare the two power remainders at every residue of the modulus. -/
def powerCheck (m a b : Nat) : Bool := powerCheckBelow m a b m

private theorem false_ne_true (h : Eq Bool.false Bool.true) : False :=
  Eq.subst (motive := fun t => Bool.rec (motive := fun _ => Prop) True False t) h True.intro

private theorem powerCheckBelow_iff (m a b bound : Nat) :
    Iff (Eq (powerCheckBelow m a b bound) Bool.true)
      (∀ r, Nat.lt r bound → Eq (powRemainder m r a) (powRemainder m r b)) :=
  Nat.rec (motive := fun bound => Iff (Eq (powerCheckBelow m a b bound) Bool.true)
      (∀ r, Nat.lt r bound → Eq (powRemainder m r a) (powRemainder m r b)))
    (Iff.intro (fun _ r h => False.elim (Nat.not_succ_le_zero r h)) (fun _ => rfl))
    (fun n ih => natEq_cases (powRemainder m n a) (powRemainder m n b)
      (fun t => Iff (Eq (Bool.rec Bool.false (powerCheckBelow m a b n) t) Bool.true)
        (∀ r, Nat.lt r n.succ → Eq (powRemainder m r a) (powRemainder m r b)))
      (fun same => Iff.intro
        (fun h r hr => (le_or_lt n r).elim
          (fun hn => Eq.subst (motive := fun r => Eq (powRemainder m r a) (powRemainder m r b))
            (Nat.le_antisymm hn (Nat.le_of_succ_le_succ hr)) same)
          (fun hn => ih.mp h r hn))
        (fun h => ih.mpr (fun r hr => h r (Nat.le.step hr))))
      (fun different => Iff.intro (fun h => False.elim (false_ne_true h))
        (fun h => False.elim (different (h n (Nat.le_refl n.succ)))))) bound

/-- For a positive modulus, two powers of every integer agree exactly when the finite
residue check succeeds. -/
theorem powerCongruence_iff_check (m a b : Nat) (hm : Nat.lt Nat.zero m) :
    Iff (PowerCongruence m a b) (Eq (powerCheck m a b) Bool.true) :=
  have criterion := powerCongruence_iff_remainders m a b hm
  have check := powerCheckBelow_iff m a b m
  Iff.intro
    (fun h => check.mpr (fun r hr => (powRemainder_eq m r a hm).trans
      ((criterion.mp h r hr).trans (powRemainder_eq m r b hm).symm)))
    (fun h => criterion.mpr (fun r hr => (powRemainder_eq m r a hm).symm.trans
      ((check.mp h r hr).trans (powRemainder_eq m r b hm))))

/-- The modulus must be positive in the residue check: modulus zero has no residues to
compare, while the first and the zeroth power of zero differ. -/
theorem powerCheck_zero_modulus :
    And (Eq (powerCheck Nat.zero Nat.one Nat.zero) Bool.true)
      (Not (PowerCongruence Nat.zero Nat.one Nat.zero)) :=
  And.intro rfl (fun h => (h Int.zero).elim (fun k hk =>
    Int.negSucc_ne_zero Nat.zero (hk.trans (Int.zero_mul k))))

/-! ## Divisors and coprime products of moduli -/

/-- Every divisor of a modulus that works also works. -/
theorem powerCongruence_of_dvd {d m a b : Nat} (hd : Dvd d m) (h : PowerCongruence m a b) :
    PowerCongruence d a b :=
  fun n => hd.elim (fun k hk =>
    intDvd_trans (Exists.intro (Int.ofNat k) (congrArg Int.ofNat hk)) (h n))

private theorem intDvd_mul_of_coprime {m k : Nat} (hg : Eq (gcd m k) Nat.one) {x : Int}
    (hm : IntDvd (Int.ofNat m) x) (hk : IntDvd (Int.ofNat k) x) :
    IntDvd (Int.ofNat (m.mul k)) x :=
  hm.elim (fun s hs => hk.elim (fun t ht =>
    let M := Int.ofNat m
    let K := Int.ofNat k
    let u := (extendedGcd m k).leftCoeff
    let v := (extendedGcd m k).rightCoeff
    have linear : Eq Int.one ((M.mul u).add (K.mul v)) :=
      ((bezout_coefficients m k).trans (congrArg Int.ofNat hg)).symm
    have first : Eq ((M.mul u).mul x) ((M.mul K).mul (u.mul t)) :=
      (congrArg (M.mul u).mul ht).trans (Int.mul_mul_mul_comm M u K t)
    have second : Eq ((K.mul v).mul x) ((M.mul K).mul (v.mul s)) :=
      (congrArg (K.mul v).mul hs).trans ((Int.mul_mul_mul_comm K v M s).trans
        (congrArg (fun z : Int => z.mul (v.mul s)) (Int.mul_comm K M)))
    Exists.intro ((u.mul t).add (v.mul s))
      ((Int.one_mul x).symm.trans ((congrArg (fun z : Int => z.mul x) linear).trans
        ((Int.add_mul (M.mul u) (K.mul v) x).trans ((Eq.map₂ Int.add first second).trans
          (Int.mul_add (M.mul K) (u.mul t) (v.mul s)).symm))))))

/-- A product of coprime moduli works exactly when both factors work. -/
theorem powerCongruence_mul_iff {m k : Nat} (hg : Eq (gcd m k) Nat.one) (a b : Nat) :
    Iff (PowerCongruence (m.mul k) a b)
      (And (PowerCongruence m a b) (PowerCongruence k a b)) :=
  Iff.intro
    (fun h => And.intro (powerCongruence_of_dvd (Exists.intro k rfl) h)
      (powerCongruence_of_dvd (Exists.intro m (Nat.mul_comm m k)) h))
    (fun h n => intDvd_mul_of_coprime hg (h.left n) (h.right n))

/-! ## The exponent thirteen -/

namespace PowerThirteen

def two : Nat := Nat.one.succ
def three : Nat := two.succ
def five : Nat := three.succ.succ
def seven : Nat := five.succ.succ
def thirteen : Nat := seven.succ.succ.succ.succ.succ.succ

/-- The number 2730, kept as the product 2 * 3 * 5 * 7 * 13. -/
def modulus : Nat := (((two.mul three).mul five).mul seven).mul thirteen

private theorem square_succ (x : Nat) :
    Eq (x.succ.mul x.succ) ((x.mul x.succ.succ).add Nat.one) :=
  (Nat.succ_mul x x.succ).trans ((Nat.add_succ (x.mul x.succ) x).trans
    (congrArg Nat.succ (Nat.mul_succ x x.succ).symm))

private theorem pow_thirteen_expand {b x : Nat} (h : Eq (Nat.pow b seven.pred) x.succ) :
    Eq (Nat.pow b thirteen) (((x.mul x.succ.succ).mul b).add b) :=
  have twelfth : Eq (Nat.pow b thirteen.pred) ((x.mul x.succ.succ).add Nat.one) :=
    (Nat.pow_add b seven.pred seven.pred).trans
      ((congrArg (fun t : Nat => t.mul t) h).trans (square_succ x))
  (Nat.pow_succ (n := b) (m := thirteen.pred)).trans
    ((congrArg (fun t : Nat => t.mul b) twelfth).trans
      ((Nat.add_mul (x.mul x.succ.succ) Nat.one b).trans
        (congrArg (Nat.add ((x.mul x.succ.succ).mul b)) (Nat.one_mul b))))

private def n14 : Nat := two.mul seven
private def n15 : Nat := three.mul five
private def n42 : Nat := (two.mul three).mul seven
private def n63 : Nat := (three.mul three).mul seven
private def n65 : Nat := five.mul thirteen
private def n182 : Nat := n14.mul thirteen
private def n146 : Nat := (n14.succ.mul five.succ.succ.succ.succ).add n15.pred.pred.pred.pred
private def n728 : Nat := two.succ.succ.mul n182
private def n195 : Nat := n15.mul thirteen
private def n584 : Nat := two.succ.succ.mul n146

private theorem modulus_eq_42_mul_65 : Eq modulus (n42.mul n65) :=
  (congrArg (fun t : Nat => t.mul thirteen)
    (Nat.mul_right_comm (two.mul three) five seven)).trans (Nat.mul_assoc n42 five thirteen)

private theorem modulus_eq_182_mul_15 : Eq modulus (n182.mul n15) :=
  have reorder : Eq (((two.mul three).mul five).mul seven) (n14.mul n15) := rfl
  (congrArg (fun t : Nat => t.mul thirteen) reorder).trans (Nat.mul_right_comm n14 n15 thirteen)

/-- The difference between the thirteenth and the first power of two is three times 2730. -/
private theorem two_pow_thirteen : Eq (Nat.pow two thirteen) ((three.mul modulus).add two) :=
  have small : Eq (n63.mul two) (three.mul n42) := rfl
  have factor : Eq ((n63.mul n65).mul two) (three.mul modulus) :=
    (Nat.mul_right_comm n63 n65 two).trans ((congrArg (fun t : Nat => t.mul n65) small).trans
      ((Nat.mul_assoc three n42 n65).trans (congrArg three.mul modulus_eq_42_mul_65.symm)))
  have sixth : Eq (Nat.pow two seven.pred) n63.succ := rfl
  (pow_thirteen_expand sixth).trans (congrArg (fun t : Nat => t.add two) factor)

private theorem mul_mul_mul_comm (a b c d : Nat) :
    Eq ((a.mul b).mul (c.mul d)) ((a.mul c).mul (b.mul d)) :=
  (Nat.mul_assoc (a.mul b) c d).symm.trans
    ((congrArg (fun t : Nat => t.mul d) (Nat.mul_right_comm a b c)).trans
      (Nat.mul_assoc (a.mul c) b d))

/-- The difference between the thirteenth and the first power of three is 584 times 2730. -/
private theorem three_pow_thirteen :
    Eq (Nat.pow three thirteen) ((n584.mul modulus).add three) :=
  have sixth : Eq (Nat.pow three seven.pred) n728.succ := rfl
  have next : Eq n728.succ.succ (n146.mul five) := rfl
  have swap : Eq (n728.mul n728.succ.succ) (n584.mul (n182.mul five)) :=
    (congrArg n728.mul next).trans (mul_mul_mul_comm two.succ.succ n182 n146 five)
  have factor : Eq ((n728.mul n728.succ.succ).mul three) (n584.mul modulus) :=
    (congrArg (fun t : Nat => t.mul three) swap).trans
      ((Nat.mul_assoc n584 (n182.mul five) three).trans (congrArg n584.mul
        ((Nat.mul_assoc n182 five three).trans modulus_eq_182_mul_15.symm)))
  (pow_thirteen_expand sixth).trans (congrArg (fun t : Nat => t.add three) factor)

private theorem modulus_pos : Nat.lt Nat.zero modulus :=
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  mul_pos (mul_pos (mul_pos (mul_pos (pos _) (pos _)) (pos _)) (pos _)) (pos _)

set_option maxRecDepth 4000 in
private theorem modulus_works : PowerCongruence modulus thirteen Nat.one :=
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  have works2 := (powerCongruence_iff_check two thirteen Nat.one (pos _)).mpr rfl
  have works3 := (powerCongruence_iff_check three thirteen Nat.one (pos _)).mpr rfl
  have works5 := (powerCongruence_iff_check five thirteen Nat.one (pos _)).mpr rfl
  have works7 := (powerCongruence_iff_check seven thirteen Nat.one (pos _)).mpr rfl
  have works13 := (powerCongruence_iff_check thirteen thirteen Nat.one (pos _)).mpr rfl
  have works6 := (powerCongruence_mul_iff (m := two) (k := three) rfl thirteen Nat.one).mpr
    (And.intro works2 works3)
  have works30 := (powerCongruence_mul_iff (m := two.mul three) (k := five) rfl
    thirteen Nat.one).mpr (And.intro works6 works5)
  have works210 := (powerCongruence_mul_iff (m := (two.mul three).mul five) (k := seven) rfl
    thirteen Nat.one).mpr (And.intro works30 works7)
  (powerCongruence_mul_iff (m := ((two.mul three).mul five).mul seven) (k := thirteen) rfl
    thirteen Nat.one).mpr (And.intro works210 works13)

/-- For every integer `n`, the number 2730 divides `n ^ 13 - n`. -/
theorem pow_thirteen_congr (n : Int) :
    IntDvd (Int.ofNat modulus) ((intPow n thirteen).sub n) :=
  Eq.subst (motive := fun t => IntDvd (Int.ofNat modulus) ((intPow n thirteen).sub t))
    (intPow_one n) (modulus_works n)

/-- Coprimality is needed to multiply moduli: two divides `n ^ 13 - n` for every integer `n`,
but four does not. -/
theorem four_not_pow_thirteen_congr :
    And (PowerCongruence two thirteen Nat.one)
      (Not (PowerCongruence (two.mul two) thirteen Nat.one)) :=
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  And.intro ((powerCongruence_iff_check two thirteen Nat.one (pos _)).mpr rfl)
    (fun h => false_ne_true
      ((powerCongruence_iff_check (two.mul two) thirteen Nat.one (pos _)).mp h))

private theorem dvd_of_intDvd {g z : Nat} (h : IntDvd (Int.ofNat g) (Int.ofNat z)) : Dvd g z :=
  h.elim (fun k hk => Exists.intro k.natAbs
    ((congrArg Int.natAbs hk).trans (Int.natAbs_mul (Int.ofNat g) k)))

private theorem dvd_of_value {g b z : Nat} (e : Eq (Nat.pow b thirteen) (z.add b))
    (h : IntDvd (Int.ofNat g) ((intPow (Int.ofNat b) thirteen).sub (Int.ofNat b))) : Dvd g z :=
  dvd_of_intDvd (Eq.subst (motive := IntDvd (Int.ofNat g))
    ((congrArg (fun t : Int => t.sub (Int.ofNat b))
      ((intPow_ofNat b thirteen).trans (congrArg Int.ofNat e))).trans
        (add_sub_cancel (Int.ofNat z) (Int.ofNat b))) h)

/-- A natural number that divides both `2 ^ 13 - 2` and `3 ^ 13 - 3` divides 2730. -/
theorem dvd_modulus_of_two_values {g : Nat}
    (h2 : IntDvd (Int.ofNat g)
      ((intPow (Int.ofNat two) thirteen).sub (Int.ofNat two)))
    (h3 : IntDvd (Int.ofNat g)
      ((intPow (Int.ofNat three) thirteen).sub (Int.ofNat three))) : Dvd g modulus :=
  (dvd_of_value two_pow_thirteen h2).elim (fun s hs =>
    (dvd_of_value three_pow_thirteen h3).elim (fun t ht =>
      have unit : Eq (n195.mul three) (n584.add Nat.one) := rfl
      have large : Eq (n195.mul (three.mul modulus)) ((n584.mul modulus).add modulus) :=
        (Nat.mul_assoc n195 three modulus).symm.trans
          ((congrArg (fun t : Nat => t.mul modulus) unit).trans
            ((Nat.add_mul n584 Nat.one modulus).trans
              (congrArg (Nat.add (n584.mul modulus)) (Nat.one_mul modulus))))
      have base : IntDvd (Int.ofNat g) (Int.ofNat (three.mul modulus)) :=
        Exists.intro (Int.ofNat s) (congrArg Int.ofNat hs)
      have first : IntDvd (Int.ofNat g) (Int.ofNat ((n584.mul modulus).add modulus)) :=
        Eq.subst (motive := fun z => IntDvd (Int.ofNat g) (Int.ofNat z)) large
          (intDvd_mul_left (x := Int.ofNat (three.mul modulus)) base (Int.ofNat n195))
      have second : IntDvd (Int.ofNat g) (Int.ofNat (n584.mul modulus)) :=
        Exists.intro (Int.ofNat t) (congrArg Int.ofNat ht)
      have order : Eq ((n584.mul modulus).add modulus) (modulus.add (n584.mul modulus)) :=
        Nat.add_comm _ _
      dvd_of_intDvd (Eq.subst (motive := IntDvd (Int.ofNat g))
        ((congrArg (fun z : Nat => (Int.ofNat z).sub (Int.ofNat (n584.mul modulus))) order).trans
          (add_sub_cancel (Int.ofNat modulus) (Int.ofNat (n584.mul modulus))))
        (intDvd_sub first second))))

/-- A natural number divides `n ^ 13 - n` for every integer `n` exactly when it divides 2730. -/
theorem pow_thirteen_modulus_iff (g : Nat) :
    Iff (∀ n : Int, IntDvd (Int.ofNat g) ((intPow n thirteen).sub n)) (Dvd g modulus) :=
  Iff.intro (fun h => dvd_modulus_of_two_values (h (Int.ofNat two)) (h (Int.ofNat three)))
    (fun hd n => hd.elim (fun k hk =>
      intDvd_trans (Exists.intro (Int.ofNat k) (congrArg Int.ofNat hk)) (pow_thirteen_congr n)))

/-- The number 2730 is the largest natural number dividing `n ^ 13 - n` for every integer `n`. -/
theorem pow_thirteen_modulus_max :
    And (∀ n : Int, IntDvd (Int.ofNat modulus) ((intPow n thirteen).sub n))
      (∀ g : Nat, (∀ n : Int, IntDvd (Int.ofNat g) ((intPow n thirteen).sub n)) →
        Nat.le g modulus) :=
  And.intro pow_thirteen_congr
    (fun g h => le_of_dvd_of_pos ((pow_thirteen_modulus_iff g).mp h) modulus_pos)

end PowerThirteen
end Omega.Arithmetic
