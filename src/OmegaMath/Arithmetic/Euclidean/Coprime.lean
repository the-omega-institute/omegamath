/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.Nat.Gcd
public import OmegaMath.Arithmetic.Euclidean.GCD

/-!
Omega original.

Divisibility rules, the algebra of the greatest common divisor, and coprime numbers.
Two numbers are coprime when their greatest common divisor is one.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-! ### Divisibility -/

/-- Every natural number is zero or positive. -/
theorem eq_zero_or_pos (n : Nat) : Or (Eq n Nat.zero) (Nat.lt Nat.zero n) :=
  (le_or_lt n Nat.zero).elim (fun h => Or.inl (Nat.le_antisymm h (Nat.zero_le n))) Or.inr

/-- One divides every natural number. -/
theorem one_dvd (a : Nat) : Dvd Nat.one a := Exists.intro a (Nat.one_mul a).symm

/-- A number divides each of its multiples, written with the number on the left. -/
theorem dvd_mul_right (a k : Nat) : Dvd a (a.mul k) := Exists.intro k rfl

/-- A number divides each of its multiples, written with the number on the right. -/
theorem dvd_mul_left (a k : Nat) : Dvd a (k.mul a) := Exists.intro k (Nat.mul_comm k a)

/-- Only zero is a multiple of zero. -/
theorem eq_zero_of_zero_dvd {a : Nat} (h : Dvd Nat.zero a) : Eq a Nat.zero :=
  h.elim (fun k hk => hk.trans (Nat.zero_mul k))

/-- Every divisor of a positive number is positive. -/
theorem pos_of_dvd_of_pos {d a : Nat} (h : Dvd d a) (ha : Nat.lt Nat.zero a) :
    Nat.lt Nat.zero d :=
  (eq_zero_or_pos d).elim
    (fun hd => False.elim (ne_of_lt ha
      (eq_zero_of_zero_dvd (Eq.subst (motive := fun x => Dvd x a) hd h)).symm))
    (fun hd => hd)

/-- Two numbers that divide each other are equal. -/
theorem dvd_antisymm {a b : Nat} (hab : Dvd a b) (hba : Dvd b a) : Eq a b :=
  (eq_zero_or_pos a).elim
    (fun ha => ha.trans
      (eq_zero_of_zero_dvd (Eq.subst (motive := fun x => Dvd x b) ha hab)).symm)
    (fun ha => Nat.le_antisymm (le_of_dvd_of_pos hab (pos_of_dvd_of_pos hba ha))
      (le_of_dvd_of_pos hba ha))

/-- A common divisor of two numbers divides their sum. -/
theorem dvd_add {d a b : Nat} (ha : Dvd d a) (hb : Dvd d b) : Dvd d (a.add b) :=
  ha.elim (fun x hx => hb.elim (fun y hy =>
    Exists.intro (x.add y) ((Eq.map₂ Nat.add hx hy).trans (Nat.mul_add d x y).symm)))

/-- A common divisor of `a` and `b` divides every integer combination of them that
is a natural number. -/
theorem dvd_of_combination {d a b n : Nat} {x y : Int} (ha : Dvd d a) (hb : Dvd d b)
    (h : Eq (((Int.ofNat a).mul x).add ((Int.ofNat b).mul y)) (Int.ofNat n)) : Dvd d n :=
  ha.elim (fun u hu => hb.elim (fun v hv =>
    let D := Int.ofNat d
    let U := Int.ofNat u
    let V := Int.ofNat v
    have left : Eq ((Int.ofNat a).mul x) (D.mul (U.mul x)) :=
      (congrArg (fun t => (Int.ofNat t).mul x) hu).trans (Int.mul_assoc D U x)
    have right : Eq ((Int.ofNat b).mul y) (D.mul (V.mul y)) :=
      (congrArg (fun t => (Int.ofNat t).mul y) hv).trans (Int.mul_assoc D V y)
    let z := (U.mul x).add (V.mul y)
    have factor : Eq (Int.ofNat n) (D.mul z) :=
      h.symm.trans ((Eq.map₂ Int.add left right).trans (Int.mul_add D (U.mul x) (V.mul y)).symm)
    Exists.intro z.natAbs ((congrArg Int.natAbs factor).trans (Int.natAbs_mul D z))))

/-- A number that divides a sum and its first term divides the second term. -/
theorem dvd_of_dvd_add_right {d a b : Nat} (ha : Dvd d a) (h : Dvd d (a.add b)) : Dvd d b :=
  h.elim (fun x hx => ha.elim (fun y hy =>
    have difference : Eq (Int.ofNat b) ((Int.ofNat d).mul (Int.subNatNat x y)) :=
      (@Int.subNatNat_add_left a b).symm.trans
        ((Eq.map₂ Int.subNatNat hx hy).trans (Int.ofNat_mul_subNatNat d x y).symm)
    Exists.intro (Int.subNatNat x y).natAbs
      ((congrArg Int.natAbs difference).trans (Int.natAbs_mul _ _))))

/-- Divisibilities multiply. -/
theorem mul_dvd_mul {a b c d : Nat} (h : Dvd a b) (g : Dvd c d) :
    Dvd (a.mul c) (b.mul d) :=
  h.elim (fun x hx => g.elim (fun y hy => Exists.intro (x.mul y)
    ((Eq.map₂ Nat.mul hx hy).trans
      ((Nat.mul_assoc a x (c.mul y)).trans
        ((congrArg a.mul (Nat.mul_left_comm x c y)).trans
          (Nat.mul_assoc a c (x.mul y)).symm)))))

/-- A positive common factor on the left can be cancelled from an equation. -/
theorem mul_left_cancel {c a b : Nat} (hc : Nat.lt Nat.zero c)
    (h : Eq (c.mul a) (c.mul b)) : Eq a b :=
  Nat.eq_of_mul_eq_mul_left hc h

/-- A positive common factor on the right can be cancelled from an equation. -/
theorem mul_right_cancel {c a b : Nat} (hc : Nat.lt Nat.zero c)
    (h : Eq (a.mul c) (b.mul c)) : Eq a b :=
  mul_left_cancel hc ((Nat.mul_comm c a).trans (h.trans (Nat.mul_comm b c)))

/-- For positive `c`, `c·a` divides `c·b` exactly when `a` divides `b`. -/
theorem mul_dvd_mul_left_iff {c a b : Nat} (hc : Nat.lt Nat.zero c) :
    Iff (Dvd (c.mul a) (c.mul b)) (Dvd a b) :=
  Iff.intro
    (fun h => h.elim (fun k hk => Exists.intro k
      (mul_left_cancel hc (hk.trans (Nat.mul_assoc c a k)))))
    (fun h => mul_dvd_mul (dvd_refl c) h)

/-! ### The greatest common divisor -/

/-- A number divides the greatest common divisor exactly when it divides both numbers. -/
theorem dvd_gcd_iff (d a b : Nat) : Iff (Dvd d (gcd a b)) (And (Dvd d a) (Dvd d b)) :=
  Iff.intro
    (fun h => And.intro (dvd_trans h (gcd_dvd_left a b)) (dvd_trans h (gcd_dvd_right a b)))
    (fun h => dvd_gcd h.left h.right)

/-- A common divisor that every common divisor divides is the greatest common divisor. -/
theorem gcd_unique {a b g : Nat} (ha : Dvd g a) (hb : Dvd g b)
    (greatest : ∀ d, Dvd d a → Dvd d b → Dvd d g) : Eq (gcd a b) g :=
  dvd_antisymm (greatest _ (gcd_dvd_left a b) (gcd_dvd_right a b)) (dvd_gcd ha hb)

/-- The greatest common divisor does not depend on the order of the two numbers. -/
theorem gcd_comm (a b : Nat) : Eq (gcd a b) (gcd b a) :=
  gcd_unique (gcd_dvd_right b a) (gcd_dvd_left b a) (fun _ ha hb => dvd_gcd hb ha)

/-- The greatest common divisor of three numbers does not depend on the grouping. -/
theorem gcd_assoc (a b c : Nat) : Eq (gcd (gcd a b) c) (gcd a (gcd b c)) :=
  let g := gcd a (gcd b c)
  have gb : Dvd g (gcd b c) := gcd_dvd_right a (gcd b c)
  gcd_unique (dvd_gcd (gcd_dvd_left a (gcd b c)) (dvd_trans gb (gcd_dvd_left b c)))
    (dvd_trans gb (gcd_dvd_right b c))
    (fun _ hab hc =>
      let h := (dvd_gcd_iff _ a b).mp hab
      dvd_gcd h.left (dvd_gcd h.right hc))

/-- A number has greatest common divisor equal to itself exactly with its multiples. -/
theorem gcd_eq_left_iff_dvd (a b : Nat) : Iff (Eq (gcd a b) a) (Dvd a b) :=
  Iff.intro (fun h => Eq.subst (motive := fun x => Dvd x b) h (gcd_dvd_right a b))
    (fun h => gcd_unique (dvd_refl a) h (fun _ ha _ => ha))

/-- The greatest common divisor of a number with itself is that number. -/
theorem gcd_self (a : Nat) : Eq (gcd a a) a := (gcd_eq_left_iff_dvd a a).mpr (dvd_refl a)

/-- The greatest common divisor with zero is the other number. -/
theorem gcd_zero_right (a : Nat) : Eq (gcd a Nat.zero) a :=
  (gcd_eq_left_iff_dvd a Nat.zero).mpr (dvd_zero a)

/-- The greatest common divisor of zero with a number is that number. -/
theorem gcd_zero_left (a : Nat) : Eq (gcd Nat.zero a) a :=
  (gcd_comm Nat.zero a).trans (gcd_zero_right a)

/-- One is coprime to every number. -/
theorem gcd_one_left (a : Nat) : Eq (gcd Nat.one a) Nat.one :=
  (gcd_eq_left_iff_dvd Nat.one a).mpr (one_dvd a)

/-- Every number is coprime to one. -/
theorem gcd_one_right (a : Nat) : Eq (gcd a Nat.one) Nat.one :=
  (gcd_comm a Nat.one).trans (gcd_one_left a)

/-- The greatest common divisor is zero exactly when both numbers are zero. -/
theorem gcd_eq_zero_iff (a b : Nat) :
    Iff (Eq (gcd a b) Nat.zero) (And (Eq a Nat.zero) (Eq b Nat.zero)) :=
  Iff.intro
    (fun h =>
      And.intro (eq_zero_of_zero_dvd (Eq.subst (motive := fun x => Dvd x a) h (gcd_dvd_left a b)))
        (eq_zero_of_zero_dvd (Eq.subst (motive := fun x => Dvd x b) h (gcd_dvd_right a b))))
    (fun h => (Eq.map₂ gcd h.left h.right).trans (gcd_self Nat.zero))

/-- The greatest common divisor is positive exactly when one of the numbers is positive. -/
theorem gcd_pos_iff (a b : Nat) :
    Iff (Nat.lt Nat.zero (gcd a b)) (Or (Nat.lt Nat.zero a) (Nat.lt Nat.zero b)) :=
  Iff.intro
    (fun h => (eq_zero_or_pos a).elim
      (fun ha => (eq_zero_or_pos b).elim
        (fun hb => False.elim (ne_of_lt h ((gcd_eq_zero_iff a b).mpr (And.intro ha hb)).symm))
        Or.inr)
      Or.inl)
    (fun h => h.elim (pos_of_dvd_of_pos (gcd_dvd_left a b))
      (pos_of_dvd_of_pos (gcd_dvd_right a b)))

/-- A common left factor comes out of the greatest common divisor. -/
theorem gcd_mul_left (c a b : Nat) : Eq (gcd (c.mul a) (c.mul b)) (c.mul (gcd a b)) :=
  gcd_unique (mul_dvd_mul (dvd_refl c) (gcd_dvd_left a b))
    (mul_dvd_mul (dvd_refl c) (gcd_dvd_right a b))
    (fun d ha hb =>
      (eq_zero_or_pos c).elim
        (fun hc => Eq.subst (motive := Dvd d)
          ((congrArg (fun t : Nat => t.mul (gcd a b)) hc).trans (Nat.zero_mul (gcd a b))).symm
          (dvd_zero d))
        (fun hc =>
          have whole : Dvd (gcd (c.mul a) (c.mul b)) (c.mul (gcd a b)) :=
            (dvd_gcd (dvd_mul_right c a) (dvd_mul_right c b)).elim (fun k hk =>
              have hka : Dvd k a := (mul_dvd_mul_left_iff hc).mp
                (Eq.subst (motive := fun x => Dvd x (c.mul a)) hk (gcd_dvd_left _ _))
              have hkb : Dvd k b := (mul_dvd_mul_left_iff hc).mp
                (Eq.subst (motive := fun x => Dvd x (c.mul b)) hk (gcd_dvd_right _ _))
              Eq.subst (motive := fun x => Dvd x (c.mul (gcd a b))) hk.symm
                (mul_dvd_mul (dvd_refl c) (dvd_gcd hka hkb)))
          dvd_trans (dvd_gcd ha hb) whole))

/-- A common right factor comes out of the greatest common divisor. -/
theorem gcd_mul_right (a b c : Nat) : Eq (gcd (a.mul c) (b.mul c)) ((gcd a b).mul c) :=
  (Eq.map₂ gcd (Nat.mul_comm a c) (Nat.mul_comm b c)).trans
    ((gcd_mul_left c a b).trans (Nat.mul_comm c (gcd a b)))

/-- The Euclidean step: adding a multiple of `a` to `b` keeps the greatest common divisor
with `a`. -/
theorem gcd_mul_add_right (a k b : Nat) : Eq (gcd a ((a.mul k).add b)) (gcd a b) :=
  gcd_unique (gcd_dvd_left a b)
    (dvd_add (dvd_trans (gcd_dvd_left a b) (dvd_mul_right a k)) (gcd_dvd_right a b))
    (fun _ ha h => dvd_gcd ha (dvd_of_dvd_add_right (dvd_trans ha (dvd_mul_right a k)) h))

/-- The Euclidean step with the multiple of `a` added on the right. -/
theorem gcd_add_mul_right (a b k : Nat) : Eq (gcd a (b.add (a.mul k))) (gcd a b) :=
  (congrArg (gcd a) (Nat.add_comm b (a.mul k))).trans (gcd_mul_add_right a k b)

/-- The Euclidean step in the first argument. -/
theorem gcd_mul_add_left (a k b : Nat) : Eq (gcd ((a.mul k).add b) a) (gcd b a) :=
  (gcd_comm ((a.mul k).add b) a).trans ((gcd_mul_add_right a k b).trans (gcd_comm a b))

/-- The Euclidean step in the first argument, with the multiple of `a` added on the right. -/
theorem gcd_add_mul_left (a b k : Nat) : Eq (gcd (b.add (a.mul k)) a) (gcd b a) :=
  (gcd_comm (b.add (a.mul k)) a).trans ((gcd_add_mul_right a b k).trans (gcd_comm a b))

/-- The library's greatest common divisor agrees with the one of the Lean core library. -/
theorem gcd_eq_natGcd (a b : Nat) : Eq (gcd a b) (Nat.gcd a b) :=
  gcd_unique (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    (fun _ ha hb => Nat.dvd_gcd ha hb)

/-! ### Coprime numbers -/

/-- Two numbers are coprime exactly when one is their only common divisor. -/
theorem gcd_eq_one_iff (a b : Nat) :
    Iff (Eq (gcd a b) Nat.one) (∀ d, Dvd d a → Dvd d b → Eq d Nat.one) :=
  Iff.intro
    (fun h _ ha hb => dvd_one (Eq.subst (motive := Dvd _) h (dvd_gcd ha hb)))
    (fun h => h _ (gcd_dvd_left a b) (gcd_dvd_right a b))

/-- Two numbers are coprime exactly when one is an integer combination of them. -/
theorem gcd_eq_one_iff_bezout (a b : Nat) :
    Iff (Eq (gcd a b) Nat.one) (Exists (fun x : Int => Exists (fun y : Int =>
      Eq (((Int.ofNat a).mul x).add ((Int.ofNat b).mul y)) Int.one))) :=
  Iff.intro
    (fun h => (bezout_identity a b).elim (fun x hx => hx.elim (fun y hy =>
      Exists.intro x (Exists.intro y (hy.trans (congrArg Int.ofNat h))))))
    (fun h => h.elim (fun _ hx => hx.elim (fun _ hy =>
      dvd_one (dvd_of_combination (gcd_dvd_left a b) (gcd_dvd_right a b) hy))))

/-- Divisors of coprime numbers are coprime. -/
theorem gcd_eq_one_of_dvd {a b c d : Nat} (h : Eq (gcd a b) Nat.one) (hc : Dvd c a)
    (hd : Dvd d b) : Eq (gcd c d) Nat.one :=
  (gcd_eq_one_iff a b).mp h _ (dvd_trans (gcd_dvd_left c d) hc) (dvd_trans (gcd_dvd_right c d) hd)

/-- A number coprime to `a` divides `a·b` exactly when it divides `b`. -/
theorem dvd_mul_left_iff_of_gcd_eq_one {d a : Nat} (h : Eq (gcd d a) Nat.one) (b : Nat) :
    Iff (Dvd d (a.mul b)) (Dvd d b) :=
  Iff.intro (dvd_of_dvd_mul_of_gcd_eq_one h) (fun hb => dvd_trans hb (dvd_mul_left b a))

/-- A factor coprime to `a` can be dropped from the second argument of `gcd a (b·c)`. -/
theorem gcd_mul_eq_of_gcd_eq_one_left {a b : Nat} (h : Eq (gcd a b) Nat.one) (c : Nat) :
    Eq (gcd a (b.mul c)) (gcd a c) :=
  gcd_unique (gcd_dvd_left a c) (dvd_trans (gcd_dvd_right a c) (dvd_mul_left c b))
    (fun _ ha hbc => dvd_gcd ha
      (dvd_of_dvd_mul_of_gcd_eq_one (gcd_eq_one_of_dvd h ha (dvd_refl b)) hbc))

/-- A right factor coprime to `a` can be dropped from the second argument of `gcd a (b·c)`. -/
theorem gcd_mul_eq_of_gcd_eq_one_right {a c : Nat} (h : Eq (gcd a c) Nat.one) (b : Nat) :
    Eq (gcd a (b.mul c)) (gcd a b) :=
  (congrArg (gcd a) (Nat.mul_comm b c)).trans (gcd_mul_eq_of_gcd_eq_one_left h b)

/-- A number is coprime to a product exactly when it is coprime to both factors. -/
theorem gcd_mul_eq_one_iff (a b c : Nat) :
    Iff (Eq (gcd a (b.mul c)) Nat.one)
      (And (Eq (gcd a b) Nat.one) (Eq (gcd a c) Nat.one)) :=
  Iff.intro
    (fun h => And.intro (gcd_eq_one_of_dvd h (dvd_refl a) (dvd_mul_right b c))
      (gcd_eq_one_of_dvd h (dvd_refl a) (dvd_mul_left c b)))
    (fun h =>
      let d := gcd a (b.mul c)
      have da : Dvd d a := gcd_dvd_left a (b.mul c)
      have dc : Dvd d c := dvd_of_dvd_mul_of_gcd_eq_one
        (gcd_eq_one_of_dvd h.left da (dvd_refl b)) (gcd_dvd_right a (b.mul c))
      (gcd_eq_one_iff a c).mp h.right d da dc)

/-- For coprime `a` and `b`, the product `a·b` divides exactly the common multiples. -/
theorem mul_dvd_iff_of_gcd_eq_one {a b : Nat} (h : Eq (gcd a b) Nat.one) (n : Nat) :
    Iff (Dvd (a.mul b) n) (And (Dvd a n) (Dvd b n)) :=
  Iff.intro
    (fun hn => And.intro (dvd_trans (dvd_mul_right a b) hn) (dvd_trans (dvd_mul_left b a) hn))
    (fun hn => hn.left.elim (fun k hk =>
      have hb : Dvd b k := dvd_of_dvd_mul_of_gcd_eq_one ((gcd_comm b a).trans h)
        (Eq.subst (motive := Dvd b) hk hn.right)
      Eq.subst (motive := Dvd (a.mul b)) hk.symm (mul_dvd_mul (dvd_refl a) hb)))

/-- A number coprime to `b` is coprime to every power of `b`. -/
theorem gcd_pow_eq_one {a b : Nat} (h : Eq (gcd a b) Nat.one) (n : Nat) :
    Eq (gcd a (b.pow n)) Nat.one :=
  Nat.rec (motive := fun n => Eq (gcd a (b.pow n)) Nat.one) (gcd_one_right a)
    (fun n ih => (gcd_mul_eq_one_iff a (b.pow n) b).mpr (And.intro ih h)) n

/-- Powers of coprime numbers are coprime. -/
theorem gcd_pow_pow_eq_one {a b : Nat} (h : Eq (gcd a b) Nat.one) (m n : Nat) :
    Eq (gcd (a.pow m) (b.pow n)) Nat.one :=
  gcd_pow_eq_one ((gcd_comm (a.pow m) b).trans (gcd_pow_eq_one ((gcd_comm b a).trans h) m)) n

namespace NatList

/-- A number is coprime to a finite product exactly when it is coprime to every factor. -/
theorem gcd_prod_eq_one_iff (a : Nat) (s : NatList) :
    Iff (Eq (gcd a s.prod) Nat.one) (∀ m, Mem m s → Eq (gcd a m) Nat.one) :=
  NatList.rec (motive := fun s =>
      Iff (Eq (gcd a s.prod) Nat.one) (∀ m, Mem m s → Eq (gcd a m) Nat.one))
    (Iff.intro (fun _ _ hm => False.elim hm) (fun _ => gcd_one_right a))
    (fun head tail ih =>
      let split := gcd_mul_eq_one_iff a head tail.prod
      Iff.intro
        (fun h m hm => hm.elim
          (fun e => (congrArg (gcd a) e).trans (split.mp h).left)
          (ih.mp (split.mp h).right m))
        (fun h => split.mpr (And.intro (h head (Or.inl rfl))
          (ih.mpr (fun m hm => h m (Or.inr hm)))))) s

/-- Any two entries of the list at different positions are coprime. -/
def PairwiseCoprime (s : NatList) : Prop :=
  NatList.rec True (fun head tail prior =>
    And (∀ m, Mem m tail → Eq (gcd head m) Nat.one) prior) s

end NatList

end Omega.Arithmetic
