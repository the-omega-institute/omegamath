/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.Coprime
public import OmegaMath.Arithmetic.Euclidean.Prime

/-!
Omega original.

Euclid's lemma for products of two numbers, finite products and powers, with the
characterization of primes by this property.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- Every prime is positive. -/
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : Nat.lt Nat.zero p := le_of_lt hp.left

/-- No prime divides one. -/
theorem IsPrime.not_dvd_one {p : Nat} (hp : IsPrime p) : Not (Dvd p Nat.one) :=
  fun h => ne_of_lt hp.left (dvd_one h).symm

/-- A prime and any number are coprime, or the prime divides the number. -/
theorem prime_gcd_eq_one_or_dvd {p : Nat} (hp : IsPrime p) (a : Nat) :
    Or (Eq (gcd p a) Nat.one) (Dvd p a) :=
  (hp.right (gcd p a) (gcd_dvd_left p a)).elim Or.inl
    (fun h => Or.inr ((gcd_eq_left_iff_dvd p a).mp h))

/-- A prime is coprime to a number exactly when it does not divide that number. -/
theorem prime_gcd_eq_one_iff_not_dvd {p : Nat} (hp : IsPrime p) (a : Nat) :
    Iff (Eq (gcd p a) Nat.one) (Not (Dvd p a)) :=
  Iff.intro
    (fun h hd => hp.not_dvd_one (Eq.subst (motive := Dvd p) h (dvd_gcd (dvd_refl p) hd)))
    (fun h => (prime_gcd_eq_one_or_dvd hp a).elim (fun h => h) (fun hd => False.elim (h hd)))

/-- **Euclid's lemma.** A prime that divides a product divides one of the two factors. -/
theorem euclid_prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : Dvd p (a.mul b)) :
    Or (Dvd p a) (Dvd p b) :=
  (prime_gcd_eq_one_or_dvd hp a).elim
    (fun hg => Or.inr (dvd_of_dvd_mul_of_gcd_eq_one hg h)) Or.inl

/-- A prime divides a product exactly when it divides one of the two factors. -/
theorem prime_dvd_mul_iff {p : Nat} (hp : IsPrime p) (a b : Nat) :
    Iff (Dvd p (a.mul b)) (Or (Dvd p a) (Dvd p b)) :=
  Iff.intro (euclid_prime_dvd_mul hp)
    (fun h => h.elim (fun ha => dvd_trans ha (dvd_mul_right a b))
      (fun hb => dvd_trans hb (dvd_mul_left b a)))

/-- A number greater than one is prime exactly when it satisfies Euclid's lemma. -/
theorem isPrime_iff_dvd_mul (p : Nat) :
    Iff (IsPrime p) (And (Nat.lt Nat.one p)
      (∀ a b : Nat, Dvd p (a.mul b) → Or (Dvd p a) (Dvd p b))) :=
  Iff.intro (fun hp => And.intro hp.left (fun _ _ => euclid_prime_dvd_mul hp))
    (fun h => And.intro h.left (fun d hd => hd.elim (fun k hk =>
      have positive : Nat.lt Nat.zero p := le_of_lt h.left
      (h.right d k (Eq.subst (motive := Dvd p) hk (dvd_refl p))).elim
        (fun hpd => Or.inr (dvd_antisymm hd hpd))
        (fun hpk =>
          have hkp : Eq k p :=
            dvd_antisymm (Eq.subst (motive := Dvd k) hk.symm (dvd_mul_left k d)) hpk
          Or.inl (mul_right_cancel positive
            ((congrArg d.mul hkp).symm.trans (hk.symm.trans (Nat.one_mul p).symm)))))))

/-- A prime divides a power with positive exponent exactly when it divides the base. -/
theorem prime_dvd_pow_iff {p : Nat} (hp : IsPrime p) (a n : Nat) :
    Iff (Dvd p (a.pow n)) (And (Dvd p a) (Nat.lt Nat.zero n)) :=
  Iff.intro
    (Nat.rec (motive := fun n => Dvd p (a.pow n) → And (Dvd p a) (Nat.lt Nat.zero n))
      (fun h => False.elim (hp.not_dvd_one h))
      (fun n ih h => And.intro
        ((euclid_prime_dvd_mul (a := a.pow n) (b := a) hp h).elim
          (fun hn => (ih hn).left) (fun ha => ha))
        (Nat.succ_le_succ (Nat.zero_le n))) n)
    (fun h => Nat.rec (motive := fun n => Nat.lt Nat.zero n → Dvd p (a.pow n))
      (fun h => False.elim (lt_irrefl Nat.zero h))
      (fun n _ _ => dvd_trans h.left (dvd_mul_left a (a.pow n))) n h.right)

/-- A prime divides another prime exactly when the two are equal. -/
theorem prime_dvd_prime_iff_eq {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    Iff (Dvd p q) (Eq p q) :=
  Iff.intro
    (fun h => (hq.right p h).elim
      (fun e => False.elim (ne_of_lt hp.left e.symm)) (fun e => e))
    (fun e => Eq.subst (motive := Dvd p) e (dvd_refl p))

/-- Two primes are coprime exactly when they are different. -/
theorem prime_gcd_prime_eq_one_iff_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    Iff (Eq (gcd p q) Nat.one) (Not (Eq p q)) :=
  let coprime := prime_gcd_eq_one_iff_not_dvd hp q
  let equal := prime_dvd_prime_iff_eq hp hq
  Iff.intro (fun h e => coprime.mp h (equal.mpr e))
    (fun h => coprime.mpr (fun hd => h (equal.mp hd)))

/-- Powers of two different primes are coprime. -/
theorem prime_pow_gcd_prime_pow_eq_one {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : Not (Eq p q)) (m n : Nat) : Eq (gcd (p.pow m) (q.pow n)) Nat.one :=
  gcd_pow_pow_eq_one ((prime_gcd_prime_eq_one_iff_ne hp hq).mpr h) m n

namespace NatList

/-- **Euclid's lemma for finite products.** A prime divides the product of a list
exactly when it divides one of the entries. -/
theorem prime_dvd_prod_iff {p : Nat} (hp : IsPrime p) (s : NatList) :
    Iff (Dvd p s.prod) (Exists (fun m => And (Mem m s) (Dvd p m))) :=
  Iff.intro
    (NatList.rec (motive := fun s => Dvd p s.prod → Exists (fun m => And (Mem m s) (Dvd p m)))
      (fun h => False.elim (hp.not_dvd_one h))
      (fun head tail ih h => (euclid_prime_dvd_mul (a := head) (b := tail.prod) hp h).elim
        (fun hd => Exists.intro head (And.intro (Or.inl rfl) hd))
        (fun ht => (ih ht).elim (fun m hm =>
          Exists.intro m (And.intro (Or.inr hm.left) hm.right)))) s)
    (fun h => h.elim (fun _ hm => dvd_trans hm.right (dvd_prod_of_mem hm.left)))

/-- A prime divides a product of primes exactly when it is one of them. -/
theorem prime_dvd_prod_iff_mem {p : Nat} (hp : IsPrime p) (s : NatList)
    (hs : ∀ q, Mem q s → IsPrime q) : Iff (Dvd p s.prod) (Mem p s) :=
  Iff.intro
    (fun h => ((prime_dvd_prod_iff hp s).mp h).elim (fun q hq =>
      Eq.subst (motive := fun x => Mem x s)
        ((prime_dvd_prime_iff_eq hp (hs q hq.left)).mp hq.right).symm hq.left))
    dvd_prod_of_mem

end NatList

end Omega.Arithmetic
