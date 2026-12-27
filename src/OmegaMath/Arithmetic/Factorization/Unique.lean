/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.Permutation

/-!
Omega original.

Unique factorization of natural numbers: every positive number is the product of a finite list
of primes, and two lists of primes with the same product agree up to order.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- Every entry of the list is prime. -/
def NatList.AllPrime (s : NatList) : Prop := ∀ p, NatList.Mem p s → IsPrime p

/-- The entries after the first of a list of primes are primes. -/
theorem NatList.AllPrime.tail {a : Nat} {s : NatList} (h : NatList.AllPrime (NatList.cons a s)) :
    NatList.AllPrime s := fun p m => h p (Or.inr m)

/-- The product of a list of primes is positive. -/
theorem NatList.AllPrime.prod_pos {s : NatList} (h : NatList.AllPrime s) :
    Nat.lt Nat.zero s.prod := NatList.prod_pos (fun p m => (h p m).pos)

/-- **Existence of the prime factorization.** Every positive number is the product of a finite
list of primes; the number one is the empty product. -/
theorem exists_prime_factorization (n : Nat) (hn : Nat.lt Nat.zero n) :
    Exists (fun s : NatList => And (NatList.AllPrime s) (Eq s.prod n)) :=
  strongInduction (P := fun n => Nat.lt Nat.zero n →
      Exists (fun s : NatList => And (NatList.AllPrime s) (Eq s.prod n)))
    (fun n ih hn => (NatList.eq_or_ne n Nat.one).elim
      (fun e => Exists.intro NatList.nil (And.intro (fun _ m => False.elim m) e.symm))
      (fun ne => (exists_prime_dvd n ne).elim (fun p hp => hp.right.elim (fun k hk =>
        have positive : Nat.lt Nat.zero k := pos_of_dvd_of_pos
          (Exists.intro p (hk.trans (Nat.mul_comm p k))) hn
        have smaller : Nat.lt k n := lt_of_lt_of_le
          (Eq.subst (motive := fun x => Nat.lt x (k.add k)) (Nat.add_zero k)
            (add_lt_add_left positive k))
          (Eq.subst (motive := Nat.le (k.add k)) ((Nat.mul_comm k p).trans hk.symm)
            (Eq.subst (motive := fun x => Nat.le (x.add k) (k.mul p)) (Nat.mul_one k)
              (mul_le_mul_left hp.left.left k)))
        (ih k smaller positive).elim (fun s hs => Exists.intro (NatList.cons p s)
          (And.intro
            (fun q m => m.elim (fun e => Eq.subst (motive := IsPrime) e.symm hp.left)
              (hs.left q))
            ((congrArg (Nat.mul p) hs.right).trans hk.symm))))))) n hn

/-- A number is a product of primes exactly when it is positive. -/
theorem exists_prime_factorization_iff (n : Nat) :
    Iff (Exists (fun s : NatList => And (NatList.AllPrime s) (Eq s.prod n)))
      (Nat.lt Nat.zero n) :=
  Iff.intro (fun h => h.elim (fun _ hs =>
      Eq.subst (motive := Nat.lt Nat.zero) hs.right hs.left.prod_pos))
    (exists_prime_factorization n)

/-- **Induction along the prime factorization.** A property of one that passes from every
positive number to its multiple by any prime holds for all positive numbers. -/
theorem prime_mul_induction {P : Nat → Prop} (one : P Nat.one)
    (step : ∀ p n, IsPrime p → Nat.lt Nat.zero n → P n → P (p.mul n)) (n : Nat)
    (hn : Nat.lt Nat.zero n) : P n :=
  (exists_prime_factorization n hn).elim (fun s hs =>
    Eq.subst (motive := P) hs.right
      (NatList.rec (motive := fun s => NatList.AllPrime s → P s.prod) (fun _ => one)
        (fun p _ ih h => step p _ (h p (Or.inl rfl)) h.tail.prod_pos (ih h.tail)) s hs.left))

/-- **Uniqueness of the prime factorization.** Two lists of primes have the same product exactly
when they agree up to order. -/
theorem prime_factorization_unique {s t : NatList} (hs : NatList.AllPrime s)
    (ht : NatList.AllPrime t) : Iff (Eq s.prod t.prod) (NatList.Perm s t) :=
  Iff.intro
    (NatList.rec (motive := fun s => ∀ t, NatList.AllPrime s → NatList.AllPrime t →
        Eq s.prod t.prod → NatList.Perm s t)
      (fun t => NatList.rec (motive := fun t => NatList.AllPrime NatList.nil →
          NatList.AllPrime t → Eq NatList.nil.prod t.prod → NatList.Perm NatList.nil t)
        (fun _ _ _ => NatList.Perm.nil)
        (fun q u _ _ ht h => False.elim ((ht q (Or.inl rfl)).not_dvd_one
          (Exists.intro u.prod h))) t)
      (fun p u ih t hs ht h =>
        have hp : IsPrime p := hs p (Or.inl rfl)
        have found : NatList.Mem p t := (NatList.prime_dvd_prod_iff_mem hp t ht).mp
          (Exists.intro u.prod h.symm)
        (NatList.exists_perm_cons_of_mem found).elim (fun v hv =>
          have hv' : NatList.AllPrime v := fun q m => ht q ((hv.mem_iff q).mpr (Or.inr m))
          have same : Eq u.prod v.prod := mul_left_cancel hp.pos (h.trans hv.prod_eq)
          NatList.Perm.trans (NatList.Perm.cons p (ih v hs.tail hv' same)) hv.symm)) s t hs ht)
    (fun h => h.prod_eq)

/-- **Uniqueness by multiplicities.** Two lists of primes have the same product exactly when
every prime occurs equally often in both. -/
theorem prime_factorization_unique_count {s t : NatList} (hs : NatList.AllPrime s)
    (ht : NatList.AllPrime t) :
    Iff (Eq s.prod t.prod)
      (∀ p, IsPrime p → Eq (NatList.count p s) (NatList.count p t)) :=
  Iff.intro
    (fun h p _ => ((prime_factorization_unique hs ht).mp h).count_eq p)
    (fun h => (prime_factorization_unique hs ht).mpr ((NatList.perm_iff_count_eq s t).mpr
      (fun a => (NatList.mem_or_not_mem a s).elim (fun m => h a (hs a m))
        (fun n => (NatList.mem_or_not_mem a t).elim (fun m => h a (ht a m))
          (fun n' => ((NatList.count_eq_zero_iff a s).mpr n).trans
            ((NatList.count_eq_zero_iff a t).mpr n').symm)))))

/-- **Fundamental theorem of arithmetic.** Every positive number has a prime factorization, and
every other prime factorization of it is a rearrangement. -/
theorem unique_prime_factorization (n : Nat) (hn : Nat.lt Nat.zero n) :
    Exists (fun s : NatList => And (And (NatList.AllPrime s) (Eq s.prod n))
      (∀ t, NatList.AllPrime t → Eq t.prod n → NatList.Perm t s)) :=
  (exists_prime_factorization n hn).elim (fun s hs => Exists.intro s (And.intro hs
    (fun _ ht h => (prime_factorization_unique ht hs.left).mp (h.trans hs.right.symm))))

end Omega.Arithmetic
