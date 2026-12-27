/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.Valuation
public import OmegaMath.Arithmetic.Euclidean.Reduced

/-!
Omega original.

Counting and listing the numbers below a bound that pass a Boolean test, a computed test for
primes, and the lists of all primes below a bound and of all prime divisors of a number.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-! ### Boolean tests -/

/-- A Boolean value is true or false. -/
theorem bool_cases (b : Bool) : Or (Eq b Bool.true) (Eq b Bool.false) :=
  Bool.rec (motive := fun b => Or (Eq b Bool.true) (Eq b Bool.false)) (Or.inr rfl) (Or.inl rfl) b

/-- The two Boolean values differ. -/
theorem bool_false_ne_true : Not (Eq Bool.false Bool.true) :=
  fun h => Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b) h
    True.intro

/-- The comparison of two natural numbers returns true exactly when they are equal. -/
theorem natEq_iff (a b : Nat) : Iff (Eq (natEq a b) Bool.true) (Eq a b) :=
  natEq_cases a b (fun t => Iff (Eq t Bool.true) (Eq a b))
    (fun e => Iff.intro (fun _ => e) (fun _ => rfl))
    (fun ne => Iff.intro (fun h => False.elim (bool_false_ne_true h)) (fun e => False.elim (ne e)))

/-- Both of two tests succeed. -/
def both (a b : Bool) : Bool := Bool.rec Bool.false b a

/-- The conjunction of two tests returns true exactly when both do. -/
theorem both_iff (a b : Bool) :
    Iff (Eq (both a b) Bool.true) (And (Eq a Bool.true) (Eq b Bool.true)) :=
  Bool.rec (motive := fun a => Iff (Eq (both a b) Bool.true)
      (And (Eq a Bool.true) (Eq b Bool.true)))
    (Iff.intro (fun h => False.elim (bool_false_ne_true h)) (fun h => h.left))
    (Iff.intro (fun h => And.intro rfl h) (fun h => h.right)) a

/-- Two tests that return true under the same condition agree. -/
theorem bool_eq_of_iff {a b : Bool} (h : Iff (Eq a Bool.true) (Eq b Bool.true)) : Eq a b :=
  (bool_cases a).elim (fun ha => ha.trans (h.mp ha).symm)
    (fun ha => (bool_cases b).elim
      (fun hb => False.elim (bool_false_ne_true (ha.symm.trans (h.mpr hb))))
      (fun hb => ha.trans hb.symm))

/-- The division test for divisibility. -/
def dvdTest (d n : Nat) : Bool := natEq (divMod n d).remainder Nat.zero

/-- The division test decides divisibility, also by zero. -/
theorem dvdTest_iff (d n : Nat) : Iff (Eq (dvdTest d n) Bool.true) (Dvd d n) :=
  Iff.trans (natEq_iff _ _) ((eq_zero_or_pos d).elim
    (fun e => Eq.subst (motive := fun d => Iff (Eq (divMod n d).remainder Nat.zero) (Dvd d n))
      e.symm (Eq.subst (motive := fun q => Iff (Eq (DivMod.remainder q) Nat.zero) (Dvd Nat.zero n))
        (divMod_eq_div_mod n Nat.zero).symm
        (Eq.subst (motive := fun r => Iff (Eq r Nat.zero) (Dvd Nat.zero n))
          (Nat.mod_zero n).symm
          (Iff.intro (fun h => Eq.subst (motive := Dvd Nat.zero) h.symm (dvd_zero Nat.zero))
            eq_zero_of_zero_dvd))))
    (fun h => Iff.symm (dvd_iff_remainder_zero n d h)))

/-! ### Counting and listing below a bound -/

/-- One if the test succeeds and zero otherwise. -/
def bit (b : Bool) : Nat := Bool.rec Nat.zero Nat.one b

/-- The number of `k < n` that pass the test. -/
def countBelow (test : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec Nat.zero (fun k c => c.add (bit (test k))) n

/-- The list of all `k < n` that pass the test. -/
def listBelow (test : Nat → Bool) (n : Nat) : NatList :=
  Nat.rec NatList.nil (fun k rest => Bool.rec rest (NatList.cons k rest) (test k)) n

/-- The list contains exactly the numbers below the bound that pass the test. -/
theorem mem_listBelow_iff (test : Nat → Bool) (n a : Nat) :
    Iff (NatList.Mem a (listBelow test n)) (And (Nat.lt a n) (Eq (test a) Bool.true)) :=
  Nat.rec (motive := fun n => Iff (NatList.Mem a (listBelow test n))
      (And (Nat.lt a n) (Eq (test a) Bool.true)))
    (Iff.intro (fun h => False.elim h) (fun h => Nat.not_succ_le_zero a h.left))
    (fun k ih =>
      let rest := listBelow test k
      have older (h : Not (Eq a k)) : Iff (NatList.Mem a rest)
          (And (Nat.lt a k.succ) (Eq (test a) Bool.true)) :=
        Iff.intro (fun m => And.intro (Nat.le.step (ih.mp m).left) (ih.mp m).right)
          (fun m => ih.mpr (And.intro
            (lt_of_le_of_ne (Nat.le_of_succ_le_succ m.left) h) m.right))
      (bool_cases (test k)).elim
        (fun t => Eq.subst (motive := fun b => Iff (NatList.Mem a
            (Bool.rec (motive := fun _ => NatList) rest (NatList.cons k rest) b))
            (And (Nat.lt a k.succ) (Eq (test a) Bool.true))) t.symm
          ((NatList.eq_or_ne a k).elim
            (fun e => Iff.intro (fun _ => And.intro
                (Eq.subst (motive := fun x => Nat.lt x k.succ) e.symm (Nat.le_refl _))
                ((congrArg test e).trans t)) (fun _ => Or.inl e))
            (fun ne => Iff.intro
              (fun m => m.elim (fun e => False.elim (ne e)) (older ne).mp)
              (fun m => Or.inr ((older ne).mpr m)))))
        (fun f => Eq.subst (motive := fun b => Iff (NatList.Mem a
            (Bool.rec (motive := fun _ => NatList) rest (NatList.cons k rest) b))
            (And (Nat.lt a k.succ) (Eq (test a) Bool.true))) f.symm
          ((NatList.eq_or_ne a k).elim
            (fun e =>
              have failed : Eq (test a) Bool.false := (congrArg test e).trans f
              Iff.intro
                (fun m => False.elim (bool_false_ne_true (failed.symm.trans (ih.mp m).right)))
                (fun m => False.elim (bool_false_ne_true (failed.symm.trans m.right))))
            older))) n

/-- No number is listed twice. -/
theorem distinct_listBelow (test : Nat → Bool) (n : Nat) :
    NatList.Distinct (listBelow test n) :=
  Nat.rec (motive := fun n => NatList.Distinct (listBelow test n)) True.intro
    (fun k ih => Bool.rec (motive := fun b => NatList.Distinct
        (Bool.rec (motive := fun _ => NatList) (listBelow test k)
          (NatList.cons k (listBelow test k)) b)) ih
      (And.intro (fun m => lt_irrefl k ((mem_listBelow_iff test k k).mp m).left) ih) (test k)) n

/-- Counting the numbers that pass the test gives the length of their list. -/
theorem length_listBelow (test : Nat → Bool) (n : Nat) :
    Eq (listBelow test n).length (countBelow test n) :=
  Nat.rec (motive := fun n => Eq (listBelow test n).length (countBelow test n)) rfl
    (fun k ih => Bool.rec (motive := fun b => Eq
        (Bool.rec (motive := fun _ => NatList) (listBelow test k)
          (NatList.cons k (listBelow test k)) b).length ((countBelow test k).add (bit b)))
      ih (congrArg Nat.succ ih) (test k)) n

/-- The count depends only on the results of the test below the bound. -/
theorem countBelow_congr {f g : Nat → Bool} (n : Nat) (h : ∀ k, Nat.lt k n → Eq (f k) (g k)) :
    Eq (countBelow f n) (countBelow g n) :=
  Nat.rec (motive := fun n => (∀ k, Nat.lt k n → Eq (f k) (g k)) →
      Eq (countBelow f n) (countBelow g n)) (fun _ => rfl)
    (fun n ih h => Eq.map₂ Nat.add (ih (fun k hk => h k (Nat.le.step hk)))
      (congrArg bit (h n (Nat.le_refl _)))) n h

/-- The count below a sum splits into the count below the first summand and the count over the
shifted rest. -/
theorem countBelow_add (f : Nat → Bool) (m n : Nat) :
    Eq (countBelow f (m.add n))
      ((countBelow f m).add (countBelow (fun k => f (m.add k)) n)) :=
  Nat.rec (motive := fun n => Eq (countBelow f (m.add n))
      ((countBelow f m).add (countBelow (fun k => f (m.add k)) n))) rfl
    (fun n ih => (congrArg (fun x : Nat => x.add (bit (f (m.add n)))) ih).trans
      (Nat.add_assoc _ _ _)) n

/-- If the test has period `m`, the count below `m · n` is `n` times the count below `m`. -/
theorem countBelow_mul_of_periodic {f : Nat → Bool} {m : Nat}
    (h : ∀ k, Eq (f (m.add k)) (f k)) (n : Nat) :
    Eq (countBelow f (m.mul n)) ((countBelow f m).mul n) :=
  have shift (j : Nat) : ∀ k, Eq (f ((m.mul j).add k)) (f k) :=
    Nat.rec (motive := fun j => ∀ k, Eq (f ((m.mul j).add k)) (f k))
      (fun k => congrArg f (Nat.zero_add k))
      (fun j ih k => (congrArg f (Nat.add_assoc (m.mul j) m k)).trans
        ((ih (m.add k)).trans (h k))) j
  Nat.rec (motive := fun n => Eq (countBelow f (m.mul n)) ((countBelow f m).mul n)) rfl
    (fun n ih => (countBelow_add f (m.mul n) m).trans
      (Eq.map₂ Nat.add ih (countBelow_congr m (fun k _ => shift n k)))) n

/-! ### Primes -/

/-- The number of divisors `k < n` of `n`. -/
def properDivisorCount (n : Nat) : Nat := countBelow (fun k => dvdTest k n) n

/-- A computed test for primes: a number is prime when it has exactly one divisor below itself. -/
def primeTest (n : Nat) : Bool := natEq (properDivisorCount n) Nat.one

private theorem length_one {s : NatList} (h : Eq s.length Nat.one) :
    Exists (fun a => ∀ k, Iff (NatList.Mem k s) (Eq k a)) :=
  NatList.rec (motive := fun s => Eq s.length Nat.one →
      Exists (fun a => ∀ k, Iff (NatList.Mem k s) (Eq k a)))
    (fun h => False.elim (Nat.succ_ne_zero _ h.symm))
    (fun a t _ h => Exists.intro a (fun k => Iff.intro
      (fun m => m.elim (fun e => e) (fun m => False.elim
        (NatList.rec (motive := fun t => Eq t.length Nat.zero → NatList.Mem k t → False)
          (fun _ m => m) (fun _ _ _ h _ => Nat.succ_ne_zero _ h) t (Nat.succ.inj h) m))) Or.inl))
    s h

/-- **The test for primes is correct.** A number has exactly one divisor below itself exactly
when it is prime. -/
theorem primeTest_iff (n : Nat) : Iff (Eq (primeTest n) Bool.true) (IsPrime n) :=
  let divisors := listBelow (fun k => dvdTest k n) n
  have member (k : Nat) : Iff (NatList.Mem k divisors) (And (Nat.lt k n) (Dvd k n)) :=
    Iff.trans (mem_listBelow_iff (fun k => dvdTest k n) n k)
      (Iff.intro (fun h => And.intro h.left ((dvdTest_iff k n).mp h.right))
        (fun h => And.intro h.left ((dvdTest_iff k n).mpr h.right)))
  have size : Eq divisors.length (properDivisorCount n) := length_listBelow _ n
  Iff.trans (natEq_iff _ _) (Iff.intro
    (fun h => (length_one (size.trans h)).elim (fun a ha =>
      have below := (member a).mp ((ha a).mpr rfl)
      have positive : Nat.lt Nat.zero n := lt_of_le_of_lt (Nat.zero_le a) below.left
      have large : Nat.lt Nat.one n := lt_of_le_of_ne positive (fun e =>
        have small : Eq a Nat.zero := Nat.le_antisymm (Nat.le_of_succ_le_succ
          (Eq.subst (motive := Nat.lt a) e.symm below.left)) (Nat.zero_le a)
        ne_of_lt positive (eq_zero_of_zero_dvd
          (Eq.subst (motive := fun x => Dvd x n) small below.right)).symm)
      have one : Eq Nat.one a := (ha Nat.one).mp ((member Nat.one).mpr
        (And.intro large (one_dvd n)))
      And.intro large (fun d hd => (NatList.eq_or_ne d n).elim Or.inr (fun ne =>
        Or.inl (((ha d).mp ((member d).mpr (And.intro
          (lt_of_le_of_ne (le_of_dvd_of_pos hd positive) ne) hd))).trans one.symm)))))
    (fun hp =>
      have perm : NatList.Perm divisors (NatList.cons Nat.one NatList.nil) :=
        (NatList.distinct_perm_iff (t := NatList.cons Nat.one NatList.nil)
          (distinct_listBelow (fun k => dvdTest k n) n)
          (And.intro (fun m => m) True.intro)).mpr (fun k => Iff.trans (member k) (Iff.intro
            (fun h => (hp.right k h.right).elim Or.inl
              (fun e => False.elim (ne_of_lt h.left e)))
            (fun h => h.elim
              (fun e => Eq.subst (motive := fun x => And (Nat.lt x n) (Dvd x n)) e.symm
                (And.intro hp.left (one_dvd n)))
              (fun m => False.elim m))))
      size.symm.trans perm.length_eq))

/-- The list of all primes below the bound. -/
def primesBelow (n : Nat) : NatList := listBelow primeTest n

/-- The list contains exactly the primes below the bound. -/
theorem mem_primesBelow_iff (n p : Nat) :
    Iff (NatList.Mem p (primesBelow n)) (And (Nat.lt p n) (IsPrime p)) :=
  Iff.trans (mem_listBelow_iff primeTest n p)
    (Iff.intro (fun h => And.intro h.left ((primeTest_iff p).mp h.right))
      (fun h => And.intro h.left ((primeTest_iff p).mpr h.right)))

/-- All entries of the list of primes below a bound are primes. -/
theorem allPrime_primesBelow (n : Nat) : NatList.AllPrime (primesBelow n) :=
  fun p m => ((mem_primesBelow_iff n p).mp m).right

/-- The list of the different primes that divide a number, and the empty list for zero. -/
def primeDivisors (n : Nat) : NatList :=
  listBelow (fun k => both (primeTest k) (dvdTest k n)) n.succ

/-- All entries of the list of prime divisors are primes. -/
theorem allPrime_primeDivisors (n : Nat) : NatList.AllPrime (primeDivisors n) :=
  fun p m => (primeTest_iff p).mp
    ((both_iff _ _).mp ((mem_listBelow_iff _ n.succ p).mp m).right).left

/-- No prime divisor is listed twice. -/
theorem distinct_primeDivisors (n : Nat) : NatList.Distinct (primeDivisors n) :=
  distinct_listBelow _ n.succ

/-- The list of prime divisors of a positive number contains exactly the primes dividing it. -/
theorem mem_primeDivisors_iff {n : Nat} (hn : Nat.lt Nat.zero n) (p : Nat) :
    Iff (NatList.Mem p (primeDivisors n)) (And (IsPrime p) (Dvd p n)) :=
  Iff.trans (mem_listBelow_iff _ n.succ p) (Iff.intro
    (fun h => And.intro ((primeTest_iff p).mp ((both_iff _ _).mp h.right).left)
      ((dvdTest_iff p n).mp ((both_iff _ _).mp h.right).right))
    (fun h => And.intro (Nat.succ_le_succ (le_of_dvd_of_pos h.right hn))
      ((both_iff _ _).mpr (And.intro ((primeTest_iff p).mpr h.left)
        ((dvdTest_iff p n).mpr h.right)))))

/-- **Factorization over the prime divisors.** Every positive number is the product of the powers
`p ^ v_p(n)` over its different prime divisors. -/
theorem prod_primeDivisors_powers {n : Nat} (hn : Nat.lt Nat.zero n) :
    Eq (NatList.powers (primeDivisors n) (fun p => valuation p n)).prod n :=
  (prod_powers_valuation_iff hn (allPrime_primeDivisors n) (distinct_primeDivisors n)).mpr
    (fun p hp hd => (mem_primeDivisors_iff hn p).mpr (And.intro hp hd))

end Omega.Arithmetic
