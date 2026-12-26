/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.ChineseRemainder
public import OmegaMath.Arithmetic.Euclidean.EuclidLemma

/-!
Omega original.

When the remainders for a list of moduli tell the numbers `0, …, N - 1` apart. For positive
moduli this happens exactly when `N` is at most their least common multiple. The product takes
the place of the least common multiple exactly for pairwise coprime moduli, in particular for
powers of different primes.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

namespace NatList

/-- Two natural numbers have the same remainder for every modulus in the list. -/
def SameResidues (s : NatList) (x y : Nat) : Prop :=
  ∀ m, Mem m s → Eq (divMod x m).remainder (divMod y m).remainder

/-- The remainders for the moduli in the list tell the numbers `0, …, N - 1` apart. -/
def Separates (s : NatList) (N : Nat) : Prop :=
  ∀ x y, Nat.lt x N → Nat.lt y N → SameResidues s x y → Eq x y

/-- Two numbers have the same remainders exactly when they are congruent modulo the least
common multiple of the moduli. -/
theorem sameResidues_iff_lcm (s : NatList) (x y : Nat) :
    Iff (SameResidues s x y) (IntCong (Int.ofNat s.lcm) (Int.ofNat x) (Int.ofNat y)) :=
  have whole := intCong_lcm_iff s (Int.ofNat x) (Int.ofNat y)
  Iff.intro
    (fun h => whole.mpr (fun m hm => (intCong_ofNat_iff_remainder_eq x y m).mpr (h m hm)))
    (fun h m hm => (intCong_ofNat_iff_remainder_eq x y m).mp (whole.mp h m hm))

/-- For pairwise coprime moduli two numbers have the same remainders exactly when they are
congruent modulo the product. -/
theorem sameResidues_iff_prod {s : NatList} (hs : PairwiseCoprime s) (x y : Nat) :
    Iff (SameResidues s x y) (IntCong (Int.ofNat s.prod) (Int.ofNat x) (Int.ofNat y)) :=
  Eq.subst (motive := fun p => Iff (SameResidues s x y)
      (IntCong (Int.ofNat p) (Int.ofNat x) (Int.ofNat y))) (lcm_eq_prod hs)
    (sameResidues_iff_lcm s x y)

/-- Any list of moduli tells the numbers `0, …, N - 1` apart exactly when its least common
multiple is zero or at least `N`. -/
theorem separates_iff_lcm (s : NatList) (N : Nat) :
    Iff (Separates s N) (Or (Eq s.lcm Nat.zero) (Nat.le N s.lcm)) :=
  Iff.intro
    (fun h => (eq_zero_or_pos s.lcm).elim Or.inl (fun positive =>
      (le_or_lt N s.lcm).elim Or.inr (fun large =>
        False.elim (ne_of_lt positive (h Nat.zero s.lcm
          (lt_of_le_of_lt (Nat.zero_le s.lcm) large) large
          ((sameResidues_iff_lcm s Nat.zero s.lcm).mpr (intCong_symm
            ((intCong_zero_right_iff _ _).mpr (intDvd_refl (Int.ofNat s.lcm))))))))))
    (fun h x y hx hy same =>
      have near := (sameResidues_iff_lcm s x y).mp same
      h.elim
        (fun zero => Int.ofNat_inj.mp ((intCong_zero_iff _ _).mp
          (Eq.subst (motive := fun k => IntCong (Int.ofNat k) (Int.ofNat x) (Int.ofNat y))
            zero near)))
        (fun large => eq_of_intCong_of_lt (lt_of_lt_of_le hx large)
          (lt_of_lt_of_le hy large) near))

/-- Positive moduli tell the numbers `0, …, N - 1` apart exactly when `N` is at most their
least common multiple. -/
theorem separates_iff_le_lcm {s : NatList} (positive : ∀ m, Mem m s → Nat.lt Nat.zero m)
    (N : Nat) : Iff (Separates s N) (Nat.le N s.lcm) :=
  Iff.intro
    (fun h => ((separates_iff_lcm s N).mp h).elim
      (fun zero => False.elim (ne_of_lt ((lcm_pos_iff s).mpr positive) zero.symm))
      (fun large => large))
    (fun h => (separates_iff_lcm s N).mpr (Or.inr h))

/-- Pairwise coprime positive moduli tell the numbers `0, …, N - 1` apart exactly when `N` is
at most their product. -/
theorem separates_iff_le_prod {s : NatList} (hs : PairwiseCoprime s)
    (positive : ∀ m, Mem m s → Nat.lt Nat.zero m) (N : Nat) :
    Iff (Separates s N) (Nat.le N s.prod) :=
  Eq.subst (motive := fun p => Iff (Separates s N) (Nat.le N p)) (lcm_eq_prod hs)
    (separates_iff_le_lcm positive N)

/-- Positive moduli tell all numbers below their product apart exactly when they are pairwise
coprime. -/
theorem separates_prod_iff {s : NatList} (positive : ∀ m, Mem m s → Nat.lt Nat.zero m) :
    Iff (Separates s s.prod) (PairwiseCoprime s) :=
  Iff.intro
    (fun h => (lcm_eq_prod_iff positive).mp (Nat.le_antisymm
      (le_of_dvd_of_pos (lcm_dvd_prod s) (prod_pos positive))
      ((separates_iff_le_lcm positive s.prod).mp h)))
    (fun h => (separates_iff_le_prod h positive s.prod).mpr (Nat.le_refl s.prod))

/-! ### Powers of different primes -/

/-- No number occurs twice in the list. -/
def Distinct (s : NatList) : Prop :=
  NatList.rec True (fun head tail prior => And (Not (Mem head tail)) prior) s

/-- The powers `p ^ k(p)` for the numbers `p` in the list. -/
def powers (s : NatList) (k : Nat → Nat) : NatList :=
  NatList.rec NatList.nil (fun p _ tailPowers => NatList.cons (Nat.pow p (k p)) tailPowers) s

/-- The entries of the list of powers are the powers of the entries. -/
theorem mem_powers_iff (s : NatList) (k : Nat → Nat) (m : Nat) :
    Iff (Mem m (powers s k)) (Exists (fun p => And (Mem p s) (Eq m (Nat.pow p (k p))))) :=
  NatList.rec (motive := fun s => Iff (Mem m (powers s k))
      (Exists (fun p => And (Mem p s) (Eq m (Nat.pow p (k p))))))
    (Iff.intro (fun h => False.elim h) (fun h => h.elim (fun _ hp => hp.left)))
    (fun head _ ih => Iff.intro
      (fun h => h.elim (fun e => Exists.intro head (And.intro (Or.inl rfl) e))
        (fun t => (ih.mp t).elim (fun p hp =>
          Exists.intro p (And.intro (Or.inr hp.left) hp.right))))
      (fun h => h.elim (fun p hp => hp.left.elim
        (fun e => Or.inl (hp.right.trans (congrArg (fun q : Nat => Nat.pow q (k q)) e)))
        (fun t => Or.inr (ih.mpr (Exists.intro p (And.intro t hp.right))))))) s

/-- Powers of different primes are pairwise coprime. -/
theorem pairwiseCoprime_powers {s : NatList} (k : Nat → Nat) (prime : ∀ p, Mem p s → IsPrime p)
    (distinct : Distinct s) : PairwiseCoprime (powers s k) :=
  NatList.rec (motive := fun s => (∀ p, Mem p s → IsPrime p) → Distinct s →
      PairwiseCoprime (powers s k)) (fun _ _ => True.intro)
    (fun head tail ih prime distinct => And.intro
      (fun m hm => ((mem_powers_iff tail k m).mp hm).elim (fun p hp =>
        Eq.subst (motive := fun x => Eq (gcd (Nat.pow head (k head)) x) Nat.one) hp.right.symm
          (prime_pow_gcd_prime_pow_eq_one (prime head (Or.inl rfl)) (prime p (Or.inr hp.left))
            (fun e => distinct.left (Eq.subst (motive := fun x => Mem x tail) e.symm hp.left))
            (k head) (k p))))
      (ih (fun p hp => prime p (Or.inr hp)) distinct.right)) s prime distinct

private theorem pow_pos {p : Nat} (h : Nat.lt Nat.zero p) (n : Nat) :
    Nat.lt Nat.zero (Nat.pow p n) :=
  Nat.rec (motive := fun n => Nat.lt Nat.zero (Nat.pow p n)) (Nat.le_refl Nat.one)
    (fun _ ih => mul_pos ih h) n

/-- **Exact window for prime powers.** For different primes `p` and any exponents `k(p)`, zero
included, the remainders modulo the powers `p ^ k(p)` tell the numbers `0, …, N - 1` apart
exactly when `N` is at most the product of these powers. -/
theorem bounded_integer_crt_complete_iff (N : Nat) (s : NatList) (k : Nat → Nat)
    (prime : ∀ p, Mem p s → IsPrime p) (distinct : Distinct s) :
    Iff (∀ x y, Nat.lt x N → Nat.lt y N →
        (∀ p, Mem p s → Eq (divMod x (Nat.pow p (k p))).remainder
          (divMod y (Nat.pow p (k p))).remainder) → Eq x y)
      (Nat.le N (powers s k).prod) :=
  have window := separates_iff_le_prod (pairwiseCoprime_powers k prime distinct)
    (fun m hm => ((mem_powers_iff s k m).mp hm).elim (fun p hp =>
      Eq.subst (motive := Nat.lt Nat.zero) hp.right.symm (pow_pos (prime p hp.left).pos (k p)))) N
  Iff.intro
    (fun h => window.mp (fun x y hx hy same => h x y hx hy (fun p hp =>
      same _ ((mem_powers_iff s k _).mpr (Exists.intro p (And.intro hp rfl))))))
    (fun h x y hx hy same => window.mpr h x y hx hy (fun m hm =>
      ((mem_powers_iff s k m).mp hm).elim (fun p hp =>
        Eq.subst (motive := fun q => Eq (divMod x q).remainder (divMod y q).remainder)
          hp.right.symm (same p hp.left))))

/-- The numbers must be different primes: the moduli 2 and 4 have product 8, and the modulus 2
listed twice has product 4, but neither list tells the numbers below its product apart. -/
theorem prime_support_condition_is_necessary :
    let two := Nat.one.succ
    let four := two.succ.succ
    let first := NatList.cons two (NatList.cons four NatList.nil)
    let second := NatList.cons two (NatList.cons two NatList.nil)
    And (And (Distinct first) (Not (Separates first first.prod)))
      (And (∀ p, Mem p second → IsPrime p) (Not (Separates second second.prod))) :=
  let two := Nat.one.succ
  let four := two.succ.succ
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  have prime : IsPrime two := And.intro (Nat.le_refl two) (fun d hd =>
    (le_or_lt d Nat.one).elim
      (fun small => Or.inl (Nat.le_antisymm small (pos_of_dvd_of_pos hd (pos _))))
      (fun large => Or.inr (Nat.le_antisymm (le_of_dvd_of_pos hd (pos _)) large)))
  And.intro
    (And.intro
      (And.intro (fun h => h.elim
          (fun e => Nat.succ_ne_zero _ (Nat.succ.inj (Nat.succ.inj e)).symm) (fun h => h))
        (And.intro (fun h => h) True.intro))
      (fun h => Nat.succ_ne_zero _ (h Nat.zero four (pos _)
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (pos _)))))
        (fun _ hm => hm.elim
          (fun e => Eq.subst (motive := fun q => Eq (divMod Nat.zero q).remainder
            (divMod four q).remainder) e.symm rfl)
          (fun hm => hm.elim
            (fun e => Eq.subst (motive := fun q => Eq (divMod Nat.zero q).remainder
              (divMod four q).remainder) e.symm rfl)
            (fun h => False.elim h)))).symm))
    (And.intro
      (fun _ hp => hp.elim (fun e => Eq.subst (motive := IsPrime) e.symm prime)
        (fun hp => hp.elim (fun e => Eq.subst (motive := IsPrime) e.symm prime)
          (fun h => False.elim h)))
      (fun h => Nat.succ_ne_zero _ (h Nat.zero two (pos _)
        (Nat.succ_le_succ (Nat.succ_le_succ (pos _)))
        (fun _ hm => hm.elim
          (fun e => Eq.subst (motive := fun q => Eq (divMod Nat.zero q).remainder
            (divMod two q).remainder) e.symm rfl)
          (fun hm => hm.elim
            (fun e => Eq.subst (motive := fun q => Eq (divMod Nat.zero q).remainder
              (divMod two q).remainder) e.symm rfl)
            (fun h => False.elim h)))).symm))

end NatList

end Omega.Arithmetic
