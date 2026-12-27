/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.Group.Relational
public import OmegaMath.Arithmetic.Factorization.PrimeDivisors
public import OmegaMath.Arithmetic.Factorization.RationalValuation

/-!
Omega original.

Ledgers of integer exponents at the primes, zero from some bound on, and the map that sends a
ledger to the product of the prime powers. This map turns addition into multiplication and
is an isomorphism onto the positive rational numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- An integer exponent for every prime, zero from some bound on. The values of the exponent
function at numbers that are not prime carry no meaning. -/
structure PrimeLedger where
  exponent : Nat → Int
  bound : Nat
  vanishes : ∀ p, IsPrime p → Nat.le bound p → Eq (exponent p) Int.zero

namespace PrimeLedger

/-- Two ledgers agree when they have the same exponent at every prime. -/
def Same (a b : PrimeLedger) : Prop := ∀ p, IsPrime p → Eq (a.exponent p) (b.exponent p)

/-- The ledger with all exponents zero. -/
def zero : PrimeLedger := ⟨fun _ => Int.zero, Nat.zero, fun _ _ _ => rfl⟩

/-- Ledgers are added prime by prime. -/
def add (a b : PrimeLedger) : PrimeLedger :=
  ⟨fun p => (a.exponent p).add (b.exponent p), a.bound.add b.bound, fun p hp h =>
    Eq.map₂ Int.add
      (a.vanishes p hp (Nat.le_trans (Nat.add_le_add_left (Nat.zero_le b.bound) a.bound) h))
      (b.vanishes p hp (Nat.le_trans (Eq.subst (motive := Nat.le b.bound)
        (Nat.add_comm b.bound a.bound) (Nat.add_le_add_left (Nat.zero_le a.bound) b.bound)) h))⟩

/-- The ledger with the opposite exponents. -/
def neg (a : PrimeLedger) : PrimeLedger :=
  ⟨fun p => (a.exponent p).neg, a.bound, fun p hp h => congrArg Int.neg (a.vanishes p hp h)⟩

/-- The positive ratio `∏ p ^ e(p)` recorded by a ledger. -/
def value (a : PrimeLedger) : FiniteRatio := primePowerProduct a.exponent (primesBelow a.bound)

/-- The ledger of the exponents of the primes in a ratio. -/
def ofRatio (x : FiniteRatio) : PrimeLedger :=
  ⟨fun p => ratioValuation p x, (x.num.natAbs.add x.denPred.succ).succ, fun p hp h =>
    Int.natAbs_eq_zero.mp ((NatList.eq_or_ne (ratioValuation p x).natAbs Nat.zero).elim
      (fun e => e)
      (fun ne => False.elim (lt_irrefl p (Nat.le_trans (Nat.succ_le_succ
        (le_of_ratioValuation_ne_zero hp (fun e => ne (Int.natAbs_eq_zero.mpr e)))) h))))⟩

/-- The value of a ledger is positive. -/
theorem value_pos (a : PrimeLedger) : FiniteRatio.Lt FiniteRatio.zero a.value :=
  primePowerProduct_pos a.exponent (allPrime_primesBelow a.bound)

/-- The exponents of the value of a ledger are the recorded exponents. -/
theorem ratioValuation_value (a : PrimeLedger) {p : Nat} (hp : IsPrime p) :
    Eq (ratioValuation p a.value) (a.exponent p) :=
  have known := ratioValuation_primePowerProduct a.exponent (allPrime_primesBelow a.bound)
    (distinct_listBelow _ _) hp
  (le_or_lt a.bound p).elim
    (fun h => (known.right (fun m => lt_irrefl p
      (lt_of_lt_of_le ((mem_primesBelow_iff a.bound p).mp m).left h))).trans
        (a.vanishes p hp h).symm)
    (fun h => known.left ((mem_primesBelow_iff a.bound p).mpr (And.intro h hp)))

/-- The value of a ledger can be computed over any list of different primes that contains all
primes with nonzero exponent. -/
theorem value_equivalent_product (a : PrimeLedger) {s : NatList}
    (prime : ∀ p, NatList.Mem p s → IsPrime p) (distinct : NatList.Distinct s)
    (cover : ∀ p, IsPrime p → Not (Eq (a.exponent p) Int.zero) → NatList.Mem p s) :
    FiniteRatio.Equivalent a.value (primePowerProduct a.exponent s) :=
  (equivalent_iff_ratioValuation_eq a.value_pos (primePowerProduct_pos a.exponent prime)).mpr
    (fun p hp =>
      have known := ratioValuation_primePowerProduct a.exponent prime distinct hp
      (a.ratioValuation_value hp).trans ((NatList.mem_or_not_mem p s).elim
        (fun m => (known.left m).symm)
        (fun absent => Eq.trans (Int.natAbs_eq_zero.mp
          ((NatList.eq_or_ne (a.exponent p).natAbs Nat.zero).elim (fun e => e) (fun ne =>
            False.elim (absent (cover p hp (fun e => ne (Int.natAbs_eq_zero.mpr e)))))))
          (known.right absent).symm)))

/-- Every function on the primes that is zero outside a finite list is recorded by a ledger. -/
theorem exists_of_finite_support (e : Nat → Int) (s : NatList)
    (cover : ∀ p, IsPrime p → Not (Eq (e p) Int.zero) → NatList.Mem p s) :
    Exists (fun a : PrimeLedger => Eq a.exponent e) :=
  let bound : Nat := NatList.rec Nat.zero (fun head _ rest => head.succ.add rest) s
  have below (p : Nat) (m : NatList.Mem p s) : Nat.lt p bound :=
    NatList.rec (motive := fun s => NatList.Mem p s → Nat.lt p
        (NatList.rec Nat.zero (fun head _ rest => head.succ.add rest) s))
      (fun m => False.elim m)
      (fun head tail ih m =>
        let rest : Nat := NatList.rec Nat.zero (fun head _ rest => head.succ.add rest) tail
        m.elim
          (fun e => Eq.subst (motive := fun x => Nat.lt x (head.succ.add rest)) e.symm
            (Nat.add_le_add_left (Nat.zero_le rest) head.succ))
          (fun m => Nat.le_trans (ih m) (Eq.subst (motive := Nat.le rest)
            (Nat.add_comm rest head.succ)
            (Nat.add_le_add_left (Nat.zero_le head.succ) rest)))) s m
  Exists.intro ⟨e, bound, fun p hp h => Int.natAbs_eq_zero.mp
    ((NatList.eq_or_ne (e p).natAbs Nat.zero).elim (fun z => z) (fun ne =>
      False.elim (lt_irrefl p (lt_of_lt_of_le
        (below p (cover p hp (fun z => ne (Int.natAbs_eq_zero.mpr z)))) h))))⟩ rfl

/-- **Addition becomes multiplication.** The value of a sum of ledgers is the product of the
values. -/
theorem value_add (a b : PrimeLedger) :
    FiniteRatio.Equivalent (a.add b).value (a.value.mul b.value) :=
  (equivalent_iff_ratioValuation_eq (a.add b).value_pos
    (FiniteRatio.mul_pos a.value_pos b.value_pos)).mpr (fun _ hp =>
      ((a.add b).ratioValuation_value hp).trans
        ((Eq.map₂ Int.add (a.ratioValuation_value hp) (b.ratioValuation_value hp)).symm.trans
          (ratioValuation_mul hp (FiniteRatio.ne_zero_of_pos a.value_pos)
            (FiniteRatio.ne_zero_of_pos b.value_pos)).symm))

/-- **The value determines the ledger.** Two ledgers have equivalent values exactly when they
agree at every prime. -/
theorem value_equivalent_iff (a b : PrimeLedger) :
    Iff (FiniteRatio.Equivalent a.value b.value) (Same a b) :=
  Iff.trans (equivalent_iff_ratioValuation_eq a.value_pos b.value_pos) (Iff.intro
    (fun h p hp => (a.ratioValuation_value hp).symm.trans
      ((h p hp).trans (b.ratioValuation_value hp)))
    (fun h p hp => (a.ratioValuation_value hp).trans
      ((h p hp).trans (b.ratioValuation_value hp).symm)))

/-- **Every positive ratio is a value.** The ledger of the exponents of a positive ratio has this
ratio as its value. -/
theorem value_ofRatio {x : FiniteRatio} (h : FiniteRatio.Lt FiniteRatio.zero x) :
    FiniteRatio.Equivalent (ofRatio x).value x :=
  (equivalent_iff_ratioValuation_eq (ofRatio x).value_pos h).mpr
    (fun _ hp => (ofRatio x).ratioValuation_value hp)

/-- Recording the exponents of the value of a ledger gives back the ledger. -/
theorem ofRatio_value (a : PrimeLedger) : Same (ofRatio a.value) a :=
  fun _ hp => a.ratioValuation_value hp

/-- **Ledgers and positive rational numbers.** The product of prime powers is positive, turns
addition of ledgers into multiplication, takes equivalent values exactly at ledgers that agree at
every prime, and reaches every positive ratio. -/
theorem signed_prime_ledger_equiv_positive_rationals :
    And (∀ a : PrimeLedger, FiniteRatio.Lt FiniteRatio.zero a.value)
      (And (∀ a b : PrimeLedger, FiniteRatio.Equivalent (a.add b).value (a.value.mul b.value))
        (And (∀ a b : PrimeLedger, Iff (FiniteRatio.Equivalent a.value b.value) (Same a b))
          (∀ x : FiniteRatio, FiniteRatio.Lt FiniteRatio.zero x →
            Exists (fun a : PrimeLedger => FiniteRatio.Equivalent a.value x)))) :=
  And.intro value_pos (And.intro value_add (And.intro value_equivalent_iff
    (fun x h => Exists.intro (ofRatio x) (value_ofRatio h))))

/-! ### The two groups -/

/-- A ratio together with the proof that it is positive. -/
structure PositiveRatio where
  ratio : FiniteRatio
  positive : FiniteRatio.Lt FiniteRatio.zero ratio

/-- The multiplicative group of the positive ratios, compared by value. -/
def positiveRatioGroup : GroupOps PositiveRatio
    (fun x y => FiniteRatio.Equivalent x.ratio y.ratio) where
  oneAt := fun _ => ⟨FiniteRatio.one, FiniteRatio.zero_lt_one⟩
  mul := fun x y => ⟨x.ratio.mul y.ratio, FiniteRatio.mul_pos x.positive y.positive⟩
  inv := fun x => ⟨x.ratio.inv, FiniteRatio.inv_pos_iff.mpr x.positive⟩

/-- The positive ratios satisfy the group laws. -/
theorem positiveRatioGroup_laws : positiveRatioGroup.Laws :=
  And.intro (And.intro (fun x => FiniteRatio.equivalent_refl x.ratio)
      (And.intro (fun _ _ h => FiniteRatio.equivalent_symm h)
        (fun _ _ _ h g => FiniteRatio.equivalent_trans h g)))
    (And.intro (fun _ _ _ _ h g => FiniteRatio.mul_congr h g)
      (And.intro (fun x y z => rationalRingLaws.mul_assoc x.ratio y.ratio z.ratio)
        (And.intro (fun x => FiniteRatio.one_mul x.ratio)
          (fun x => FiniteRatio.equivalent_trans (FiniteRatio.mul_comm x.ratio.inv x.ratio)
            (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos x.positive))))))

/-- The additive group of ledgers, compared at every prime. -/
def group : GroupOps PrimeLedger Same where
  oneAt := fun _ => zero
  mul := add
  inv := neg

/-- Ledgers satisfy the group laws. -/
theorem group_laws : group.Laws :=
  And.intro (And.intro (fun _ _ _ => rfl)
      (And.intro (fun _ _ h p hp => (h p hp).symm)
        (fun _ _ _ h g p hp => (h p hp).trans (g p hp))))
    (And.intro (fun _ _ _ _ h g p hp => Eq.map₂ Int.add (h p hp) (g p hp))
      (And.intro (fun a b c p _ => Int.add_assoc (a.exponent p) (b.exponent p) (c.exponent p))
        (And.intro (fun a p _ => Int.zero_add (a.exponent p))
          (fun a p _ => Int.add_left_neg (a.exponent p)))))

/-- **Isomorphism of groups.** The product of prime powers is an isomorphism from the additive
group of ledgers to the multiplicative group of positive ratios; its inverse records the exponent
of every prime. -/
theorem value_isomorphism : group.IsIso positiveRatioGroup
    (fun a => ⟨a.value, a.value_pos⟩) (fun x => ofRatio x.ratio) :=
  And.intro (And.intro (fun a b h => (value_equivalent_iff a b).mpr h)
      (fun _ _ h _ hp => ratioValuation_congr hp h))
    (And.intro value_add (And.intro ofRatio_value (fun x => value_ofRatio x.positive)))

/-! ### Integers among the positive ratios -/

/-- **Integrality.** A positive ratio is a natural number exactly when no prime has a negative
exponent in it. -/
theorem isNatural_iff_exponents_nonneg {x : FiniteRatio}
    (h : FiniteRatio.Lt FiniteRatio.zero x) :
    Iff (Exists (fun n : Nat => FiniteRatio.Equivalent x (FiniteRatio.ofNat n)))
      (∀ p, IsPrime p → Int.NonNeg (ratioValuation p x)) :=
  have ne := FiniteRatio.ne_zero_of_pos h
  have bottom : Nat.lt Nat.zero x.denPred.succ := Nat.succ_le_succ (Nat.zero_le _)
  Iff.intro
    (fun found => found.elim (fun n hn p hp =>
      have positive : Nat.lt Nat.zero n := pos_of_ne_zero (fun e => ne
        (Eq.subst (motive := fun m => FiniteRatio.Equivalent x (FiniteRatio.ofNat m)) e hn))
      Eq.subst (motive := Int.NonNeg) ((ratioValuation_congr hp hn).trans
        (ratioValuation_ofNat hp positive)).symm
        (Int.nonneg_def.mpr (Exists.intro (valuation p n) rfl))))
    (fun all =>
      have divides : Dvd x.denPred.succ x.num.natAbs :=
        (dvd_iff_valuation_le bottom (num_natAbs_pos ne)).mpr (fun p hp =>
          Int.ofNat_le.mp (Eq.subst (motive := Int.NonNeg) (ratioValuation_eq_sub p ne) (all p hp)))
      divides.elim (fun n hn =>
        have positive : Nat.lt Nat.zero n := pos_of_dvd_of_pos
          (Exists.intro x.denPred.succ (hn.trans (Nat.mul_comm _ n))) (num_natAbs_pos ne)
        Exists.intro n ((equivalent_iff_ratioValuation_eq h (FiniteRatio.ofNat_pos positive)).mpr
          (fun p hp => (ratioValuation_eq_sub p ne).trans
            ((congrArg (fun k : Nat => (Int.ofNat k).sub (Int.ofNat (valuation p x.denPred.succ)))
              ((congrArg (valuation p) hn).trans ((valuation_mul hp bottom positive).trans
                (Nat.add_comm _ _)))).trans
              ((Int.add_sub_cancel (Int.ofNat (valuation p n))
                (Int.ofNat (valuation p x.denPred.succ))).trans
                (ratioValuation_ofNat hp positive).symm))))))

end PrimeLedger

/-! ### The divisibility guard of a fraction -/

/-- **Guard of any fraction.** For positive numbers, `b` divides `N · a` exactly when at every prime
the exponent of `N` plus the exponent of `a` minus the exponent of `b` is not negative. -/
theorem dvd_mul_iff_exponents_nonneg {N a b : Nat} (hN : Nat.lt Nat.zero N)
    (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) :
    Iff (Dvd b (N.mul a)) (∀ p, IsPrime p → Int.NonNeg ((Int.ofNat (valuation p N)).add
      ((Int.ofNat (valuation p a)).sub (Int.ofNat (valuation p b))))) :=
  have step {p : Nat} (hp : IsPrime p) :
      Iff (Nat.le (valuation p b) (valuation p (N.mul a)))
        (Int.NonNeg ((Int.ofNat (valuation p N)).add
          ((Int.ofNat (valuation p a)).sub (Int.ofNat (valuation p b))))) :=
    have move : Eq ((Int.ofNat (valuation p (N.mul a))).sub (Int.ofNat (valuation p b)))
        ((Int.ofNat (valuation p N)).add
          ((Int.ofNat (valuation p a)).sub (Int.ofNat (valuation p b)))) :=
      (congrArg (fun k : Nat => (Int.ofNat k).sub (Int.ofNat (valuation p b)))
        (valuation_mul hp hN ha)).trans
        (Int.add_assoc (Int.ofNat (valuation p N)) (Int.ofNat (valuation p a))
          (Int.ofNat (valuation p b)).neg)
    Eq.subst (motive := fun z => Iff (Nat.le (valuation p b) (valuation p (N.mul a)))
      (Int.NonNeg z)) move (Iff.symm Int.ofNat_le)
  Iff.trans (dvd_iff_valuation_le hb (mul_pos hN ha))
    (Iff.intro (fun h p hp => (step hp).mp (h p hp)) (fun h p hp => (step hp).mpr (h p hp)))

/-- **Guard of a reduced fraction.** For positive `N` and a reduced fraction `a / b` of positive
numbers, the denominator `b` divides `N` exactly when it divides `N · a`, that is, when
`N · a / b` is a natural number, and exactly when at every prime the exponent of `N` plus the
exponent of `a` minus the exponent of `b` is not negative. -/
theorem reduced_fraction_guard {N a b : Nat} (hN : Nat.lt Nat.zero N)
    (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b) (reduced : Eq (gcd a b) Nat.one) :
    And (Iff (Dvd b N) (Dvd b (N.mul a)))
      (Iff (Dvd b N) (∀ p, IsPrime p → Int.NonNeg ((Int.ofNat (valuation p N)).add
        ((Int.ofNat (valuation p a)).sub (Int.ofNat (valuation p b)))))) :=
  have same : Iff (Dvd b N) (Dvd b (N.mul a)) :=
    Eq.subst (motive := fun x => Iff (Dvd b N) (Dvd b x)) (Nat.mul_comm a N)
      (Iff.symm (dvd_mul_left_iff_of_gcd_eq_one ((gcd_comm b a).trans reduced) N))
  And.intro same (Iff.trans same (dvd_mul_iff_exponents_nonneg hN ha hb))

end Omega.Arithmetic
