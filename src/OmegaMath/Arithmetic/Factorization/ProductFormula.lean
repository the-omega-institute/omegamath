/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.PrimeDivisors
public import OmegaMath.Arithmetic.Factorization.RationalValuation

/-!
Omega original.

The p-adic size of an exact ratio, and the product formula: the usual absolute value of a
nonzero ratio times its p-adic sizes at all primes is one. Only finitely many of these sizes
differ from one, so the product is taken over any finite list of primes covering them.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- The p-adic size `p ^ (-v_p(x))` of a ratio, and zero for the ratio zero. -/
def padicNorm (p : Nat) (x : FiniteRatio) : FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio) FiniteRatio.zero
    (fun _ _ => (FiniteRatio.ofNat p).zpow (ratioValuation p x).neg) x.num.natAbs

/-- For a nonzero ratio the p-adic size is `p ^ (-v_p(x))`. -/
theorem padicNorm_eq_zpow (p : Nat) {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    Eq (padicNorm p x) ((FiniteRatio.ofNat p).zpow (ratioValuation p x).neg) :=
  Nat.rec (motive := fun n => Nat.lt Nat.zero n → Eq (Nat.rec (motive := fun _ => FiniteRatio)
      FiniteRatio.zero (fun _ _ => (FiniteRatio.ofNat p).zpow (ratioValuation p x).neg) n)
      ((FiniteRatio.ofNat p).zpow (ratioValuation p x).neg))
    (fun h => False.elim (lt_irrefl Nat.zero h)) (fun _ _ _ => rfl) x.num.natAbs
    (num_natAbs_pos h)

/-- The ratio zero has p-adic size zero. -/
theorem padicNorm_of_zero (p : Nat) {x : FiniteRatio}
    (h : FiniteRatio.Equivalent x FiniteRatio.zero) : Eq (padicNorm p x) FiniteRatio.zero :=
  Eq.subst (motive := fun n => Eq (Nat.rec (motive := fun _ => FiniteRatio) FiniteRatio.zero
      (fun _ _ => (FiniteRatio.ofNat p).zpow (ratioValuation p x).neg) n) FiniteRatio.zero)
    (Int.natAbs_eq_zero.mpr (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp h)).symm rfl

/-- The p-adic size of a nonzero ratio is positive. -/
theorem padicNorm_pos {p : Nat} (hp : IsPrime p) {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    FiniteRatio.Lt FiniteRatio.zero (padicNorm p x) :=
  Eq.subst (motive := FiniteRatio.Lt FiniteRatio.zero) (padicNorm_eq_zpow p h).symm
    (FiniteRatio.zpow_pos (FiniteRatio.ofNat_pos hp.pos) _)

/-- The p-adic size depends only on the value of the ratio. -/
theorem padicNorm_congr {p : Nat} (hp : IsPrime p) {x y : FiniteRatio}
    (h : FiniteRatio.Equivalent x y) : Eq (padicNorm p x) (padicNorm p y) :=
  (FiniteRatio.equivalent_or_not x FiniteRatio.zero).elim
    (fun hx => (padicNorm_of_zero p hx).trans (padicNorm_of_zero p
      (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm h) hx)).symm)
    (fun hx => (padicNorm_eq_zpow p hx).trans
      ((congrArg (fun z : Int => (FiniteRatio.ofNat p).zpow z.neg)
        (ratioValuation_congr hp h)).trans (padicNorm_eq_zpow p
          (fun e => hx (FiniteRatio.equivalent_trans h e))).symm))

private theorem ratioValuation_padicNorm {p q : Nat} (hq : IsPrime q) (hp : IsPrime p)
    {x : FiniteRatio} (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    And (Eq q p → Eq (ratioValuation q (padicNorm p x)) (ratioValuation q x).neg)
      (Not (Eq q p) → Eq (ratioValuation q (padicNorm p x)) Int.zero) :=
  And.intro
    (fun e => Eq.subst (motive := fun r => Eq (ratioValuation q (padicNorm r x))
        (ratioValuation q x).neg) e
      ((congrArg (ratioValuation q) (padicNorm_eq_zpow q h)).trans
        (ratioValuation_prime_zpow hq _)))
    (fun ne => (congrArg (ratioValuation q) (padicNorm_eq_zpow p h)).trans
      (ratioValuation_prime_zpow_of_ne hq hp ne _))

/-- **The p-adic size is multiplicative.** -/
theorem padicNorm_mul {p : Nat} (hp : IsPrime p) (x y : FiniteRatio) :
    FiniteRatio.Equivalent (padicNorm p (x.mul y)) ((padicNorm p x).mul (padicNorm p y)) :=
  have vanish {a b : FiniteRatio} (h : Or (FiniteRatio.Equivalent a FiniteRatio.zero)
      (FiniteRatio.Equivalent b FiniteRatio.zero)) :
      FiniteRatio.Equivalent (padicNorm p (a.mul b)) ((padicNorm p a).mul (padicNorm p b)) :=
    Eq.subst (motive := fun r => FiniteRatio.Equivalent r ((padicNorm p a).mul (padicNorm p b)))
      (padicNorm_of_zero p (FiniteRatio.mul_eq_zero_iff.mpr h)).symm
      (FiniteRatio.equivalent_symm (FiniteRatio.mul_eq_zero_iff.mpr (h.elim
        (fun e => Or.inl (Eq.subst (motive := fun r => FiniteRatio.Equivalent r FiniteRatio.zero)
          (padicNorm_of_zero p e).symm (FiniteRatio.equivalent_refl _)))
        (fun e => Or.inr (Eq.subst (motive := fun r => FiniteRatio.Equivalent r FiniteRatio.zero)
          (padicNorm_of_zero p e).symm (FiniteRatio.equivalent_refl _))))))
  (FiniteRatio.equivalent_or_not x FiniteRatio.zero).elim (fun hx => vanish (Or.inl hx))
    (fun hx => (FiniteRatio.equivalent_or_not y FiniteRatio.zero).elim
      (fun hy => vanish (Or.inr hy))
      (fun hy =>
        have product := FiniteRatio.mul_ne_zero hx hy
        have px := padicNorm_pos hp hx
        have py := padicNorm_pos hp hy
        (equivalent_iff_ratioValuation_eq (padicNorm_pos hp product)
          (FiniteRatio.mul_pos px py)).mpr (fun q hq =>
            have split := ratioValuation_mul hq (FiniteRatio.ne_zero_of_pos px)
              (FiniteRatio.ne_zero_of_pos py)
            have whole := ratioValuation_padicNorm hq hp product
            have left := ratioValuation_padicNorm hq hp hx
            have right := ratioValuation_padicNorm hq hp hy
            (NatList.eq_or_ne q p).elim
              (fun e => (whole.left e).trans ((congrArg Int.neg (ratioValuation_mul hq hx hy)).trans
                (Int.neg_add.trans ((Eq.map₂ Int.add (left.left e) (right.left e)).symm.trans
                  split.symm))))
              (fun ne => (whole.right ne).trans
                ((Eq.map₂ Int.add (left.right ne) (right.right ne)).symm.trans split.symm)))))

/-- For a nonzero ratio, the p-adic size is one exactly when the prime has exponent zero. -/
theorem padicNorm_equivalent_one_iff {p : Nat} (hp : IsPrime p) {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    Iff (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one)
      (Eq (ratioValuation p x) Int.zero) :=
  Iff.intro
    (fun e => (Int.neg_neg _).symm.trans (congrArg Int.neg
      (((ratioValuation_padicNorm hp hp h).left rfl).symm.trans
        ((ratioValuation_congr hp e).trans (ratioValuation_one hp)))))
    (fun e => Eq.subst (motive := fun r => FiniteRatio.Equivalent r FiniteRatio.one)
      (padicNorm_eq_zpow p h).symm
      (Eq.subst (motive := fun z => FiniteRatio.Equivalent
          ((FiniteRatio.ofNat p).zpow (Int.neg z)) FiniteRatio.one) e.symm
        (FiniteRatio.equivalent_refl _)))

/-- The list of the primes with nonzero exponent in a ratio. -/
def ratioSupport (x : FiniteRatio) : NatList :=
  listBelow (fun p => both (primeTest p)
    (Bool.rec Bool.true Bool.false (natEq (ratioValuation p x).natAbs Nat.zero)))
    (x.num.natAbs.add x.denPred.succ).succ

private theorem negated_iff (b : Bool) : Iff
    (Eq (Bool.rec (motive := fun _ => Bool) Bool.true Bool.false b) Bool.true)
    (Not (Eq b Bool.true)) :=
  Bool.rec (motive := fun b => Iff
      (Eq (Bool.rec (motive := fun _ => Bool) Bool.true Bool.false b) Bool.true)
      (Not (Eq b Bool.true)))
    (Iff.intro (fun _ => bool_false_ne_true) (fun _ => rfl))
    (Iff.intro (fun h => False.elim (bool_false_ne_true h)) (fun h => False.elim (h rfl))) b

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

/-- The support list contains exactly the primes with nonzero exponent. -/
theorem mem_ratioSupport_iff (x : FiniteRatio) (p : Nat) :
    Iff (NatList.Mem p (ratioSupport x))
      (And (IsPrime p) (Not (Eq (ratioValuation p x) Int.zero))) :=
  have test : Iff (Eq (natEq (ratioValuation p x).natAbs Nat.zero) Bool.true)
      (Eq (ratioValuation p x) Int.zero) := Iff.trans (natEq_iff _ _) Int.natAbs_eq_zero
  Iff.trans (mem_listBelow_iff _ _ p) (Iff.intro
    (fun h =>
      have parts := (both_iff _ _).mp h.right
      And.intro ((primeTest_iff p).mp parts.left)
        (fun e => (negated_iff _).mp parts.right (test.mpr e)))
    (fun h => And.intro (Nat.succ_le_succ (le_of_ratioValuation_ne_zero h.left h.right))
      ((both_iff _ _).mpr (And.intro ((primeTest_iff p).mpr h.left)
        ((negated_iff _).mpr (fun t => h.right (test.mp t)))))))

/-- **Finite support.** For a nonzero ratio there is a finite list of different primes that
consists exactly of the primes at which its p-adic size is not one. -/
theorem rational_padic_norm_finite_support {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    Exists (fun s : NatList => And (NatList.Distinct s) (∀ p, Iff (NatList.Mem p s)
      (And (IsPrime p) (Not (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one))))) :=
  Exists.intro (ratioSupport x) (And.intro (distinct_listBelow _ _)
    (fun p => Iff.trans (mem_ratioSupport_iff x p) (Iff.intro
      (fun m => And.intro m.left
        (fun e => m.right ((padicNorm_equivalent_one_iff m.left h).mp e)))
      (fun m => And.intro m.left
        (fun e => m.right ((padicNorm_equivalent_one_iff m.left h).mpr e))))))

/-- **Exact range of the product formula.** For a nonzero ratio and a list of different primes,
the absolute value times the product of the p-adic sizes over the list is one exactly when the
list contains every prime at which the p-adic size is not one. -/
theorem rational_padic_product_formula_iff {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) {s : NatList}
    (prime : ∀ p, NatList.Mem p s → IsPrime p) (distinct : NatList.Distinct s) :
    Iff (FiniteRatio.Equivalent (x.abs.mul (ratioProd (fun p => padicNorm p x) s))
        FiniteRatio.one)
      (∀ p, IsPrime p → Not (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one) →
        NatList.Mem p s) :=
  let product := ratioProd (fun p => padicNorm p x) s
  let e := fun p => (ratioValuation p x).neg
  have same : Eq product (primePowerProduct e s) :=
    NatList.rec (motive := fun s => Eq (ratioProd (fun p => padicNorm p x) s)
        (primePowerProduct e s)) rfl
      (fun p _ ih => Eq.map₂ FiniteRatio.mul (padicNorm_eq_zpow p h) ih) s
  have positive : FiniteRatio.Lt FiniteRatio.zero product :=
    ratioProd_pos (fun p m => padicNorm_pos (prime p m) h)
  have size := FiniteRatio.abs_pos h
  have exponent {q : Nat} (hq : IsPrime q) :
      Eq (ratioValuation q (x.abs.mul product))
        ((ratioValuation q x).add (ratioValuation q (primePowerProduct e s))) :=
    (ratioValuation_mul hq (FiniteRatio.ne_zero_of_pos size)
      (FiniteRatio.ne_zero_of_pos positive)).trans
      (Eq.map₂ Int.add (ratioValuation_abs q x) (congrArg (ratioValuation q) same))
  Iff.trans (equivalent_iff_ratioValuation_eq (FiniteRatio.mul_pos size positive)
    FiniteRatio.zero_lt_one) (Iff.intro
      (fun all p hp ne => (NatList.mem_or_not_mem p s).elim (fun m => m) (fun absent =>
        False.elim (ne ((padicNorm_equivalent_one_iff hp h).mpr
          ((Int.add_zero _).symm.trans ((congrArg (Int.add (ratioValuation p x))
            ((ratioValuation_primePowerProduct e prime distinct hp).right absent)).symm.trans
            ((exponent hp).symm.trans ((all p hp).trans (ratioValuation_one hp)))))))))
      (fun cover p hp =>
        have known := ratioValuation_primePowerProduct e prime distinct hp
        (exponent hp).trans (Eq.trans ((NatList.mem_or_not_mem p s).elim
          (fun m => (congrArg (Int.add (ratioValuation p x)) (known.left m)).trans
            (Int.add_right_neg _))
          (fun absent => (congrArg (Int.add (ratioValuation p x)) (known.right absent)).trans
            ((Int.add_zero _).trans ((Int.natAbs_eq_zero.mp
              ((NatList.eq_or_ne (ratioValuation p x).natAbs Nat.zero).elim (fun z => z)
                (fun ne => False.elim (absent (cover p hp (fun one => ne (Int.natAbs_eq_zero.mpr
                  ((padicNorm_equivalent_one_iff hp h).mp one)))))))))))
          ) (ratioValuation_one hp).symm)))

/-- **Product formula for the rational numbers.** For a nonzero ratio `x`, the usual absolute
value times the product of the p-adic sizes over any list of different primes that contains all
primes at which the size of `x` is not one equals one. -/
theorem rational_padic_product_formula {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) {s : NatList}
    (prime : ∀ p, NatList.Mem p s → IsPrime p) (distinct : NatList.Distinct s)
    (cover : ∀ p, IsPrime p → Not (FiniteRatio.Equivalent (padicNorm p x) FiniteRatio.one) →
      NatList.Mem p s) :
    FiniteRatio.Equivalent (x.abs.mul (ratioProd (fun p => padicNorm p x) s)) FiniteRatio.one :=
  (rational_padic_product_formula_iff h prime distinct).mpr cover

/-- The product formula over the computed list of the primes with nonzero exponent. -/
theorem rational_padic_product_formula_support {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent x FiniteRatio.zero)) :
    FiniteRatio.Equivalent
      (x.abs.mul (ratioProd (fun p => padicNorm p x) (ratioSupport x))) FiniteRatio.one :=
  rational_padic_product_formula h (fun p m => ((mem_ratioSupport_iff x p).mp m).left)
    (distinct_listBelow _ _) (fun p hp ne => (mem_ratioSupport_iff x p).mpr
      (And.intro hp (fun e => ne ((padicNorm_equivalent_one_iff hp h).mpr e))))

end Omega.Arithmetic
