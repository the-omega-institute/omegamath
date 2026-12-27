/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Factorization.Totient
public import OmegaMath.Arithmetic.FiveChannels

/-!
Omega original.

The totient of 2730, the product of the five primes 2, 3, 5, 7 and 13.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.FiveChannels

open Omega Omega.Arithmetic PowerThirteen

/-- The five moduli 2, 3, 5, 7 and 13 are primes. -/
theorem prime_moduli (p : Nat) (h : NatList.Mem p moduli) : IsPrime p :=
  have test {q : Nat} (t : Eq (primeTest q) Bool.true) (e : Eq p q) : IsPrime p :=
    Eq.subst (motive := IsPrime) e.symm ((primeTest_iff q).mp t)
  h.elim (test rfl) (fun h => h.elim (test rfl) (fun h => h.elim (test rfl)
    (fun h => h.elim (test rfl) (fun h => h.elim (test rfl) (fun h => False.elim h)))))

/-- The five moduli are different. -/
theorem distinct_moduli : NatList.Distinct moduli :=
  (NatList.distinct_iff_count_le_one moduli).mpr (fun a =>
    (NatList.mem_or_not_mem a moduli).elim
      (fun h =>
        have one {q : Nat} (c : Eq (NatList.count q moduli) Nat.one) (e : Eq a q) :
            Nat.le (NatList.count a moduli) Nat.one :=
          Eq.subst (motive := fun x => Nat.le (NatList.count x moduli) Nat.one) e.symm
            (Eq.subst (motive := fun n => Nat.le n Nat.one) c.symm (Nat.le_refl Nat.one))
        h.elim (one rfl) (fun h => h.elim (one rfl) (fun h => h.elim (one rfl)
          (fun h => h.elim (one rfl) (fun h => h.elim (one rfl) (fun h => False.elim h))))))
      (fun h => Eq.subst (motive := fun n => Nat.le n Nat.one)
        ((NatList.count_eq_zero_iff a moduli).mpr h).symm (Nat.zero_le Nat.one)))

/-- The number 576, written through its decimal digits as `(5 · 10 + 7) · 10 + 6`. -/
def fiveHundredSeventySix : Nat :=
  let ten := two.mul five
  (((five.mul ten).add seven).mul ten).add (two.mul three)

/-- **The totient of 2730.** The number of `k < 2730` coprime to 2730 is `1 · 2 · 4 · 6 · 12`, and
this product is 576. -/
theorem totient_2730 :
    let product := Nat.one.mul (two.mul ((two.mul two).mul
      ((two.mul three).mul (three.mul (two.mul two)))))
    And (Eq (totient modulus) product) (Eq product fiveHundredSeventySix) :=
  And.intro ((congrArg totient prod_moduli).symm.trans
    ((totient_prod_of_distinct_primes prime_moduli distinct_moduli).trans rfl)) rfl

end Omega.Arithmetic.FiveChannels
