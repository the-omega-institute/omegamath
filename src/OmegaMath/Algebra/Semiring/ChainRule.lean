/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.DividedPower

/-!
Omega original.

The chain rule of every order for divided-power derivatives, as an identity of polynomials over
a commutative semiring. The inner polynomial `q` enters through the powers of its increment
`q^[1] T + ... + q^[k] T^k`, a polynomial in `T` whose coefficients are polynomials.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

open SemiringJet (jets const jetsLaws)

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- The polynomial `c X ^ n`. -/
def monomial (n : Nat) (c : A) : List A :=
  Nat.rec (motive := fun _ => List A) (C c) (fun _ p => List.cons R.zero p) n

/-- The polynomial `f 1 * X + ... + f k * X ^ k`. -/
def increment (f : Nat → A) (k : Nat) : List A :=
  (poly R).sum (fun i => monomial R i.succ (f i.succ)) k

variable {R} (law : R.Laws)
include law

/-- The coefficient of `c X ^ n` in degree `n` is `c`. -/
theorem coeff_monomial_self (n : Nat) (c : A) : R.eqv (coeff R (monomial R n c) n) c :=
  Nat.rec (motive := fun n => R.eqv (coeff R (monomial R n c) n) c) (law.refl c)
    (fun _ ih => ih) n

/-- The coefficients of `c X ^ n` below degree `n` are zero. -/
theorem coeff_monomial_of_lt {n i : Nat} (c : A) (h : Nat.lt i n) :
    R.eqv (coeff R (monomial R n c) i) R.zero :=
  Nat.rec (motive := fun n => ∀ i, Nat.lt i n → R.eqv (coeff R (monomial R n c) i) R.zero)
    (fun i h => False.elim (Nat.not_succ_le_zero i h))
    (fun n ih i => Nat.rec
      (motive := fun i => Nat.lt i n.succ → R.eqv (coeff R (monomial R n.succ c) i) R.zero)
      (fun _ => law.refl R.zero) (fun i _ h => ih i (Nat.le_of_succ_le_succ h)) i) n i h

/-- The coefficients of `c X ^ n` above degree `n` are zero. -/
theorem coeff_monomial_of_gt {n i : Nat} (c : A) (h : Nat.lt n i) :
    R.eqv (coeff R (monomial R n c) i) R.zero :=
  Nat.rec (motive := fun n => ∀ i, Nat.lt n i → R.eqv (coeff R (monomial R n c) i) R.zero)
    (fun i => Nat.rec
      (motive := fun i => Nat.lt Nat.zero i → R.eqv (coeff R (C c) i) R.zero)
      (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h)) (fun _ _ _ => law.refl R.zero) i)
    (fun n ih i => Nat.rec
      (motive := fun i => Nat.lt n.succ i → R.eqv (coeff R (monomial R n.succ c) i) R.zero)
      (fun _ => law.refl R.zero) (fun i _ h => ih i (Nat.le_of_succ_le_succ h)) i) n i h

/-- An increment polynomial has no constant coefficient. -/
theorem coeff_increment_zero (f : Nat → A) (k : Nat) :
    R.eqv (coeff R (increment R f k) Nat.zero) R.zero :=
  Nat.rec (motive := fun k => R.eqv (coeff R (increment R f k) Nat.zero) R.zero)
    (law.refl R.zero)
    (fun k ih => law.trans
      (coeff_add law (increment R f k) (monomial R k.succ (f k.succ)) Nat.zero)
      (law.add_eq_zero ih (law.refl R.zero))) k

/-- The coefficients of `f 1 * X + ... + f k * X ^ k` above degree `k` are zero. -/
theorem coeff_increment_of_gt (f : Nat → A) {k i : Nat} (h : Nat.lt k i) :
    R.eqv (coeff R (increment R f k) i) R.zero :=
  Nat.rec (motive := fun k => Nat.lt k i → R.eqv (coeff R (increment R f k) i) R.zero)
    (fun _ => law.trans (coeff_C law R.zero i) (SemiringJet.const_zero_apply law i))
    (fun k ih h => law.trans
      (coeff_add law (increment R f k) (monomial R k.succ (f k.succ)) i)
      (law.add_eq_zero (ih (Nat.le_trans (Nat.le.step (Nat.le_refl k.succ)) h))
        (coeff_monomial_of_gt law (f k.succ) h))) k h

/-- The coefficient of `f 1 * X + ... + f k * X ^ k` in a degree `i` from `1` to `k` is
`f i`. -/
theorem coeff_increment (f : Nat → A) {k i : Nat} (h : Nat.lt i k) :
    R.eqv (coeff R (increment R f k) i.succ) (f i.succ) :=
  Nat.le.rec (n := i.succ)
    (motive := fun k _ => R.eqv (coeff R (increment R f k) i.succ) (f i.succ))
    (law.trans (coeff_add law (increment R f i) (monomial R i.succ (f i.succ)) i.succ)
      (law.trans
        (law.add_of_left_zero (coeff_increment_of_gt law f (Nat.le_refl i.succ))
          (coeff R (monomial R i.succ (f i.succ)) i.succ))
        (coeff_monomial_self law i.succ (f i.succ))))
    (fun {m} hm ih => law.trans
      (coeff_add law (increment R f m) (monomial R m.succ (f m.succ)) i.succ)
      (law.trans
        (law.add_of_right_zero (coeff R (increment R f m) i.succ)
          (coeff_monomial_of_lt law (f m.succ) (Nat.succ_le_succ hm))) ih)) h

/-- Powers of polynomials have the coefficients of the powers of the corresponding jets. -/
theorem coeff_pow {p : List A} {d : Nat → A} {n : Nat} (h : EqUpTo relation n (coeff R p) d)
    (j : Nat) : EqUpTo relation n (coeff R ((poly R).pow p j)) ((jets R n).pow d j) :=
  Nat.rec (motive := fun j =>
      EqUpTo relation n (coeff R ((poly R).pow p j)) ((jets R n).pow d j))
    (fun k _ => coeff_C law R.one k)
    (fun j ih k hk => law.trans (coeff_mul law p ((poly R).pow p j) k)
      ((jetsLaws law n).mul_congr h ih k hk)) j

/-- The chain rule of every order for divided-power derivatives, as an identity of polynomials:
`(p ∘ q)^[k]` is the sum over `j ≤ k` of `p^[j] ∘ q` times the coefficient of `T ^ k` in
`(q^[1] T + ... + q^[k] T ^ k) ^ j`. -/
theorem hasse_comp_eq_sum (p q : List A) (k : Nat) :
    Same R (hasse R k (comp R p q))
      ((poly R).sum (fun j => mul R (comp R (hasse R j p) q)
        (coeff (poly R) ((poly (poly R)).pow (increment (poly R) (fun i => hasse R i q) k) j) k))
        k.succ) :=
  let S := poly R
  let lawS : S.Laws := polyLaws law
  let J := jets S k
  let lawJ : J.Laws := jetsLaws lawS k
  let hC : R.IsHom S C := C_isHom law
  let κ := fun a : A => const S (C a)
  have hκ : R.IsHom J κ := hC.comp (SemiringJet.const_isHom lawS k) lawJ
  let point := J.add (const S (X R)) (SemiringJet.eta S)
  let inner := increment S (fun i => hasse R i q) k
  let d := coeff S inner
  have readout (s : List A) : J.eqv (aeval J κ s point) (fun i => hasse R i s) :=
    lawJ.trans (SemiringJet.aeval_add_increment_hom law lawS hC k s (X R))
      (fun i _ => aeval_X law (hasse R i s))
  have split : J.eqv (fun i => hasse R i q) (J.add (const S q) d) :=
    fun i => Nat.rec
      (motive := fun i => Nat.le i k → S.eqv (hasse R i q) (S.add (const S q i) (d i)))
      (fun _ => lawS.trans_symm (hasse_zero law q)
        (lawS.add_of_right_zero q (coeff_increment_zero lawS (fun i => hasse R i q) k)))
      (fun i _ hi => lawS.symm (lawS.trans (lawS.zero_add (d i.succ))
        (coeff_increment lawS (fun i => hasse R i q) hi))) i
  have twice : J.eqv (fun i => hasse R i (comp R p q)) (aeval J κ p (J.add (const S q) d)) :=
    lawJ.symm_trans (readout (comp R p q))
      (lawJ.trans (aeval_comp law lawJ hκ p q point)
        (aeval_congr law lawJ hκ (fun i => law.refl (coeff R p i))
          (lawJ.trans (readout q) split)))
  lawS.trans (twice k (Nat.le_refl k))
    (lawS.trans
      (SemiringJet.aeval_jet_hom law lawS hC k p q
        (coeff_increment_zero lawS (fun i => hasse R i q) k) k (Nat.le_refl k))
      (lawS.sum_congr k.succ (fun j _ => lawS.mul_left (comp R (hasse R j p) q)
        (lawS.symm (coeff_pow lawS (fun i _ => lawS.refl (d i)) j k (Nat.le_refl k))))))

end Omega.CoeffList
