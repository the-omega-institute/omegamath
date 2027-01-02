/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.ChainRule
public import OmegaMath.Algebra.Semiring.Polynomial.Degree

/-!
Omega original.

The product rule for divided-power derivatives of every order, and the derivative of a polynomial.
Without torsion in the coefficients only constants have derivative zero.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- No positive multiple of a nonzero element is zero. For a field this says that the
characteristic is zero. -/
def CommSemiringOps.TorsionFree {A : Type u} {relation : A → A → Prop}
    (R : CommSemiringOps A relation) : Prop :=
  ∀ (n : Nat) {a : A}, R.eqv (R.nsmul n.succ a) R.zero → R.eqv a R.zero

namespace CoeffList

open SemiringJet (jets const jetsLaws)

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- The derivative of a polynomial. -/
def derivative (p : List A) : List A := hasse R Nat.one p

variable {R} (law : R.Laws)
include law

/-- The divided-power derivatives of a sum are the sums of the derivatives. -/
theorem hasse_add (k : Nat) (p q : List A) :
    Same R (hasse R k (add R p q)) (add R (hasse R k p) (hasse R k q)) :=
  fun i =>
    let n := Nat.binomial (i.add k) k
    law.trans (coeff_hasse law k (add R p q) i)
      (law.trans (law.nsmul_congr n (coeff_add law p q (i.add k)))
        (law.trans (law.nsmul_add n (coeff R p (i.add k)) (coeff R q (i.add k)))
          (law.trans_symm
            (law.add_congr (law.symm (coeff_hasse law k p i)) (law.symm (coeff_hasse law k q i)))
            (coeff_add law (hasse R k p) (hasse R k q) i))))

/-- The product rule of every order: the divided-power derivative of order `k` of a product is the
sum of the products `p^[i] q^[k - i]`. -/
theorem hasse_mul (k : Nat) (p q : List A) :
    Same R (hasse R k (mul R p q))
      (SemiringJet.mul (poly R) (fun i => hasse R i p) (fun i => hasse R i q) k) :=
  let S := poly R
  let lawS : S.Laws := polyLaws law
  let J := jets S k
  let lawJ : J.Laws := jetsLaws lawS k
  let hC : R.IsHom S C := C_isHom law
  let κ := fun a : A => const S (C a)
  have hκ : R.IsHom J κ := hC.comp (SemiringJet.const_isHom lawS k) lawJ
  let point := J.add (const S (X R)) (SemiringJet.eta S)
  have readout (s : List A) : J.eqv (aeval J κ s point) (fun i => hasse R i s) :=
    lawJ.trans (SemiringJet.aeval_add_increment_hom law lawS hC k s (X R))
      (fun i _ => aeval_X_left law (hasse R i s))
  lawJ.trans (lawJ.symm (readout (mul R p q)))
    (lawJ.trans (aeval_mul lawJ hκ p q point) (lawJ.mul_congr (readout p) (readout q)))
    k (Nat.le_refl k)

/-- The coefficient of degree `i` of the derivative is `i + 1` times the coefficient of degree
`i + 1`. -/
theorem coeff_derivative (p : List A) (i : Nat) :
    R.eqv (coeff R (derivative R p) i) (R.nsmul i.succ (coeff R p i.succ)) :=
  have binomial (n : Nat) : Eq (Nat.binomial n Nat.one) n :=
    Nat.rec (motive := fun n => Eq (Nat.binomial n Nat.one) n) rfl
      (fun n ih => (Eq.map₂ Nat.add (Nat.binomial_zero_right n) ih).trans
        (Nat.add_comm Nat.one n)) n
  law.trans (coeff_hasse law Nat.one p i)
    (law.of_eq (congrArg (fun n => R.nsmul n (coeff R p i.succ)) (binomial i.succ)))

/-- The derivative depends only on the polynomial. -/
theorem derivative_congr {p q : List A} (h : Same R p q) :
    Same R (derivative R p) (derivative R q) := hasse_congr law Nat.one h

/-- The derivative of a sum is the sum of the derivatives. -/
theorem derivative_add (p q : List A) :
    Same R (derivative R (add R p q)) (add R (derivative R p) (derivative R q)) :=
  hasse_add law Nat.one p q

/-- The product rule: `(p q)' = p q' + p' q`. -/
theorem derivative_mul (p q : List A) : Same R (derivative R (mul R p q))
    (add R (mul R p (derivative R q)) (mul R (derivative R p) q)) :=
  let l := polyLaws law
  l.trans (hasse_mul law Nat.one p q)
    (l.add_congr (l.mul_congr (hasse_zero law p) (l.refl (derivative R q)))
      (l.mul_congr (l.refl (derivative R p)) (hasse_zero law q)))

/-- The derivative of a constant is zero. -/
theorem derivative_C (c : A) : Same R (derivative R (C c)) List.nil :=
  fun i => law.trans (coeff_derivative law (C c) i) (law.nsmul_zero i.succ (law.refl R.zero))

variable (t : R.ZeroTest)

/-- The derivative has a smaller size than the polynomial unless the polynomial is zero. -/
theorem size_derivative_le (p : List A) :
    Nat.le (size t (derivative R p)) (Nat.pred (size t p)) :=
  size_le t (fun k hk => law.trans (coeff_derivative law p k)
    (law.nsmul_zero k.succ (coeff_eq_zero_of_size_le law t
      (Nat.rec (motive := fun n => Nat.le (Nat.pred n) k → Nat.le n k.succ)
        (fun _ => Nat.zero_le k.succ) (fun _ _ h => Nat.succ_le_succ h) (size t p) hk))))

/-- Without torsion the polynomials with derivative zero are exactly the constants. -/
theorem derivative_eq_zero_iff (free : R.TorsionFree) {p : List A} :
    Iff (Same R (derivative R p) List.nil) (Nat.le (size t p) Nat.zero.succ) :=
  Iff.intro
    (fun h => size_le t (fun k => Nat.rec
      (motive := fun k => Nat.le Nat.zero.succ k → R.eqv (coeff R p k) R.zero)
      (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h))
      (fun k _ _ => free k (law.symm_trans (coeff_derivative law p k) (h k))) k))
    (fun h k => law.trans (coeff_derivative law p k) (law.nsmul_zero k.succ
      (coeff_eq_zero_of_size_le law t (Nat.le_trans h (Nat.succ_le_succ (Nat.zero_le k))))))

end CoeffList

end Omega
