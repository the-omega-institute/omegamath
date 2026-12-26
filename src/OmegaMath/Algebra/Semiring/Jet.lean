/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Basic

/-!
Omega original.

Jets of every order over a commutative semiring. A jet is the sequence of its coefficients
`a₀ + a₁η + a₂η² + ...`, the product is the finite Cauchy product, and jets of order `n` are
compared in the degrees `0, ..., n` only, so what a sequence holds above degree `n` is irrelevant.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- Two sequences agree in the degrees `0, ..., n`. -/
def EqUpTo {A : Type u} (relation : A → A → Prop) (n : Nat) (a b : Nat → A) : Prop :=
  ∀ k, Nat.le k n → relation (a k) (b k)

namespace SemiringJet

variable {A : Type u} {relation : A → A → Prop} (R : CommSemiringOps A relation)

/-- A constant, as a jet without higher coefficients. -/
def const (c : A) : Nat → A := Nat.rec (motive := fun _ => A) c (fun _ _ => R.zero)

/-- The increment `η`, with coefficient one in degree one and zero elsewhere. -/
def eta : Nat → A := Nat.rec (motive := fun _ => A) R.zero (fun k _ => const R R.one k)

/-- Jets are added coefficient by coefficient. -/
def add (a b : Nat → A) : Nat → A := fun k => R.add (a k) (b k)

/-- The Cauchy product: the coefficient of degree `k` is the sum of `a i * b (k - i)` over
`i ≤ k`. -/
def mul (a b : Nat → A) (k : Nat) : A :=
  Nat.rec (motive := fun _ => (Nat → A) → A)
    (fun a => R.mul (a Nat.zero) (b Nat.zero))
    (fun k smaller a => R.add (R.mul (a Nat.zero) (b k.succ)) (smaller (fun i => a i.succ))) k a

/-- The jets of order `n`: sequences of coefficients compared in the degrees `0, ..., n`. -/
def jets (n : Nat) : CommSemiringOps (Nat → A) (EqUpTo relation n) where
  constant := fun flag => const R (R.constant flag)
  add := add R
  mul := mul R

/-- The constant coefficient of a product is the product of the constant coefficients. -/
theorem mul_zero_apply (a b : Nat → A) :
    Eq (mul R a b Nat.zero) (R.mul (a Nat.zero) (b Nat.zero)) := rfl

/-- A coefficient of positive degree of a product, split at the constant coefficient of the left
factor. -/
theorem mul_succ_apply (a b : Nat → A) (k : Nat) :
    Eq (mul R a b k.succ)
      (R.add (R.mul (a Nat.zero) (b k.succ)) (mul R (fun i => a i.succ) b k)) := rfl

variable {R} (law : R.Laws)
include law

/-- The coefficient of degree `k` of a product is the sum of `a i * b (k - i)` over `i ≤ k`. -/
theorem mul_apply_eq_sum (a b : Nat → A) (k : Nat) :
    R.eqv (mul R a b k) (R.sum (fun i => R.mul (a i) (b (k.sub i))) k.succ) :=
  Nat.rec (motive := fun k => ∀ a : Nat → A,
      R.eqv (mul R a b k) (R.sum (fun i => R.mul (a i) (b (k.sub i))) k.succ))
    (fun a => law.symm (law.zero_add (R.mul (a Nat.zero) (b Nat.zero))))
    (fun k ih a => law.symm (law.trans
      (law.sum_succ_head (fun i => R.mul (a i) (b (k.succ.sub i))) k.succ)
      (law.add_left (R.mul (a Nat.zero) (b k.succ))
        (law.trans
          (law.sum_congr k.succ (fun i _ => law.of_eq (congrArg
            (fun t => R.mul (a i.succ) (b t)) (Nat.succ_sub_succ_eq_sub k i))))
          (law.symm (ih (fun i => a i.succ))))))) k a

/-- A coefficient of a product depends only on the coefficients of the factors up to its
degree. -/
theorem mul_congr_apply {a b c d : Nat → A} (k : Nat) (h : EqUpTo relation k a b)
    (g : EqUpTo relation k c d) : R.eqv (mul R a c k) (mul R b d k) :=
  Nat.rec (motive := fun k => ∀ a b, EqUpTo relation k a b → EqUpTo relation k c d →
      R.eqv (mul R a c k) (mul R b d k))
    (fun _ _ h g => law.mul_congr (h Nat.zero (Nat.le_refl Nat.zero))
      (g Nat.zero (Nat.le_refl Nat.zero)))
    (fun k ih a b h g => law.add_congr
      (law.mul_congr (h Nat.zero (Nat.zero_le k.succ)) (g k.succ (Nat.le_refl k.succ)))
      (ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i hi => h i.succ (Nat.succ_le_succ hi)) (fun i hi => g i (Nat.le.step hi))))
    k a b h g

private theorem mul_add_apply (a b c : Nat → A) (k : Nat) :
    R.eqv (mul R a (add R b c) k) (R.add (mul R a b k) (mul R a c k)) :=
  Nat.rec (motive := fun k => ∀ a : Nat → A,
      R.eqv (mul R a (add R b c) k) (R.add (mul R a b k) (mul R a c k)))
    (fun a => law.mul_add (a Nat.zero) (b Nat.zero) (c Nat.zero))
    (fun k ih a => law.trans
      (law.add_congr (law.mul_add (a Nat.zero) (b k.succ) (c k.succ)) (ih (fun i => a i.succ)))
      (law.add_add_add_comm (R.mul (a Nat.zero) (b k.succ)) (R.mul (a Nat.zero) (c k.succ))
        (mul R (fun i => a i.succ) b k) (mul R (fun i => a i.succ) c k))) k a

private theorem mul_succ_last (a b : Nat → A) (k : Nat) :
    R.eqv (mul R a b k.succ)
      (R.add (mul R a (fun i => b i.succ) k) (R.mul (a k.succ) (b Nat.zero))) :=
  Nat.rec (motive := fun k => ∀ a : Nat → A, R.eqv (mul R a b k.succ)
      (R.add (mul R a (fun i => b i.succ) k) (R.mul (a k.succ) (b Nat.zero))))
    (fun a => law.refl (mul R a b Nat.zero.succ))
    (fun k ih a => law.trans
      (law.add_left (R.mul (a Nat.zero) (b k.succ.succ)) (ih (fun i => a i.succ)))
      (law.symm (law.add_assoc (R.mul (a Nat.zero) (b k.succ.succ))
        (mul R (fun i => a i.succ) (fun i => b i.succ) k)
        (R.mul (a k.succ.succ) (b Nat.zero))))) k a

/-- The product of jets is commutative in every degree. -/
theorem mul_comm_apply (a b : Nat → A) (k : Nat) : R.eqv (mul R a b k) (mul R b a k) :=
  Nat.rec (motive := fun k => ∀ a : Nat → A, R.eqv (mul R a b k) (mul R b a k))
    (fun a => law.mul_comm (a Nat.zero) (b Nat.zero))
    (fun k ih a => law.trans
      (law.add_congr (law.mul_comm (a Nat.zero) (b k.succ)) (ih (fun i => a i.succ)))
      (law.trans (law.add_comm (R.mul (b k.succ) (a Nat.zero)) (mul R b (fun i => a i.succ) k))
        (law.symm (mul_succ_last law b a k)))) k a

private theorem add_mul_apply (a b c : Nat → A) (k : Nat) :
    R.eqv (mul R (add R a b) c k) (R.add (mul R a c k) (mul R b c k)) :=
  law.trans (mul_comm_apply law (add R a b) c k)
    (law.trans (mul_add_apply law c a b k)
      (law.add_congr (mul_comm_apply law c a k) (mul_comm_apply law c b k)))

private theorem scale_mul_apply (r : A) (b c : Nat → A) (k : Nat) :
    R.eqv (mul R (fun i => R.mul r (b i)) c k) (R.mul r (mul R b c k)) :=
  Nat.rec (motive := fun k => ∀ b : Nat → A,
      R.eqv (mul R (fun i => R.mul r (b i)) c k) (R.mul r (mul R b c k)))
    (fun b => law.mul_assoc r (b Nat.zero) (c Nat.zero))
    (fun k ih b => law.trans
      (law.add_congr (law.mul_assoc r (b Nat.zero) (c k.succ)) (ih (fun i => b i.succ)))
      (law.symm (law.mul_add r (R.mul (b Nat.zero) (c k.succ))
        (mul R (fun i => b i.succ) c k)))) k b

private theorem mul_assoc_apply (a b c : Nat → A) (k : Nat) :
    R.eqv (mul R (mul R a b) c k) (mul R a (mul R b c) k) :=
  Nat.rec (motive := fun k => ∀ a : Nat → A,
      R.eqv (mul R (mul R a b) c k) (mul R a (mul R b c) k))
    (fun a => law.mul_assoc (a Nat.zero) (b Nat.zero) (c Nat.zero))
    (fun k ih a =>
      let r := a Nat.zero
      let tailA := fun i : Nat => a i.succ
      let tailB := fun i : Nat => b i.succ
      law.trans
        (law.add_congr (law.mul_assoc r (b Nat.zero) (c k.succ))
          (law.trans (add_mul_apply law (fun i => R.mul r (tailB i)) (mul R tailA b) c k)
            (law.add_congr (scale_mul_apply law r tailB c k) (ih tailA))))
        (law.trans
          (law.symm (law.add_assoc (R.mul r (R.mul (b Nat.zero) (c k.succ)))
            (R.mul r (mul R tailB c k)) (mul R tailA (mul R b c) k)))
          (law.add_right (law.symm (law.mul_add r (R.mul (b Nat.zero) (c k.succ))
            (mul R tailB c k))) (mul R tailA (mul R b c) k)))) k a

/-- A coefficient of a product is zero when every coefficient of the left factor up to its degree
is. -/
theorem mul_apply_of_left_zero {a : Nat → A} (b : Nat → A) (k : Nat)
    (h : ∀ i, Nat.le i k → R.eqv (a i) R.zero) : R.eqv (mul R a b k) R.zero :=
  Nat.rec (motive := fun k => ∀ a : Nat → A, (∀ i, Nat.le i k → R.eqv (a i) R.zero) →
      R.eqv (mul R a b k) R.zero)
    (fun _ h => law.mul_of_left_zero (h Nat.zero (Nat.le_refl Nat.zero)) (b Nat.zero))
    (fun k ih a h => law.add_eq_zero
      (law.mul_of_left_zero (h Nat.zero (Nat.zero_le k.succ)) (b k.succ))
      (ih (fun i => a i.succ) (fun i hi => h i.succ (Nat.succ_le_succ hi)))) k a h

/-- Multiplying by a constant multiplies every coefficient by it. -/
theorem const_mul_apply (c : A) (b : Nat → A) (k : Nat) :
    R.eqv (mul R (const R c) b k) (R.mul c (b k)) :=
  Nat.rec (motive := fun k => R.eqv (mul R (const R c) b k) (R.mul c (b k)))
    (law.refl (R.mul c (b Nat.zero)))
    (fun k _ => law.add_of_right_zero (R.mul c (b k.succ))
      (mul_apply_of_left_zero law b k (fun _ _ => law.refl R.zero))) k

/-- Multiplying by the increment moves every coefficient up by one degree. -/
theorem eta_mul_succ (b : Nat → A) (k : Nat) : R.eqv (mul R (eta R) b k.succ) (b k) :=
  law.trans (law.add_of_left_zero (law.zero_mul (b k.succ)) (mul R (const R R.one) b k))
    (law.trans (const_mul_apply law R.one b k) (law.one_mul (b k)))

/-- A multiple of the increment has no constant coefficient. -/
theorem eta_mul_zero (b : Nat → A) : R.eqv (mul R (eta R) b Nat.zero) R.zero :=
  law.zero_mul (b Nat.zero)

private theorem mul_one_apply (a : Nat → A) (k : Nat) :
    R.eqv (mul R a (const R R.one) k) (a k) :=
  law.trans (mul_comm_apply law a (const R R.one) k)
    (law.trans (const_mul_apply law R.one a k) (law.one_mul (a k)))

/-- Every coefficient of the zero jet is zero. -/
theorem const_zero_apply (k : Nat) : R.eqv (const R R.zero k) R.zero :=
  Nat.rec (motive := fun k => R.eqv (const R R.zero k) R.zero) (law.refl R.zero)
    (fun _ _ => law.refl R.zero) k

/-- The jets of every order over a commutative semiring form a commutative semiring. -/
theorem jetsLaws (n : Nat) : (jets R n).Laws :=
  And.intro (And.intro (fun a k _ => law.refl (a k))
      (And.intro (fun _ _ h k hk => law.symm (h k hk))
        (fun _ _ _ h g k hk => law.trans (h k hk) (g k hk))))
    (And.intro (And.intro (fun _ _ _ _ h g k hk => law.add_congr (h k hk) (g k hk))
        (fun _ _ _ _ h g k hk => mul_congr_apply law k
          (fun i hi => h i (Nat.le_trans hi hk)) (fun i hi => g i (Nat.le_trans hi hk))))
      (And.intro (And.intro (fun a b k _ => law.add_comm (a k) (b k))
          (And.intro (fun a b c k _ => law.add_assoc (a k) (b k) (c k))
            (fun a k _ => law.add_of_right_zero (a k) (const_zero_apply law k))))
        (And.intro (And.intro (fun a b k _ => mul_comm_apply law a b k)
            (And.intro (fun a b c k _ => mul_assoc_apply law a b c k)
              (fun a k _ => mul_one_apply law a k)))
          (And.intro (fun a k _ => law.trans (mul_comm_apply law a (const R R.zero) k)
              (law.trans (const_mul_apply law R.zero a k)
                (law.trans (law.zero_mul (a k)) (law.symm (const_zero_apply law k)))))
            (fun a b c k _ => mul_add_apply law a b c k)))))

/-- Constants embed the coefficients into the jets of every order. -/
theorem const_isHom (n : Nat) : R.IsHom (jets R n) (const R) :=
  And.intro
    (fun _ _ h k _ => Nat.rec (motive := fun k => R.eqv (const R _ k) (const R _ k)) h
      (fun _ _ => law.refl R.zero) k)
    (And.intro (And.intro ((jetsLaws law n).refl (const R R.zero))
        ((jetsLaws law n).refl (const R R.one)))
      (And.intro
        (fun a b k _ => Nat.rec (motive := fun k =>
            R.eqv (const R (R.add a b) k) (R.add (const R a k) (const R b k)))
          (law.refl (R.add a b)) (fun _ _ => law.symm (law.add_zero R.zero)) k)
        (fun a b k _ => law.symm (law.trans (const_mul_apply law a (const R b) k)
          (Nat.rec (motive := fun k =>
              R.eqv (R.mul a (const R b k)) (const R (R.mul a b) k))
            (law.refl (R.mul a b)) (fun _ _ => law.mul_zero a) k)))))

/-- The coefficients of a finite sum of jets are the finite sums of the coefficients. -/
theorem sum_apply (n : Nat) (f : Nat → Nat → A) (m k : Nat) :
    R.eqv ((jets R n).sum f m k) (R.sum (fun i => f i k) m) :=
  Nat.rec (motive := fun m => R.eqv ((jets R n).sum f m k) (R.sum (fun i => f i k) m))
    (const_zero_apply law k) (fun m ih => law.add_right ih (f m k)) m

/-- The powers of a jet without constant coefficient start in the degree of the exponent. -/
theorem pow_apply_eq_zero (n : Nat) {d : Nat → A} (hd : R.eqv (d Nat.zero) R.zero)
    (j : Nat) {k : Nat} (hk : Nat.lt k j) : R.eqv ((jets R n).pow d j k) R.zero :=
  Nat.rec (motive := fun j => ∀ k, Nat.lt k j → R.eqv ((jets R n).pow d j k) R.zero)
    (fun k hk => False.elim (Nat.not_succ_le_zero k hk))
    (fun j ih k => Nat.rec
      (motive := fun k => Nat.lt k j.succ → R.eqv ((jets R n).pow d j.succ k) R.zero)
      (fun _ => law.mul_of_left_zero hd ((jets R n).pow d j Nat.zero))
      (fun k _ hk =>
        have below : Nat.lt k j := Nat.le_of_succ_le_succ hk
        law.add_eq_zero (law.mul_of_left_zero hd ((jets R n).pow d j k.succ))
          (law.trans (mul_comm_apply law (fun i => d i.succ) ((jets R n).pow d j) k)
            (mul_apply_of_left_zero law (fun i => d i.succ) k
              (fun i hi => ih i (Nat.le_trans (Nat.succ_le_succ hi) below))))) k) j k hk

end SemiringJet
end Omega
