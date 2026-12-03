/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.Nat.Choose.Basic
public import OmegaMath.Algebra.QuadraticExt.Ring

/-!
Omega original.

The standard signed binomial coefficients in a commutative ring modulo congruence.
Natural coefficients and alternating signs use structural recursion only.
No division, characteristic-zero hypothesis, new carrier, or axiomatic declaration.
-/

noncomputable section
@[expose] public section

namespace Omega.SignedBinomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

/-- The existing natural count acts by repeated addition, with a rightmost new term. -/
def nsmul (n : Nat) (a : A) : A :=
  Nat.rec r.zero (fun _ previous => r.add previous a) n

/-- Apply additive negation j times. This does not require a parity function. -/
def iterNeg (j : Nat) (a : A) : A :=
  Nat.rec a (fun _ previous => r.neg previous) j

/-- The coefficient (-1)^j * choose(n,j), interpreted inside r. -/
def coefficient (n j : Nat) : A :=
  iterNeg r j (nsmul r (Nat.choose n j) r.one)

include law

theorem nsmul_congr (n : Nat) {a b : A} (h : r.eqv a b) :
    r.eqv (nsmul r n a) (nsmul r n b) :=
  Nat.rec (motive := fun n => r.eqv (nsmul r n a) (nsmul r n b))
    (law.refl r.zero) (fun _ ih => law.add_congr ih h) n

/-- Add counts without converting the ring carrier to a native numeric type. -/
theorem nsmul_add (m n : Nat) (a : A) :
    r.eqv (nsmul r (m.add n) a) (r.add (nsmul r m a) (nsmul r n a)) :=
  Nat.rec (motive := fun n =>
    r.eqv (nsmul r (m.add n) a) (r.add (nsmul r m a) (nsmul r n a)))
    (Eq.subst (motive := fun k =>
      r.eqv (nsmul r k a) (r.add (nsmul r m a) r.zero))
      (Nat.add_zero m).symm (law.symm (law.add_zero (nsmul r m a))))
    (fun n ih =>
      Eq.subst (motive := fun k =>
        r.eqv (nsmul r k a) (r.add (nsmul r m a) (nsmul r n.succ a)))
        (Nat.add_succ m n).symm
        (law.trans (law.add_congr ih (law.refl a))
          (law.add_assoc (nsmul r m a) (nsmul r n a) a))) n

theorem iterNeg_congr (j : Nat) {a b : A} (h : r.eqv a b) :
    r.eqv (iterNeg r j a) (iterNeg r j b) :=
  Nat.rec (motive := fun j => r.eqv (iterNeg r j a) (iterNeg r j b))
    h (fun _ ih => law.neg_congr ih) j

theorem iterNeg_zero (j : Nat) : r.eqv (iterNeg r j r.zero) r.zero :=
  Nat.rec (motive := fun j => r.eqv (iterNeg r j r.zero) r.zero)
    (law.refl r.zero)
    (fun _ ih => law.trans (law.neg_congr ih) law.neg_zero) j

theorem iterNeg_add (j : Nat) (a b : A) :
    r.eqv (iterNeg r j (r.add a b)) (r.add (iterNeg r j a) (iterNeg r j b)) :=
  Nat.rec (motive := fun j =>
    r.eqv (iterNeg r j (r.add a b)) (r.add (iterNeg r j a) (iterNeg r j b)))
    (law.refl (r.add a b))
    (fun j ih => law.trans (law.neg_congr ih)
      (law.neg_add (iterNeg r j a) (iterNeg r j b))) j

omit law

/-- Every position strictly past the diagonal, expressed without an LT premise. -/
theorem choose_overflow (n j : Nat) :
    Eq (Nat.choose n (n.add j.succ)) Nat.zero :=
  Nat.rec (motive := fun n => ∀ j,
    Eq (Nat.choose n (n.add j.succ)) Nat.zero)
    (fun j =>
      (congrArg (Nat.choose Nat.zero) (Nat.zero_add j.succ)).trans
        (Nat.choose_zero_succ j))
    (fun n ih j =>
      (congrArg (Nat.choose n.succ) (Nat.succ_add n j.succ)).trans
        ((Nat.choose_succ_succ n (n.add j.succ)).trans
          ((Eq.map₂ Nat.add (ih j)
            ((congrArg (Nat.choose n) (Nat.add_succ n j.succ).symm).trans (ih j.succ))).trans
              (Nat.zero_add Nat.zero)))) n j

theorem choose_next_zero (n : Nat) : Eq (Nat.choose n n.succ) Nat.zero :=
  let index : Eq (n.add Nat.zero.succ) n.succ :=
    (Nat.add_succ n Nat.zero).trans (congrArg Nat.succ (Nat.add_zero n))
  (congrArg (Nat.choose n) index.symm).trans (choose_overflow n Nat.zero)

include law

theorem coefficient_zero (n : Nat) : r.eqv (coefficient r n Nat.zero) r.one :=
  Eq.subst (motive := fun count =>
    r.eqv (iterNeg r Nat.zero (nsmul r count r.one)) r.one)
    (Nat.choose_zero_right n).symm (law.zero_add r.one)

theorem coefficient_overflow (n j : Nat) :
    r.eqv (coefficient r n (n.add j.succ)) r.zero :=
  Eq.subst (motive := fun count =>
    r.eqv (iterNeg r (n.add j.succ) (nsmul r count r.one)) r.zero)
    (choose_overflow n j).symm (iterNeg_zero r law (n.add j.succ))

theorem coefficient_next_zero (n : Nat) :
    r.eqv (coefficient r n n.succ) r.zero :=
  Eq.subst (motive := fun count =>
    r.eqv (iterNeg r n.succ (nsmul r count r.one)) r.zero)
    (choose_next_zero n).symm (iterNeg_zero r law n.succ)

/-- Standard signed Pascal: c(n+1,j+1) = c(n,j+1) - c(n,j), modulo r.eqv. -/
theorem coefficient_pascal (n j : Nat) :
    r.eqv (coefficient r n.succ j.succ)
      (r.sub (coefficient r n j.succ) (coefficient r n j)) :=
  let a := nsmul r (Nat.choose n j) r.one
  let b := nsmul r (Nat.choose n j.succ) r.one
  have distributed :
      r.eqv (iterNeg r j.succ
        (nsmul r ((Nat.choose n j).add (Nat.choose n j.succ)) r.one))
        (r.sub (coefficient r n j.succ) (coefficient r n j)) :=
    law.trans
      (iterNeg_congr r law j.succ
        (nsmul_add r law (Nat.choose n j) (Nat.choose n j.succ) r.one))
      (law.trans (iterNeg_add r law j.succ a b)
        (law.add_comm (iterNeg r j.succ a) (iterNeg r j.succ b)))
  Eq.subst (motive := fun count =>
    r.eqv (iterNeg r j.succ (nsmul r count r.one))
      (r.sub (coefficient r n j.succ) (coefficient r n j)))
    (Nat.choose_succ_succ n j).symm distributed

end Omega.SignedBinomial
