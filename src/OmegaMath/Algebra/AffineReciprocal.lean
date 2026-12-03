/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.NaturalSignedBinomial
public import OmegaMath.Algebra.SignedPascal
public import OmegaMath.Algebra.BigOperators.RangeProduct

/-!
Omega original.

Cleared reciprocal sums of an affine sequence.

P uses the existing sumRange with one/mul, and S is the existing SignedPascal.B.
The reciprocal array is supplied explicitly with pointwise inverse witnesses.
No slope nonzero assumption, inverse selection, new fold, or factorial definition.
The factorial function is an explicit parameter with its two recursion equations;
the rational Gram consumer instantiates it with the existing JetSeq.factorial.
-/

noncomputable section
@[expose] public section

namespace Omega.AffineReciprocal

open SignedBinomial Polynomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

/-- P_n(l) has exactly n+1 affine denominator factors. -/
abbrev P (u : Nat → A) (n l : Nat) : A :=
  sumRange r.one r.mul (fun j => u (l.add j)) n.succ

/-- S_n(l) is the existing standard signed-binomial sum of the reciprocal array. -/
abbrev S (q : Nat → A) (n l : Nat) : A :=
  SignedPascal.B r (coefficient r) n q l

include law

/-- Move a repeated natural sum through a constant right factor. -/
theorem nsmul_mul_right (n : Nat) (a b : A) :
    r.eqv (r.mul (nsmul r n a) b) (nsmul r n (r.mul a b)) :=
  Nat.rec (motive := fun n =>
    r.eqv (r.mul (nsmul r n a) b) (nsmul r n (r.mul a b)))
    (law.zero_mul b)
    (fun n ih => law.trans (law.add_mul (nsmul r n a) a b)
      (law.add_congr ih (law.refl (r.mul a b)))) n

/-- Compose the existing natural-count action; no numeric embedding is assumed. -/
theorem nsmul_nsmul (m n : Nat) (a : A) :
    r.eqv (nsmul r m (nsmul r n a)) (nsmul r (m.mul n) a) :=
  Nat.rec (motive := fun m =>
    r.eqv (nsmul r m (nsmul r n a)) (nsmul r (m.mul n) a))
    (Eq.subst (motive := fun count => r.eqv r.zero (nsmul r count a))
      (Nat.zero_mul n).symm (law.refl r.zero))
    (fun m ih =>
      Eq.subst (motive := fun count =>
        r.eqv (nsmul r m.succ (nsmul r n a)) (nsmul r count a))
        (Nat.succ_mul m n).symm
        (law.trans (law.add_congr ih (law.refl (nsmul r n a)))
          (law.symm (nsmul_add r law (m.mul n) n a)))) m

private theorem P_zero (u : Nat → A) (l : Nat) :
    r.eqv (P r u Nat.zero l) (u l) :=
  law.trans (law.one_mul (u (l.add Nat.zero)))
    (Eq.subst (motive := fun index => r.eqv (u index) (u l))
      (Nat.add_zero l).symm (law.refl (u l)))

/-- Moving a shift from the reciprocal array to the starting index is pointwise. -/
private theorem S_shift (q : Nat → A) (n l : Nat) :
    r.eqv (SignedPascal.B r (coefficient r) n (FiniteDifferences.shift q) l)
      (S r q n l.succ) :=
  RangeRing.sum_congr r law _ _
    (fun j => law.mul_congr (law.refl (coefficient r n j))
      (Eq.subst (motive := fun index =>
        r.eqv (q ((l.add j).succ)) (q index))
        (Nat.succ_add l j).symm (law.refl (q ((l.add j).succ))))) n.succ

private theorem S_succ (q : Nat → A) (n l : Nat) :
    r.eqv (S r q n.succ l) (r.sub (S r q n l) (S r q n l.succ)) :=
  law.trans
    (SignedPascal.B_succ r law (coefficient r)
      (coefficient_zero r law) (coefficient_next_zero r law) (coefficient_pascal r law)
      n q l)
    (law.sub_congr (law.refl (S r q n l)) (S_shift r law q n l))

/-- An affine recurrence gives every offset without an LT or degree interface. -/
theorem affine_offset (u : Nat → A) (b : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b)) (n l : Nat) :
    r.eqv (u (l.add n)) (r.add (u l) (nsmul r n b)) :=
  Nat.rec (motive := fun n =>
    r.eqv (u (l.add n)) (r.add (u l) (nsmul r n b)))
    (Eq.subst (motive := fun index => r.eqv (u index) (r.add (u l) r.zero))
      (Nat.add_zero l).symm (law.symm (law.add_zero (u l))))
    (fun n ih =>
      Eq.subst (motive := fun index =>
        r.eqv (u index) (r.add (u l) (nsmul r n.succ b)))
        (Nat.add_succ l n).symm
        (law.trans (hu (l.add n))
          (law.trans (law.add_congr ih (law.refl b))
            (law.add_assoc (u l) (nsmul r n b) b)))) n

private theorem add_sub_left (a b : A) :
    r.eqv (r.sub (r.add a b) a) b :=
  let vars := Variables.cons a (.cons b (Variables.nil r))
  prove r law vars (.sub (.add e0 e1) e0) e1 rfl

private theorem affine_offset_sub (u : Nat → A) (b : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b)) (n l : Nat) :
    r.eqv (r.sub (u (l.add n)) (u l)) (nsmul r n b) :=
  law.trans (law.sub_congr (affine_offset r law u b hu n l) (law.refl (u l)))
    (add_sub_left r law (u l) (nsmul r n b))

private theorem mul_sub (a b c : A) :
    r.eqv (r.mul a (r.sub b c)) (r.sub (r.mul a b) (r.mul a c)) :=
  let vars := Variables.cons a (.cons b (.cons c (Variables.nil r)))
  prove r law vars (.mul e0 (.sub e1 e2))
    (.sub (.mul e0 e1) (.mul e0 e2)) rfl

private theorem sub_mul (a b c : A) :
    r.eqv (r.mul (r.sub a b) c) (r.sub (r.mul a c) (r.mul b c)) :=
  let vars := Variables.cons a (.cons b (.cons c (Variables.nil r)))
  prove r law vars (.mul (.sub e0 e1) e2)
    (.sub (.mul e0 e2) (.mul e1 e2)) rfl

/-- Use the two denominator factorizations separately; neither is cancelled. -/
private theorem clearing_step (p p0 p1 x y s t result : A)
    (hp0 : r.eqv p (r.mul x p0)) (hp1 : r.eqv p (r.mul y p1))
    (hs : r.eqv (r.mul p0 s) result) (ht : r.eqv (r.mul p1 t) result) :
    r.eqv (r.mul p (r.sub s t)) (r.mul (r.sub x y) result) :=
  have left : r.eqv (r.mul p s) (r.mul x result) :=
    law.trans (law.mul_congr hp0 (law.refl s))
      (law.trans (law.mul_assoc x p0 s) (law.mul_congr (law.refl x) hs))
  have right : r.eqv (r.mul p t) (r.mul y result) :=
    law.trans (law.mul_congr hp1 (law.refl t))
      (law.trans (law.mul_assoc y p1 t) (law.mul_congr (law.refl y) ht))
  law.trans (mul_sub r law p s t)
    (law.trans (law.sub_congr left right) (law.symm (sub_mul r law x y result)))

private theorem factorial_rhs_zero (fac : Nat → Nat)
    (fac0 : Eq (fac Nat.zero) Nat.zero.succ) (b : A) :
    r.eqv (nsmul r (fac Nat.zero) (r.powNat b Nat.zero)) r.one :=
  Eq.subst (motive := fun count => r.eqv (nsmul r count r.one) r.one)
    fac0.symm (law.zero_add r.one)

/-- The two natural-action lemmas are needed exactly at this factorial step. -/
private theorem factorial_rhs_succ (fac : Nat → Nat)
    (facSucc : ∀ n : Nat, Eq (fac n.succ) (n.succ.mul (fac n))) (b : A) (n : Nat) :
    r.eqv
      (r.mul (nsmul r n.succ b) (nsmul r (fac n) (r.powNat b n)))
      (nsmul r (fac n.succ) (r.powNat b n.succ)) :=
  let x := r.powNat b n
  have inner :
      r.eqv (r.mul b (nsmul r (fac n) x)) (nsmul r (fac n) (r.mul b x)) :=
    law.trans (law.mul_comm b (nsmul r (fac n) x))
      (law.trans (nsmul_mul_right r law (fac n) x b)
        (nsmul_congr r law (fac n) (law.mul_comm x b)))
  have combined :
      r.eqv (r.mul (nsmul r n.succ b) (nsmul r (fac n) x))
        (nsmul r (n.succ.mul (fac n)) (r.mul b x)) :=
    law.trans (nsmul_mul_right r law n.succ b (nsmul r (fac n) x))
      (law.trans (nsmul_congr r law n.succ inner)
        (nsmul_nsmul r law n.succ (fac n) (r.mul b x)))
  Eq.subst (motive := fun count =>
    r.eqv (r.mul (nsmul r n.succ b) (nsmul r (fac n) (r.powNat b n)))
      (nsmul r count (r.powNat b n.succ))) (facSucc n).symm combined

/-- Cleared affine reciprocal identity for every order and every starting index.
The inverse hypothesis is an actual pointwise witness, not a generic nonzero claim.
The slope may be zero, and no field or characteristic-zero hypothesis is used. -/
theorem cleared (u q : Nat → A) (b : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hq : ∀ j, r.eqv (r.mul (u j) (q j)) r.one)
    (fac : Nat → Nat) (fac0 : Eq (fac Nat.zero) Nat.zero.succ)
    (facSucc : ∀ n : Nat, Eq (fac n.succ) (n.succ.mul (fac n))) (n l : Nat) :
    r.eqv (r.mul (P r u n l) (S r q n l))
      (nsmul r (fac n) (r.powNat b n)) :=
  Nat.rec (motive := fun n => ∀ l,
    r.eqv (r.mul (P r u n l) (S r q n l))
      (nsmul r (fac n) (r.powNat b n)))
    (fun l =>
      law.trans (law.mul_congr (P_zero r law u l)
        (SignedPascal.B_zero r law (coefficient r) (coefficient_zero r law) q l))
        (law.trans (hq l) (law.symm (factorial_rhs_zero r law fac fac0 b))))
    (fun n ih l =>
      law.trans (law.mul_congr (law.refl (P r u n.succ l)) (S_succ r law q n l))
        (law.trans
          (clearing_step r law (P r u n.succ l) (P r u n l) (P r u n l.succ)
            (u (l.add n.succ)) (u l) (S r q n l) (S r q n l.succ)
            (nsmul r (fac n) (r.powNat b n))
            (RangeProduct.prod_succ_offset_tail r law u n l)
            (RangeProduct.prod_succ_offset_head r law u n l) (ih l) (ih l.succ))
          (law.trans
            (law.mul_congr (affine_offset_sub r law u b hu n.succ l)
              (law.refl (nsmul r (fac n) (r.powNat b n))))
            (factorial_rhs_succ r law fac facSucc b n)))) n l

end Omega.AffineReciprocal
