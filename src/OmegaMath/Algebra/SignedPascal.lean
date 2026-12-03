/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Algebra.FiniteDifferences

/-!
Omega original.

Finite sums for generic signed-Pascal coefficients and their finite-difference meaning.
The three coefficient hypotheses are explicit; no instance for Nat.choose is asserted.
-/

noncomputable section
@[expose] public section

namespace Omega.SignedPascal

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

/-- Sum c(n,j) f(l+j) over j < n+1, using the existing ordered range sum. -/
def B (c : Nat → Nat → A) (n : Nat) (f : Nat → A) (l : Nat) : A :=
  sumRange r.zero r.add (fun j => r.mul (c n j) (f (l.add j))) n.succ

open Polynomial

include law

theorem B_congr (c : Nat → Nat → A) (n : Nat) (f g : Nat → A)
    (h : ∀ j, r.eqv (f j) (g j)) (l : Nat) :
    r.eqv (B r c n f l) (B r c n g l) :=
  RangeRing.sum_congr r law _ _
    (fun j => law.mul_congr (law.refl (c n j)) (h (l.add j))) n.succ

private theorem eval_add_zero (f : Nat → A) (l : Nat) :
    r.eqv (f (l.add Nat.zero)) (f l) :=
  Eq.subst (motive := fun j => r.eqv (f j) (f l))
    (Nat.add_zero l).symm (law.refl (f l))

private theorem eval_add_succ (f : Nat → A) (l j : Nat) :
    r.eqv (f (l.add j.succ)) (f ((l.add j).succ)) :=
  Eq.subst (motive := fun i => r.eqv (f i) (f ((l.add j).succ)))
    (Nat.add_succ l j).symm (law.refl (f ((l.add j).succ)))

private theorem head_term (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one) (n : Nat) (f : Nat → A) (l : Nat) :
    r.eqv (r.mul (c n Nat.zero) (f (l.add Nat.zero))) (f l) :=
  law.trans (law.mul_congr (h0 n) (eval_add_zero r law f l)) (law.one_mul (f l))

theorem B_zero (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one) (f : Nat → A) (l : Nat) :
    r.eqv (B r c Nat.zero f l) (f l) :=
  law.trans (law.zero_add (r.mul (c Nat.zero Nat.zero) (f (l.add Nat.zero))))
    (head_term r law c h0 Nat.zero f l)

private theorem B_head (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one) (n : Nat) (f : Nat → A) (l : Nat) :
    r.eqv (B r c n f l)
      (r.add (f l)
        (sumRange r.zero r.add (fun j => r.mul (c n j.succ) (f (l.add j.succ))) n)) :=
  law.trans
    (RangeRing.sum_succ_head r law (fun j => r.mul (c n j) (f (l.add j))) n)
    (law.add_congr (head_term r law c h0 n f l)
      (law.refl (sumRange r.zero r.add
        (fun j => r.mul (c n j.succ) (f (l.add j.succ))) n)))

/-- Three scalar variables a,b,x: (a-b)x = ax-bx. -/
private theorem sub_mul (a b x : A) :
    r.eqv (r.mul (r.sub a b) x) (r.sub (r.mul a x) (r.mul b x)) :=
  let vars := Variables.cons a (.cons b (.cons x (Variables.nil r)))
  prove r law vars (.mul (.sub e0 e1) e2) (.sub (.mul e0 e2) (.mul e1 e2)) rfl

/-- The signed-Pascal recurrence, with D = I - shift. -/
theorem B_succ (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one)
    (htop : ∀ n, r.eqv (c n n.succ) r.zero)
    (hpascal : ∀ n j, r.eqv (c n.succ j.succ) (r.sub (c n j.succ) (c n j)))
    (n : Nat) (f : Nat → A) (l : Nat) :
    r.eqv (B r c n.succ f l)
      (r.sub (B r c n f l) (B r c n (FiniteDifferences.shift f) l)) :=
  let tail := fun j => r.mul (c n j.succ) (f (l.add j.succ))
  let shifted := fun j => r.mul (c n j) (f (l.add j.succ))
  let nextTail := fun j => r.mul (c n.succ j.succ) (f (l.add j.succ))
  have tailZero : r.eqv (tail n) r.zero :=
    law.trans (law.mul_congr (htop n) (law.refl (f (l.add n.succ))))
      (law.zero_mul (f (l.add n.succ)))
  have trim : r.eqv (sumRange r.zero r.add tail n.succ) (sumRange r.zero r.add tail n) :=
    law.trans (law.add_congr (law.refl (sumRange r.zero r.add tail n)) tailZero)
      (law.add_zero (sumRange r.zero r.add tail n))
  have shiftedEq :
      r.eqv (sumRange r.zero r.add shifted n.succ)
        (B r c n (FiniteDifferences.shift f) l) :=
    RangeRing.sum_congr r law shifted
      (fun j => r.mul (c n j) (FiniteDifferences.shift f (l.add j)))
      (fun j => law.mul_congr (law.refl (c n j)) (eval_add_succ r law f l j)) n.succ
  have split :
      r.eqv (sumRange r.zero r.add nextTail n.succ)
        (r.sub (sumRange r.zero r.add tail n.succ) (sumRange r.zero r.add shifted n.succ)) :=
    law.trans
      (RangeRing.sum_congr r law nextTail (fun j => r.sub (tail j) (shifted j))
        (fun j => law.trans (law.mul_congr (hpascal n j) (law.refl (f (l.add j.succ))))
          (sub_mul r law (c n j.succ) (c n j) (f (l.add j.succ)))) n.succ)
      (RangeRing.sum_sub r law tail shifted n.succ)
  have tailEq :
      r.eqv (sumRange r.zero r.add nextTail n.succ)
        (r.sub (sumRange r.zero r.add tail n) (B r c n (FiniteDifferences.shift f) l)) :=
    law.trans split (law.sub_congr trim shiftedEq)
  law.trans (B_head r law c h0 n.succ f l)
    (law.trans (law.add_congr (law.refl (f l)) tailEq)
      (law.trans
        (law.symm (law.add_assoc (f l) (sumRange r.zero r.add tail n)
          (r.neg (B r c n (FiniteDifferences.shift f) l))))
        (law.sub_congr (law.symm (B_head r law c h0 n f l))
          (law.refl (B r c n (FiniteDifferences.shift f) l)))))

/-- The generic signed-Pascal sum is the n-th pointwise finite difference. -/
theorem B_eq_iterDiff (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one)
    (htop : ∀ n, r.eqv (c n n.succ) r.zero)
    (hpascal : ∀ n j, r.eqv (c n.succ j.succ) (r.sub (c n j.succ) (c n j)))
    (n : Nat) (f : Nat → A) (l : Nat) :
    r.eqv (B r c n f l) (FiniteDifferences.iterDiff r n f l) :=
  Nat.rec (motive := fun n => ∀ f : Nat → A, ∀ l,
    r.eqv (B r c n f l) (FiniteDifferences.iterDiff r n f l))
    (fun f l => B_zero r law c h0 f l)
    (fun n ih f l => law.trans (B_succ r law c h0 htop hpascal n f l)
      (law.sub_congr (ih f l)
        (law.trans (ih (FiniteDifferences.shift f) l)
          (FiniteDifferences.iterDiff_shift r law n f l)))) n f l

/-- Products of affine powers are annihilated at the explicit order p+q+1. -/
theorem B_affine_bipow_zero (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one)
    (htop : ∀ n, r.eqv (c n n.succ) r.zero)
    (hpascal : ∀ n j, r.eqv (c n.succ j.succ) (r.sub (c n j.succ) (c n j)))
    (u v : Nat → A) (b d : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hv : ∀ j, r.eqv (v j.succ) (r.add (v j) d)) (p q l : Nat) :
    r.eqv (B r c (p.add q).succ
      (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)) l) r.zero :=
  law.trans (B_eq_iterDiff r law c h0 htop hpascal (p.add q).succ
    (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)) l)
    (FiniteDifferences.annihilation_affine_bipow r law u v b d hu hv p q l)

private theorem annihilation_add_order (m extra : Nat) (f : Nat → A)
    (hf : ∀ j, r.eqv (FiniteDifferences.iterDiff r m f j) r.zero) (l : Nat) :
    r.eqv (FiniteDifferences.iterDiff r (m.add extra) f l) r.zero :=
  Nat.rec (motive := fun extra => ∀ l,
    r.eqv (FiniteDifferences.iterDiff r (m.add extra) f l) r.zero)
    (fun l => Eq.subst (motive := fun n =>
      r.eqv (FiniteDifferences.iterDiff r n f l) r.zero) (Nat.add_zero m).symm (hf l))
    (fun extra ih l => Eq.subst (motive := fun n =>
      r.eqv (FiniteDifferences.iterDiff r n f l) r.zero) (Nat.add_succ m extra).symm
      (FiniteDifferences.annihilation_succ r law (m.add extra) f ih l)) extra l

/-- Higher orders are supplied by an explicit extra natural number, without a degree API. -/
theorem B_affine_bipow_extra_zero (c : Nat → Nat → A)
    (h0 : ∀ n, r.eqv (c n Nat.zero) r.one)
    (htop : ∀ n, r.eqv (c n n.succ) r.zero)
    (hpascal : ∀ n j, r.eqv (c n.succ j.succ) (r.sub (c n j.succ) (c n j)))
    (u v : Nat → A) (b d : A)
    (hu : ∀ j, r.eqv (u j.succ) (r.add (u j) b))
    (hv : ∀ j, r.eqv (v j.succ) (r.add (v j) d)) (p q extra l : Nat) :
    r.eqv (B r c ((p.add q).succ.add extra)
      (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)) l) r.zero :=
  law.trans (B_eq_iterDiff r law c h0 htop hpascal ((p.add q).succ.add extra)
    (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)) l)
    (annihilation_add_order r law (p.add q).succ extra
      (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q))
      (fun j => FiniteDifferences.annihilation_affine_bipow r law u v b d hu hv p q j) l)

end Omega.SignedPascal
