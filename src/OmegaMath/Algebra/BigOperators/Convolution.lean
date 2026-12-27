/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Finite convolution of integer sequences: `conv f g k` is the sum of `f i * g (k-i)` for
`0 ≤ i ≤ k`. It is commutative and associative, obeys the product rule for the weights `k+1`, and
can be divided by a sequence that starts with one.
-/

noncomputable section

@[expose] public section

namespace Omega.Convolution

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate (values)

/-- The sequence without its first term. -/
def shift (f : Nat → Int) (k : Nat) : Int := f k.succ

/-- The sum of `f i * g (k-i)` for `0 ≤ i ≤ k`. -/
def conv (f g : Nat → Int) (k : Nat) : Int :=
  Nat.rec (motive := fun _ => (Nat → Int) → Int) (fun f => (f 0).mul (g 0))
    (fun k next f => ((f 0).mul (g k.succ)).add (next (shift f))) k f

/-- The first term of the convolution split off. -/
theorem conv_succ (f g : Nat → Int) (k : Nat) :
    Eq (conv f g k.succ) (((f 0).mul (g k.succ)).add (conv (shift f) g k)) := rfl

/-- The convolution at `k` depends only on the terms up to `k`. -/
theorem conv_congr (k : Nat) (f f' g g' : Nat → Int) (hf : ∀ i, Nat.le i k → Eq (f i) (f' i))
    (hg : ∀ i, Nat.le i k → Eq (g i) (g' i)) : Eq (conv f g k) (conv f' g' k) :=
  Nat.rec (motive := fun k => ∀ f f' : Nat → Int, (∀ i, Nat.le i k → Eq (f i) (f' i)) →
      (∀ i, Nat.le i k → Eq (g i) (g' i)) → Eq (conv f g k) (conv f' g' k))
    (fun _ _ hf hg => Eq.map₂ Int.mul (hf 0 (Nat.le_refl 0)) (hg 0 (Nat.le_refl 0)))
    (fun k ih f f' hf hg => Eq.map₂ Int.add
      (Eq.map₂ Int.mul (hf 0 (Nat.zero_le _)) (hg k.succ (Nat.le_refl _)))
      (ih (shift f) (shift f') (fun i h => hf i.succ (Nat.succ_le_succ h))
        (fun i h => hg i (Nat.le_succ_of_le h)))) k f f' hf hg

/-- The last term of the convolution split off. -/
theorem conv_succ_last (f g : Nat → Int) (k : Nat) :
    Eq (conv f g k.succ) ((conv f (shift g) k).add ((f k.succ).mul (g 0))) :=
  let v := Expr.var
  Nat.rec (motive := fun k => ∀ f : Nat → Int,
      Eq (conv f g k.succ) ((conv f (shift g) k).add ((f k.succ).mul (g 0))))
    (fun _ => rfl)
    (fun k ih f => (congrArg ((f 0).mul (g k.succ.succ)).add (ih (shift f))).trans
      (Expr.certify (values (.cons ((f 0).mul (g k.succ.succ))
          (.cons (conv (shift f) (shift g) k) (.cons ((f k.succ.succ).mul (g 0)) .nil))))
        ((v 0).add ((v 1).add (v 2))) (((v 0).add (v 1)).add (v 2)) rfl)) k f

/-- Convolution is commutative. -/
theorem conv_comm (f g : Nat → Int) (k : Nat) : Eq (conv f g k) (conv g f k) :=
  let v := Expr.var
  Nat.rec (motive := fun k => ∀ f : Nat → Int, Eq (conv f g k) (conv g f k))
    (fun f => Int.mul_comm (f 0) (g 0))
    (fun k ih f => (congrArg ((f 0).mul (g k.succ)).add (ih (shift f))).trans
      ((Expr.certify (values (.cons (f 0) (.cons (g k.succ) (.cons (conv g (shift f) k) .nil))))
        (((v 0).mul (v 1)).add (v 2)) ((v 2).add ((v 1).mul (v 0))) rfl).trans
          (conv_succ_last g f k).symm)) k f

/-- Convolution distributes over a sum of multiples in the first argument. -/
theorem conv_linear (a b : Int) (f f' g : Nat → Int) (k : Nat) :
    Eq (conv (fun i => (a.mul (f i)).add (b.mul (f' i))) g k)
      ((a.mul (conv f g k)).add (b.mul (conv f' g k))) :=
  let v := Expr.var
  let left := ((((v 0).mul (v 2)).add ((v 1).mul (v 3))).mul (v 4))
  Nat.rec (motive := fun k => ∀ f f' : Nat → Int,
      Eq (conv (fun i => (a.mul (f i)).add (b.mul (f' i))) g k)
        ((a.mul (conv f g k)).add (b.mul (conv f' g k))))
    (fun f f' => Expr.certify (values (.cons a (.cons b (.cons (f 0) (.cons (f' 0)
        (.cons (g 0) .nil)))))) left
      (((v 0).mul ((v 2).mul (v 4))).add ((v 1).mul ((v 3).mul (v 4)))) rfl)
    (fun k ih f f' => (congrArg (((a.mul (f 0)).add (b.mul (f' 0))).mul (g k.succ)).add
        (ih (shift f) (shift f'))).trans
      (Expr.certify (values (.cons a (.cons b (.cons (f 0) (.cons (f' 0) (.cons (g k.succ)
          (.cons (conv (shift f) g k) (.cons (conv (shift f') g k) .nil))))))))
        (left.add (((v 0).mul (v 5)).add ((v 1).mul (v 6))))
        (((v 0).mul (((v 2).mul (v 4)).add (v 5))).add
          ((v 1).mul (((v 3).mul (v 4)).add (v 6)))) rfl)) k f f'

/-- Convolution is associative. -/
theorem conv_assoc (f g h : Nat → Int) (k : Nat) :
    Eq (conv (conv f g) h k) (conv f (conv g h) k) :=
  let v := Expr.var
  Nat.rec (motive := fun k => ∀ f : Nat → Int,
      Eq (conv (conv f g) h k) (conv f (conv g h) k))
    (fun f => Int.mul_assoc (f 0) (g 0) (h 0))
    (fun k ih f =>
      have split : Eq (conv (shift (conv f g)) h k) (((f 0).mul (conv (shift g) h k)).add
          (Int.one.mul (conv (conv (shift f) g) h k))) :=
        (conv_congr k _ (fun i => ((f 0).mul (shift g i)).add
            (Int.one.mul (conv (shift f) g i))) h h
          (fun i _ => congrArg ((f 0).mul (g i.succ)).add (Int.one_mul _).symm)
          (fun _ _ => rfl)).trans (conv_linear (f 0) Int.one (shift g) (conv (shift f) g) h k)
      (congrArg (((f 0).mul (g 0)).mul (h k.succ)).add (split.trans
          (congrArg (fun t : Int => ((f 0).mul (conv (shift g) h k)).add (Int.one.mul t))
            (ih (shift f))))).trans
        (Expr.certify (values (.cons (f 0) (.cons (g 0) (.cons (h k.succ)
            (.cons (conv (shift g) h k) (.cons (conv (shift f) (conv g h) k) .nil))))))
          ((((v 0).mul (v 1)).mul (v 2)).add (((v 0).mul (v 3)).add
            ((Expr.const Int.one).mul (v 4))))
          (((v 0).mul (((v 1).mul (v 2)).add (v 3))).add (v 4)) rfl)) k f

/-- The sequence with terms `(k+1) f (k+1)`, the coefficients of the formal derivative. -/
def weighted (f : Nat → Int) (k : Nat) : Int := (Int.ofNat k.succ).mul (f k.succ)

private theorem weighted_shift (f : Nat → Int) (k : Nat) : Eq (shift (weighted f) k)
    ((Int.one.mul (weighted (shift f) k)).add (Int.one.mul (shift (shift f) k))) :=
  let v := Expr.var
  Expr.certify (values (.cons (.ofNat k.succ) (.cons (f k.succ.succ) .nil)))
    (((v 0).add (.const Int.one)).mul (v 1))
    (((Expr.const Int.one).mul ((v 0).mul (v 1))).add ((Expr.const Int.one).mul (v 1))) rfl

/-- The product rule: the weights `k+1` act on a convolution as a derivative. -/
theorem weighted_conv (f g : Nat → Int) (k : Nat) :
    Eq (weighted (conv f g) k) ((conv (weighted f) g k).add (conv f (weighted g) k)) :=
  let v := Expr.var
  let one := Expr.const Int.one
  Nat.rec (motive := fun k => ∀ f : Nat → Int,
      Eq (weighted (conv f g) k) ((conv (weighted f) g k).add (conv f (weighted g) k)))
    (fun f => Expr.certify (values (.cons (f 0) (.cons (f 1) (.cons (g 0) (.cons (g 1) .nil)))))
      (one.mul (((v 0).mul (v 3)).add ((v 1).mul (v 2))))
      (((one.mul (v 1)).mul (v 2)).add ((v 0).mul (one.mul (v 3)))) rfl)
    (fun k ih f =>
      let s := shift f
      have split : Eq (conv (shift (weighted f)) g k)
          ((Int.one.mul (conv (weighted s) g k)).add (Int.one.mul (conv (shift s) g k))) :=
        (conv_congr k _ _ g g (fun i _ => weighted_shift f i) (fun _ _ => rfl)).trans
          (conv_linear Int.one Int.one (weighted s) (shift s) g k)
      let all := values (.cons (.ofNat k.succ) (.cons (f 0) (.cons (g k.succ.succ)
        (.cons (conv s g k.succ) (.cons (conv (weighted s) g k)
          (.cons (conv s (weighted g) k) (.cons ((f 1).mul (g k.succ))
            (.cons (conv (shift s) g k) .nil))))))))
      (Expr.certify all
        (((v 0).add one).mul (((v 1).mul (v 2)).add (v 3)))
        ((((v 0).mul (v 3)).add (v 3)).add ((v 1).mul (((v 0).add one).mul (v 2)))) rfl).trans
      ((congrArg (fun t : Int => (t.add (conv s g k.succ)).add
          ((f 0).mul (((Int.ofNat k.succ).add Int.one).mul (g k.succ.succ)))) (ih s)).trans
        ((Expr.certify all
          ((((v 4).add (v 5)).add ((v 6).add (v 7))).add ((v 1).mul (((v 0).add one).mul (v 2))))
          (((one.mul (v 6)).add ((one.mul (v 4)).add (one.mul (v 7)))).add
            (((v 1).mul (((v 0).add one).mul (v 2))).add (v 5))) rfl).trans
          ((congrArg (fun t : Int => ((Int.one.mul ((f 1).mul (g k.succ))).add t).add
            (((f 0).mul (((Int.ofNat k.succ).add Int.one).mul (g k.succ.succ))).add
              (conv s (weighted g) k))) split.symm).trans
            (congrArg (fun t : Int => (t.add (conv (shift (weighted f)) g k)).add
              (((f 0).mul (((Int.ofNat k.succ).add Int.one).mul (g k.succ.succ))).add
                (conv s (weighted g) k)))
              ((Int.one_mul _).trans (congrArg (fun t : Int => t.mul (g k.succ))
                (Int.one_mul (f 1)).symm))))))) k f

/-- The quotient of a sequence by a sequence that starts with one. -/
def divide (h c : Nat → Int) (k : Nat) : Int :=
  Nat.rec (motive := fun _ => (Nat → Int) → Int) (fun c => c 0)
    (fun _ next c => next (fun i => (c i.succ).sub ((c 0).mul (h i.succ)))) k c

/-- The convolution of the quotient with the divisor gives back the sequence. -/
theorem conv_divide (h : Nat → Int) (monic : Eq (h 0) Int.one) (c : Nat → Int) (k : Nat) :
    Eq (conv (divide h c) h k) (c k) :=
  let v := Expr.var
  Nat.rec (motive := fun k => ∀ c : Nat → Int, Eq (conv (divide h c) h k) (c k))
    (fun c => (congrArg (c 0).mul monic).trans (Int.mul_one (c 0)))
    (fun k ih c => (congrArg ((c 0).mul (h k.succ)).add (ih _)).trans
      (Expr.certify (values (.cons ((c 0).mul (h k.succ)) (.cons (c k.succ) .nil)))
        ((v 0).add ((v 1).sub (v 0))) (v 1) rfl)) k c

/-- Two sequences with equal convolutions with a sequence that starts with one are equal, as far
as the convolutions agree. -/
theorem conv_cancel (h : Nat → Int) (monic : Eq (h 0) Int.one) (n : Nat) (f g : Nat → Int)
    (same : ∀ k, Nat.lt k n → Eq (conv f h k) (conv g h k)) :
    ∀ k, Nat.lt k n → Eq (f k) (g k) :=
  Nat.rec (motive := fun n => ∀ f g : Nat → Int,
      (∀ k, Nat.lt k n → Eq (conv f h k) (conv g h k)) → ∀ k, Nat.lt k n → Eq (f k) (g k))
    (fun _ _ _ k hk => False.elim (Nat.not_succ_le_zero k hk))
    (fun n ih f g same =>
      have unit : ∀ a : Int, Eq (a.mul (h 0)) a := fun a =>
        (congrArg a.mul monic).trans (Int.mul_one a)
      have first : Eq (f 0) (g 0) :=
        (unit (f 0)).symm.trans ((same 0 (Nat.succ_le_succ (Nat.zero_le n))).trans (unit (g 0)))
      fun k => Nat.casesOn (motive := fun k => Nat.lt k n.succ → Eq (f k) (g k)) k (fun _ => first)
        (fun k hk => ih (shift f) (shift g) (fun k hk => Int.add_left_cancel
            ((same k.succ (Nat.succ_le_succ hk)).trans (congrArg (fun a : Int =>
              (a.mul (h k.succ)).add (conv (shift g) h k)) first.symm))) k
          (Nat.le_of_succ_le_succ hk))) n f g same

end Omega.Convolution
