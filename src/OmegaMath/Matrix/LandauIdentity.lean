/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Basic
public import OmegaMath.Matrix.RangeMatrix

/-!
Omega original.

Kronecker products of square matrices of any two finite sizes over a commutative ring, and
Landau's identity for the square of the sum of four Kronecker products built from matrices of
square one.
-/

noncomputable section

@[expose] public section

namespace Omega.RangeMatrix

open Omega.Polynomial

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The entries of the identity matrix. -/
def identity (i j : Nat) : A := Bool.rec r.zero r.one (Nat.beq i j)

/-- The diagonal entries of the identity matrix are one. -/
theorem identity_self (i : Nat) : Eq (identity r i i) r.one :=
  congrArg (fun b => Bool.rec (motive := fun _ => A) r.zero r.one b) (Nat.beq_refl i)

/-- The entries of the identity matrix off the diagonal are zero. -/
theorem identity_of_ne {i j : Nat} (h : Not (Eq i j)) : Eq (identity r i j) r.zero :=
  (Bool.rec (motive := fun b => Eq (Nat.beq i j) b → Eq (identity r i j) r.zero)
    (fun e => congrArg (fun b => Bool.rec (motive := fun _ => A) r.zero r.one b) e)
    (fun e => False.elim (h (Nat.eq_of_beq_eq_true e))) (Nat.beq i j)) rfl

/-- A matrix of size `n` whose square is the identity matrix. -/
def IsInvolution (n : Nat) (M : Nat → Nat → A) : Prop :=
  ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (product r n M M i j) (identity r i j)

/-- The commutator `MN - NM` of two matrices of size `n`. -/
def commutator (n : Nat) (M N : Nat → Nat → A) : Nat → Nat → A :=
  fun i j => r.sub (product r n M N i j) (product r n N M i j)

/-- The Kronecker product; its rows are indexed by the pairs `(i, k)` and its columns by the pairs
`(j, l)`. -/
def tensor (M N : Nat → Nat → A) : Nat → Nat → Nat → Nat → A :=
  fun i k j l => r.mul (M i j) (N k l)

/-- The product of two matrices whose rows and columns are indexed by pairs `(i, k)` with `i < n`
and `k < m`. -/
def pairProduct (n m : Nat) (K L : Nat → Nat → Nat → Nat → A) : Nat → Nat → Nat → Nat → A :=
  fun i k j l => sumRange r.zero r.add (fun s =>
    sumRange r.zero r.add (fun t => r.mul (K i k s t) (L s t j l)) m) n

/-- The matrix `A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ - B₁)`. -/
def landau (A₀ A₁ B₀ B₁ : Nat → Nat → A) : Nat → Nat → Nat → Nat → A :=
  fun i k j l => r.add (tensor r A₀ (fun k l => r.add (B₀ k l) (B₁ k l)) i k j l)
    (tensor r A₁ (fun k l => r.sub (B₀ k l) (B₁ k l)) i k j l)

variable (law : r.Laws)
include law

/-- Kronecker products multiply factor by factor. -/
theorem tensor_product (n m : Nat) (M N : Nat → Nat → A) (P Q : Nat → Nat → A) (i k j l : Nat) :
    r.eqv (pairProduct r n m (tensor r M P) (tensor r N Q) i k j l)
      (tensor r (product r n M N) (product r m P Q) i k j l) :=
  let f := fun s => r.mul (M i s) (N s j)
  let g := fun t => r.mul (P k t) (Q t l)
  law.trans (RangeRing.sum_congr r law _ _ (fun s => RangeRing.sum_congr r law _
      (fun t => r.mul (f s) (g t))
      (fun t => prove r law (.cons (M i s) (.cons (P k t) (.cons (N s j) (.cons (Q t l)
          (Variables.nil r)))))
        ((e0.mul e1).mul (e2.mul e3)) ((e0.mul e2).mul (e1.mul e3)) rfl) m) n)
    (RangeBilinear.sum_mul_sum r law f g n m)

private theorem combine (n : Nat) (a b c d : Nat → A) :
    r.eqv (sumRange r.zero r.add
          (fun t => r.mul (r.add (a t) (b t)) (r.add (c t) (d t))) n)
        (r.add (r.add (sumRange r.zero r.add (fun t => r.mul (a t) (c t)) n)
            (sumRange r.zero r.add (fun t => r.mul (a t) (d t)) n))
          (r.add (sumRange r.zero r.add (fun t => r.mul (b t) (c t)) n)
            (sumRange r.zero r.add (fun t => r.mul (b t) (d t)) n))) :=
  let ac := fun t => r.mul (a t) (c t)
  let ad := fun t => r.mul (a t) (d t)
  let bc := fun t => r.mul (b t) (c t)
  let bd := fun t => r.mul (b t) (d t)
  law.trans (RangeRing.sum_congr r law _
        (fun t => r.add (r.add (ac t) (ad t)) (r.add (bc t) (bd t)))
        (fun t => prove r law (.cons (a t) (.cons (b t) (.cons (c t) (.cons (d t)
            (Variables.nil r)))))
          ((e0.add e1).mul (e2.add e3))
          (((e0.mul e2).add (e0.mul e3)).add ((e1.mul e2).add (e1.mul e3))) rfl) n)
      (law.trans (RangeRing.sum_add r law (fun t => r.add (ac t) (ad t))
          (fun t => r.add (bc t) (bd t)) n)
        (law.add_congr (RangeRing.sum_add r law ac ad n) (RangeRing.sum_add r law bc bd n)))

/-- Products of sums of two matrices expand into four products. -/
theorem product_add_add (n : Nat) (M N P Q : Nat → Nat → A) (i j : Nat) :
    r.eqv (product r n (fun i j => r.add (M i j) (N i j)) (fun i j => r.add (P i j) (Q i j)) i j)
      (r.add (r.add (product r n M P i j) (product r n M Q i j))
        (r.add (product r n N P i j) (product r n N Q i j))) :=
  (combine r law n (M i) (N i) (fun t => P t j) (fun t => Q t j))

/-- The square of `A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ - B₁)` when `A₀²` and `A₁²` have the common value
`e`, and `B₀²` and `B₁²` the common value `f`, at the entries in question. -/
theorem landau_entry (n m : Nat) (A₀ A₁ B₀ B₁ : Nat → Nat → A) (i k j l : Nat) (e f : A)
    (hA₀ : r.eqv (product r n A₀ A₀ i j) e) (hA₁ : r.eqv (product r n A₁ A₁ i j) e)
    (hB₀ : r.eqv (product r m B₀ B₀ k l) f) (hB₁ : r.eqv (product r m B₁ B₁ k l) f) :
    r.eqv (pairProduct r n m (landau r A₀ A₁ B₀ B₁) (landau r A₀ A₁ B₀ B₁) i k j l)
      (r.sub (r.mul (r.square r.two) (r.mul e f))
        (tensor r (commutator r n A₀ A₁) (commutator r m B₀ B₁) i k j l)) :=
  let P := fun k l => r.add (B₀ k l) (B₁ k l)
  let M := fun k l => r.sub (B₀ k l) (B₁ k l)
  let N := fun k l => r.neg (B₁ k l)
  let x := product r n A₀ A₁ i j
  let y := product r n A₁ A₀ i j
  let u := product r m B₀ B₁ k l
  let v := product r m B₁ B₀ k l
  have negRight := fun X : Nat → Nat → A => law.trans
    (RangeRing.sum_congr r law _ (fun t => r.neg (r.mul (X k t) (B₁ t l)))
      (fun t => prove r law (.cons (X k t) (.cons (B₁ t l) (Variables.nil r)))
        (e0.mul e1.neg) (e0.mul e1).neg rfl) m)
    (RangeRing.sum_neg r law (fun t => r.mul (X k t) (B₁ t l)) m)
  have negLeft := fun X : Nat → Nat → A => law.trans
    (RangeRing.sum_congr r law _ (fun t => r.neg (r.mul (B₁ k t) (X t l)))
      (fun t => prove r law (.cons (B₁ k t) (.cons (X t l) (Variables.nil r)))
        (e0.neg.mul e1) (e0.mul e1).neg rfl) m)
    (RangeRing.sum_neg r law (fun t => r.mul (B₁ k t) (X t l)) m)
  have pp : r.eqv (product r m P P k l) (r.add (r.add f u) (r.add v f)) :=
    law.trans (product_add_add r law m B₀ B₁ B₀ B₁ k l)
      (law.add_congr (law.add_congr hB₀ (law.refl u)) (law.add_congr (law.refl v) hB₁))
  have pm : r.eqv (product r m P M k l) (r.add (r.add f (r.neg u)) (r.add v (r.neg f))) :=
    law.trans (product_add_add r law m B₀ B₁ B₀ N k l)
      (law.add_congr (law.add_congr hB₀ (negRight B₀))
        (law.add_congr (law.refl v) (law.trans (negRight B₁) (law.neg_congr hB₁))))
  have mp : r.eqv (product r m M P k l) (r.add (r.add f u) (r.add (r.neg v) (r.neg f))) :=
    law.trans (product_add_add r law m B₀ N B₀ B₁ k l)
      (law.add_congr (law.add_congr hB₀ (law.refl u))
        (law.add_congr (negLeft B₀) (law.trans (negLeft B₁) (law.neg_congr hB₁))))
  have mm : r.eqv (product r m M M k l)
      (r.add (r.add f (r.neg u)) (r.add (r.neg v) (r.neg (r.neg f)))) :=
    law.trans (product_add_add r law m B₀ N B₀ N k l)
      (law.add_congr (law.add_congr hB₀ (negRight B₀))
        (law.add_congr (negLeft B₀) (law.trans (negLeft N)
          (law.neg_congr (law.trans (negRight B₁) (law.neg_congr hB₁))))))
  let K₀ := tensor r A₀ P
  let K₁ := tensor r A₁ M
  let part := fun (K L : Nat → Nat → Nat → Nat → A) (s : Nat) =>
    sumRange r.zero r.add (fun t => r.mul (K i k s t) (L s t j l)) m
  let whole := fun K L => sumRange r.zero r.add (part K L) n
  have expand : r.eqv
      (pairProduct r n m (landau r A₀ A₁ B₀ B₁) (landau r A₀ A₁ B₀ B₁) i k j l)
      (r.add (r.add (whole K₀ K₀) (whole K₀ K₁)) (r.add (whole K₁ K₀) (whole K₁ K₁))) :=
    law.trans (RangeRing.sum_congr r law _
        (fun s => r.add (r.add (part K₀ K₀ s) (part K₀ K₁ s))
          (r.add (part K₁ K₀ s) (part K₁ K₁ s)))
        (fun s => combine r law m (fun t => K₀ i k s t) (fun t => K₁ i k s t)
          (fun t => K₀ s t j l) (fun t => K₁ s t j l)) n)
      (law.trans (RangeRing.sum_add r law (fun s => r.add (part K₀ K₀ s) (part K₀ K₁ s))
          (fun s => r.add (part K₁ K₀ s) (part K₁ K₁ s)) n)
        (law.add_congr (RangeRing.sum_add r law (part K₀ K₀) (part K₀ K₁) n)
          (RangeRing.sum_add r law (part K₁ K₀) (part K₁ K₁) n)))
  have factor := fun (X Y U V : Nat → Nat → A) {a b : A} (hX : r.eqv (product r n X Y i j) a)
      (hU : r.eqv (product r m U V k l) b) =>
    law.trans (tensor_product r law n m X Y U V i k j l) (law.mul_congr hX hU)
  law.trans expand (law.trans
    (law.add_congr (law.add_congr (factor A₀ A₀ P P hA₀ pp) (factor A₀ A₁ P M (law.refl x) pm))
      (law.add_congr (factor A₁ A₀ M P (law.refl y) mp) (factor A₁ A₁ M M hA₁ mm)))
    (prove r law (.cons e (.cons f (.cons x (.cons y (.cons u (.cons v (Variables.nil r)))))))
      (((e0.mul ((e1.add e4).add (e5.add e1))).add
          (e2.mul ((e1.add e4.neg).add (e5.add e1.neg)))).add
        ((e3.mul ((e1.add e4).add (e5.neg.add e1.neg))).add
          (e0.mul ((e1.add e4.neg).add (e5.neg.add e1.neg.neg)))))
      ((Expr.two.square.mul (e0.mul e1)).sub ((e2.sub e3).mul (e4.sub e5))) rfl))

/-- Landau's identity over every commutative ring: if `A₀`, `A₁` of size `n` and `B₀`, `B₁` of
size `m` square to the identity, then the square of `A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ - B₁)` is
`4 - [A₀, A₁] ⊗ [B₀, B₁]`. -/
theorem landau_identity (n m : Nat) (A₀ A₁ B₀ B₁ : Nat → Nat → A)
    (hA₀ : IsInvolution r n A₀) (hA₁ : IsInvolution r n A₁)
    (hB₀ : IsInvolution r m B₀) (hB₁ : IsInvolution r m B₁) (i k j l : Nat)
    (hi : Nat.lt i n) (hk : Nat.lt k m) (hj : Nat.lt j n) (hl : Nat.lt l m) :
    r.eqv (pairProduct r n m (landau r A₀ A₁ B₀ B₁) (landau r A₀ A₁ B₀ B₁) i k j l)
      (r.sub (r.mul (r.square r.two) (tensor r (identity r) (identity r) i k j l))
        (tensor r (commutator r n A₀ A₁) (commutator r m B₀ B₁) i k j l)) :=
  landau_entry r law n m A₀ A₁ B₀ B₁ i k j l (identity r i j) (identity r k l)
    (hA₀ i j hi hj) (hA₁ i j hi hj) (hB₀ k l hk hl) (hB₁ k l hk hl)

end Omega.RangeMatrix
