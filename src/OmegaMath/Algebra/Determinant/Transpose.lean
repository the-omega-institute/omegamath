/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Identity

/-!
Omega original.

A matrix and its transpose have the same determinant, over every commutative ring. The determinant
of the transpose is an alternating sum over the columns. As a function of the columns it is linear
in each of them and vanishes at two equal neighbours, so it is a form with the value one at the
identity.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The alternating sum over the listed labels of the weight of a label times the value of `g` at
the list of the other labels. -/
def expandBy {B : Type} (weight : B → A) (g : List B → A) (l : List B) : A :=
  List.rec (motive := fun _ => (List B → A) → A) (fun _ => r.zero)
    (fun b l next g => r.sub (r.mul (weight b) (g l)) (next (fun l => g (.cons b l)))) l g

/-- The determinant of a list of columns on the listed row indices. For no columns it is one for the
empty list of rows and zero otherwise. -/
def columnMinor (l : List (Nat → A)) : List Nat → A :=
  List.rec (motive := fun _ => List Nat → A) (fun labels => List.rec r.one (fun _ _ _ => r.zero)
    labels) (fun v _ next labels => expandBy r v next labels) l

variable {r} (law : r.Laws)
include law

section Labels

variable {B : Type}

/-- The alternating sum respects the relation of the ring in the weights and in the function. -/
theorem expandBy_congr (l : List B) {v w : B → A} (hv : ∀ b, r.eqv (v b) (w b)) :
    ∀ {g h : List B → A}, (∀ k, r.eqv (g k) (h k)) →
      r.eqv (expandBy r v g l) (expandBy r w h l) :=
  fun {g h} => List.rec (motive := fun l => ∀ g h : List B → A, (∀ k, r.eqv (g k) (h k)) →
      r.eqv (expandBy r v g l) (expandBy r w h l)) (fun _ _ _ => law.refl _)
    (fun b l ih _ _ same => law.sub_congr (law.mul_congr (hv b) (same l))
      (ih _ _ (fun k => same (.cons b k)))) l g h

/-- The alternating sum is linear in the function. -/
theorem expandBy_linear (v : B → A) (a b : A) (l : List B) (g h : List B → A) :
    r.eqv (expandBy r v (fun k => r.add (r.mul a (g k)) (r.mul b (h k))) l)
      (r.add (r.mul a (expandBy r v g l)) (r.mul b (expandBy r v h l))) :=
  List.rec (motive := fun l => ∀ g h : List B → A,
      r.eqv (expandBy r v (fun k => r.add (r.mul a (g k)) (r.mul b (h k))) l)
        (r.add (r.mul a (expandBy r v g l)) (r.mul b (expandBy r v h l))))
    (fun _ _ => Polynomial.prove r law (.cons a (.cons b (.nil r))) .zero
      (((x 0).mul .zero).add ((x 1).mul .zero)) rfl)
    (fun i l ih g h => law.trans (law.sub_congr (law.refl _)
        (ih (fun k => g (.cons i k)) (fun k => h (.cons i k))))
      (Polynomial.prove r law (.cons a (.cons b (.cons (v i) (.cons (g l) (.cons (h l)
          (.cons (expandBy r v (fun k => g (.cons i k)) l)
            (.cons (expandBy r v (fun k => h (.cons i k)) l) (.nil r))))))))
        (((x 2).mul (((x 0).mul (x 3)).add ((x 1).mul (x 4)))).sub
          (((x 0).mul (x 5)).add ((x 1).mul (x 6))))
        (((x 0).mul (((x 2).mul (x 3)).sub (x 5))).add
          ((x 1).mul (((x 2).mul (x 4)).sub (x 6)))) rfl)) l g h

/-- The alternating sum is linear in the weights. -/
theorem expandBy_combination (a b : A) (v w : B → A) (l : List B) (g : List B → A) :
    r.eqv (expandBy r (fun i => r.add (r.mul a (v i)) (r.mul b (w i))) g l)
      (r.add (r.mul a (expandBy r v g l)) (r.mul b (expandBy r w g l))) :=
  List.rec (motive := fun l => ∀ g : List B → A,
      r.eqv (expandBy r (fun i => r.add (r.mul a (v i)) (r.mul b (w i))) g l)
        (r.add (r.mul a (expandBy r v g l)) (r.mul b (expandBy r w g l))))
    (fun _ => Polynomial.prove r law (.cons a (.cons b (.nil r))) .zero
      (((x 0).mul .zero).add ((x 1).mul .zero)) rfl)
    (fun i l ih g => law.trans (law.sub_congr (law.refl _) (ih (fun k => g (.cons i k))))
      (Polynomial.prove r law (.cons a (.cons b (.cons (v i) (.cons (w i) (.cons (g l)
          (.cons (expandBy r v (fun k => g (.cons i k)) l)
            (.cons (expandBy r w (fun k => g (.cons i k)) l) (.nil r))))))))
        ((((( x 0).mul (x 2)).add ((x 1).mul (x 3))).mul (x 4)).sub
          (((x 0).mul (x 5)).add ((x 1).mul (x 6))))
        (((x 0).mul (((x 2).mul (x 4)).sub (x 5))).add
          ((x 1).mul (((x 3).mul (x 4)).sub (x 6)))) rfl)) l g

/-- The alternating sum of zeros is zero. -/
theorem expandBy_zero (v : B → A) (l : List B) {g : List B → A} (zero : ∀ k, r.eqv (g k) r.zero) :
    r.eqv (expandBy r v g l) r.zero :=
  List.rec (motive := fun l => ∀ g : List B → A, (∀ k, r.eqv (g k) r.zero) →
      r.eqv (expandBy r v g l) r.zero) (fun _ _ => law.refl _)
    (fun i l ih _ zero => law.trans (law.sub_congr (law.mul_congr (law.refl _) (zero l))
        (ih _ (fun k => zero (.cons i k))))
      (Polynomial.prove r law (.cons (v i) (.nil r)) (((x 0).mul .zero).sub .zero) .zero rfl)) l g
    zero

/-- Taking the alternating sum twice with the same weights gives zero. -/
theorem expandBy_twice (v : B → A) (l : List B) (g : List B → A) :
    r.eqv (expandBy r v (expandBy r v g) l) r.zero :=
  List.rec (motive := fun l => ∀ g : List B → A,
      r.eqv (expandBy r v (expandBy r v g) l) r.zero) (fun _ => law.refl _)
    (fun i l ih g =>
      let next := fun k => g (.cons i k)
      let S := expandBy r v g l
      law.trans (law.sub_congr (law.refl _) (law.trans
          (expandBy_congr law l (fun b => law.refl (v b))
            (h := fun k => r.add (r.mul (v i) (g k)) (r.mul (r.neg r.one) (expandBy r v next k)))
            (fun k => Polynomial.prove r law (.cons (v i) (.cons (g k)
                (.cons (expandBy r v next k) (.nil r))))
              (((x 0).mul (x 1)).sub (x 2)) (((x 0).mul (x 1)).add (Expr.one.neg.mul (x 2))) rfl))
          (law.trans (expandBy_linear law v (v i) (r.neg r.one) l g (expandBy r v next))
            (law.add_congr (law.refl _) (law.mul_congr (law.refl _) (ih next))))))
        (Polynomial.prove r law (.cons (v i) (.cons S (.nil r)))
          (((x 0).mul (x 1)).sub (((x 0).mul (x 1)).add (Expr.one.neg.mul .zero))) .zero rfl)) l g

end Labels

/-- The determinant of a list of columns is a form in the columns. -/
theorem columnMinor_form (labels : List Nat) : Form r (fun l => columnMinor r l labels) :=
  ⟨fun p v w q same => List.rec (motive := fun p => ∀ labels,
        r.eqv (columnMinor r (p.append (.cons v q)) labels)
          (columnMinor r (p.append (.cons w q)) labels))
      (fun labels => expandBy_congr law labels same (fun _ => law.refl _))
      (fun u _ ih labels => expandBy_congr law labels (fun i => law.refl (u i)) ih) p labels,
    fun p a v b w q => List.rec (motive := fun p => ∀ labels,
        r.eqv (columnMinor r (p.append (.cons (combination r a v b w) q)) labels)
          (r.add (r.mul a (columnMinor r (p.append (.cons v q)) labels))
            (r.mul b (columnMinor r (p.append (.cons w q)) labels))))
      (fun labels => expandBy_combination law a b v w labels (columnMinor r q))
      (fun u _ ih labels => law.trans (expandBy_congr law labels (fun i => law.refl (u i)) ih)
        (expandBy_linear law u a b labels _ _)) p labels,
    fun p v q => List.rec (motive := fun p => ∀ labels,
        r.eqv (columnMinor r (p.append (.cons v (.cons v q))) labels) r.zero)
      (fun labels => expandBy_twice law v labels (columnMinor r q))
      (fun u _ ih labels => expandBy_zero law u labels ih) p labels⟩

private theorem expand_eq_expandBy (c : Nat) (e : Nat → Nat → A) (labels : List Nat)
    (g : List (Nat → A) → A) (h : List Nat → A) (same : ∀ k, r.eqv (g (each e k)) (h k)) :
    r.eqv (expand r c g (each e labels)) (expandBy r (fun i => e i c) h labels) :=
  List.rec (motive := fun labels => ∀ (g : List (Nat → A) → A) (h : List Nat → A),
      (∀ k, r.eqv (g (each e k)) (h k)) →
        r.eqv (expand r c g (each e labels)) (expandBy r (fun i => e i c) h labels))
    (fun _ _ _ => law.refl _)
    (fun i l ih g h same => law.sub_congr (law.mul_congr (law.refl _) (same l))
      (ih (fun k => g (.cons (e i) k)) (fun k => h (.cons i k))
        (fun k => same (.cons i k)))) labels g h same

/-- The determinant of a list of columns on listed row indices is the determinant of the array with
these columns. -/
theorem minor_eq_columnMinor (m : Nat → Nat → A) (n c : Nat) (labels : List Nat) :
    r.eqv (minor r n c (each (fun i j => m j i) labels))
      (columnMinor r (rowsFrom n c m) labels) :=
  Nat.rec (motive := fun n => ∀ c labels,
      r.eqv (minor r n c (each (fun i j => m j i) labels))
        (columnMinor r (rowsFrom n c m) labels))
    (fun _ labels => List.casesOn (motive := fun labels =>
        r.eqv (minor r Nat.zero c (each (fun i j => m j i) labels))
          (columnMinor r .nil labels)) labels (law.refl _) (fun _ _ => law.refl _))
    (fun _ ih c labels => expand_eq_expandBy law c (fun i j => m j i) labels _ _ (ih c.succ))
    n c labels

/-- The determinant of the transpose is the value at the columns of the form given by the row
indices below `n`. -/
private theorem det_transpose_eq (n : Nat) (m : Nat → Nat → A) :
    r.eqv (det r n (fun i j => m j i))
      (columnMinor r (rowsFrom n Nat.zero m) (rowsFrom n Nat.zero (fun i => i))) :=
  Eq.subst (motive := fun l => r.eqv (minor r n Nat.zero l)
      (columnMinor r (rowsFrom n Nat.zero m) (rowsFrom n Nat.zero (fun i => i))))
    (each_rowsFrom (fun i j => m j i) n Nat.zero (fun i => i))
    (minor_eq_columnMinor law m n Nat.zero (rowsFrom n Nat.zero (fun i => i)))

/-- A square matrix and its transpose have the same determinant. -/
theorem det_transpose (n : Nat) (m : Nat → Nat → A) :
    r.eqv (det r n (fun i j => m j i)) (det r n m) :=
  let labels := rowsFrom n Nat.zero (fun i => i)
  let cut := fun i => combine r n Nat.zero (identity r) (m i)
  have one : r.eqv (columnMinor r (rowsFrom n Nat.zero (identity r)) labels) r.one :=
    law.trans (law.symm (det_transpose_eq law n (identity r)))
      (law.trans (det_congr law n (fun i j _ _ => rel_of_eq law (pick_comm _ _ j i)))
        (det_identity law n))
  law.trans (det_congr law n (fun i j hi _ => law.symm
      (combine_identity law n Nat.zero i (m j) (Nat.zero_le i)
        (Nat.lt_of_lt_of_eq hi (Nat.zero_add _).symm))))
    (law.trans (det_transpose_eq law n cut)
      (law.trans ((columnMinor_form law labels).unique law n Nat.zero Nat.zero m)
        (law.trans (law.mul_congr (law.refl _) one) (law.mul_one _))))

end Omega.Determinant
