/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Identity
public import OmegaMath.Matrix.RangeMatrix

/-!
Omega original.

The adjugate matrix over any commutative ring and for every size. Its entry at `(i, j)` is the
determinant of the matrix with the row `j` replaced by the row `i` of the identity matrix. The
product of a matrix with its adjugate is the determinant times the identity matrix.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr Variables)

/-- The array with the row `k` replaced by the row `v`. -/
def replaceRow {B : Type} (k : Nat) (v : B) (m : Nat → B) (i : Nat) : B := pick v (m i) k i

/-- The new row stands at its place. -/
theorem replaceRow_self {B : Type} (k : Nat) (v : B) (m : Nat → B) :
    Eq (replaceRow k v m k) v := pick_self v (m k) k

/-- The other rows are unchanged. -/
theorem replaceRow_ne {B : Type} (v : B) (m : Nat → B) {k i : Nat} (h : Not (Eq k i)) :
    Eq (replaceRow k v m i) (m i) := pick_ne v (m i) h

/-- Lists of rows that are equal from the first index on are equal. -/
theorem rowsFrom_congr {B : Type} (n a : Nat) (m m' : Nat → B)
    (same : ∀ i, Nat.le a i → Eq (m i) (m' i)) : Eq (rowsFrom n a m) (rowsFrom n a m') :=
  Nat.rec (motive := fun n => ∀ a : Nat, (∀ i, Nat.le a i → Eq (m i) (m' i)) →
      Eq (rowsFrom n a m) (rowsFrom n a m')) (fun _ _ => rfl)
    (fun _ ih a same => (congrArg (fun v => List.cons v _) (same a (Nat.le_refl a))).trans
      (congrArg (List.cons (m' a)) (ih a.succ (fun i hi => same i (Nat.le_of_succ_le hi)))))
    n a same

/-- Replacing the first listed row changes the head of the list only. -/
theorem rowsFrom_replace_head {B : Type} (n a : Nat) (v : B) (m : Nat → B) :
    Eq (rowsFrom n.succ a (replaceRow a v m)) (.cons v (rowsFrom n a.succ m)) :=
  (congrArg (fun u => List.cons u _) (replaceRow_self a v m)).trans
    (congrArg (List.cons v) (rowsFrom_congr n a.succ _ m (fun _ hi => replaceRow_ne v m (fun e =>
      Nat.lt_irrefl a (Eq.subst (motive := Nat.lt a) e.symm hi)))))

/-- Replacing a listed row after the first one leaves the head of the list. -/
theorem rowsFrom_replace_tail {B : Type} (n a k : Nat) (h : Nat.lt a k) (v : B) (m : Nat → B) :
    Eq (rowsFrom n.succ a (replaceRow k v m))
      (.cons (m a) (rowsFrom n a.succ (replaceRow k v m))) :=
  congrArg (fun u => List.cons u (rowsFrom n a.succ (replaceRow k v m)))
    (replaceRow_ne v m (fun e => Nat.lt_irrefl a (Eq.subst (motive := Nat.lt a) e h)))

/-- A listed row has a fixed place in the list, whatever row is put there. -/
theorem rowsFrom_replace {B : Type} (n a k : Nat) (lower : Nat.le a k) (upper : Nat.lt k (a.add n))
    (m : Nat → B) : Exists fun p : List B => Exists fun q : List B =>
      ∀ v, Eq (rowsFrom n a (replaceRow k v m)) (p.append (.cons v q)) :=
  Nat.rec (motive := fun n => ∀ a, Nat.le a k → Nat.lt k (a.add n) →
      Exists fun p : List B => Exists fun q : List B =>
        ∀ v, Eq (rowsFrom n a (replaceRow k v m)) (p.append (.cons v q)))
    (fun _ lower upper => False.elim (Nat.lt_irrefl k (Nat.le_trans upper lower)))
    (fun n ih a lower upper => (Nat.eq_or_lt_of_le lower).elim
      (fun e => ⟨.nil, rowsFrom n a.succ m, fun v => Eq.subst (motive := fun k =>
        Eq (rowsFrom n.succ a (replaceRow k v m)) (.cons v (rowsFrom n a.succ m))) e
          (rowsFrom_replace_head n a v m)⟩)
      (fun l =>
        let ⟨p, q, h⟩ := ih a.succ l (Nat.lt_of_lt_of_eq upper (Nat.succ_add _ _).symm)
        ⟨.cons (m a) p, q, fun v => (rowsFrom_replace_tail n a k l v m).trans
          (congrArg (List.cons (m a)) (h v))⟩)) n a lower upper

/-- Replacing a row by itself changes nothing. -/
theorem replaceRow_same {B : Type} (k : Nat) (m : Nat → B) (i : Nat) :
    Eq (replaceRow k (m k) m i) (m i) :=
  (Nat.lt_trichotomy k i).elim
    (fun h => replaceRow_ne (m k) m (fun e => Nat.lt_irrefl i
      (Eq.subst (motive := fun t => Nat.lt t i) e h)))
    (fun h => h.elim (fun e => Eq.subst (motive := fun t => Eq (replaceRow k (m k) m t) (m t)) e
        (replaceRow_self k (m k) m))
      (fun h => replaceRow_ne (m k) m (fun e => Nat.lt_irrefl i
        (Eq.subst (motive := Nat.lt i) e h))))

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The adjugate of a matrix of size `n`. The entry at `(i, j)` is the determinant of the matrix
with the row `j` replaced by the row `i` of the identity matrix. -/
def adjugate (n : Nat) (m : Nat → Nat → A) (i j : Nat) : A :=
  det r n (replaceRow j (identity r i) m)

variable {r} (law : r.Laws)
include law

/-! ### Linearity in one row -/

/-- A form vanishes when one of the rows is zero. -/
theorem Form.zero_row {g : List (Nat → A) → A} (h : Form r g) (p q : List (Nat → A)) :
    r.eqv (g (p.append (.cons (fun _ => r.zero) q))) r.zero :=
  let z : Nat → A := fun _ => r.zero
  law.trans (h.congr p z (combination r r.zero z r.zero z) q
      (fun _ => Polynomial.prove r law (.nil r) .zero
        ((Expr.zero.mul .zero).add (Expr.zero.mul .zero)) rfl))
    (law.trans (h.linear p r.zero z r.zero z q)
      (Polynomial.prove r law (.cons (g (p.append (.cons z q))) (.nil r))
        ((Expr.zero.mul (x 0)).add (Expr.zero.mul (x 0))) .zero rfl))

/-- The value of a form at a combination of rows, put at one place, is the combination of the
values. -/
theorem Form.slot_combine {g : List (Nat → A) → A} (h : Form r g) (p q : List (Nat → A))
    (n c : Nat) (w : Nat → Nat → A) (v : Nat → A) :
    r.eqv (g (p.append (.cons (Determinant.combine r n c w v) q)))
      (sumFrom r n c (fun j => r.mul (v j) (g (p.append (.cons (w j) q))))) :=
  Nat.rec (motive := fun n => ∀ c,
      r.eqv (g (p.append (.cons (Determinant.combine r n c w v) q)))
        (sumFrom r n c (fun j => r.mul (v j) (g (p.append (.cons (w j) q))))))
    (fun _ => h.zero_row law p q)
    (fun n ih c => law.trans
      (h.congr p _ (combination r (v c) (w c) r.one (Determinant.combine r n c.succ w v)) q
        (fun _ => law.add_congr (law.refl _) (law.symm (law.one_mul _))))
      (law.trans (h.linear p (v c) (w c) r.one (Determinant.combine r n c.succ w v) q)
        (law.add_congr (law.refl _) (law.trans (law.one_mul _) (ih c.succ))))) n c

/-- A form vanishes when two of the listed rows are equal. -/
theorem Form.equal_rows {g : List (Nat → A) → A} (h : Form r g) (n a i k : Nat)
    (m : Nat → Nat → A) (lower : Nat.le a i) (less : Nat.lt i k) (upper : Nat.lt k (a.add n))
    (same : Eq (m i) (m k)) : r.eqv (g (rowsFrom n a m)) r.zero :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A), Form r g → Nat.le a i →
      Nat.lt k (a.add n) → r.eqv (g (rowsFrom n a m)) r.zero)
    (fun _ _ _ lower upper => False.elim (Nat.lt_irrefl k (Nat.le_trans upper
      (Nat.le_trans lower (Nat.le_of_succ_le less)))))
    (fun n ih a g h lower upper => (Nat.eq_or_lt_of_le lower).elim
      (fun e =>
        have after : Nat.le a.succ k := Eq.subst (motive := fun t => Nat.lt t k) e.symm less
        let ⟨p, q, place⟩ := rowsFrom_replace n a.succ k after
            (Nat.lt_of_lt_of_eq upper (Nat.succ_add _ _).symm) m
        have tail : Eq (rowsFrom n a.succ m) (p.append (.cons (m a) q)) :=
          (rowsFrom_congr n a.succ _ m (fun j _ => replaceRow_same k m j)).symm.trans
            ((place (m k)).trans (congrArg (fun v => p.append (.cons v q))
              (same.symm.trans (congrArg m e.symm))))
        Eq.subst (motive := fun l => r.eqv (g (.cons (m a) l)) r.zero) tail.symm
          (h.kills r law (m a) p q))
      (fun l => ih a.succ _ (h.cons r (m a)) l
          (Nat.lt_of_lt_of_eq upper (Nat.succ_add _ _).symm))) n a g h lower upper

/-- Putting the row `i` of a matrix at the place of the row `k` gives the determinant for `i = k`
and zero otherwise. -/
theorem det_replaceRow (n : Nat) (m : Nat → Nat → A) {i k : Nat} (hi : Nat.lt i n)
    (hk : Nat.lt k n) :
    r.eqv (det r n (replaceRow k (m i) m)) (r.mul (det r n m) (identity r i k)) :=
  have form := minor_form r law n Nat.zero
  let m' := replaceRow k (m i) m
  have vanish : Not (Eq k i) → Eq (m' i) (m' k) := fun h =>
    (replaceRow_ne (m i) m h).trans (replaceRow_self k (m i) m).symm
  have other : Not (Eq i k) → r.eqv (det r n m') r.zero →
      r.eqv (det r n m') (r.mul (det r n m) (identity r i k)) := fun h z =>
    law.trans z (law.symm (law.trans (law.mul_congr (law.refl _) (identity_ne law h))
      (law.mul_zero _)))
  (Nat.lt_trichotomy i k).elim
    (fun l =>
      have ne : Not (Eq i k) := fun e => Nat.lt_irrefl k
        (Eq.subst (motive := fun t => Nat.lt t k) e l)
      other ne (form.equal_rows law n Nat.zero i k m' (Nat.zero_le i) l
        (Nat.lt_of_lt_of_eq hk (Nat.zero_add _).symm)
        (vanish (fun e => ne e.symm))))
    (fun h => h.elim
      (fun e => Eq.subst (motive := fun t => r.eqv (det r n (replaceRow t (m i) m))
          (r.mul (det r n m) (identity r i t))) e
        (law.trans (rel_of_eq law (congrArg (minor r n Nat.zero)
            (rowsFrom_congr n Nat.zero _ m (fun j _ => replaceRow_same i m j))))
          (law.symm (law.trans (law.mul_congr (law.refl _) (identity_self law i))
            (law.mul_one _)))))
      (fun l =>
        have ne : Not (Eq i k) := fun e => Nat.lt_irrefl k (Eq.subst (motive := Nat.lt k) e l)
        other ne (form.equal_rows law n Nat.zero k i m' (Nat.zero_le k) l
          (Nat.lt_of_lt_of_eq hi (Nat.zero_add _).symm)
          (vanish (fun e => ne e.symm)).symm)))

/-- The determinant with the row `k` replaced by `v` is the sum of the entries of `v` times the
entries of the column `k` of the adjugate. -/
theorem det_replaceRow_eq_sum (n k : Nat) (hk : Nat.lt k n) (v : Nat → A) (m : Nat → Nat → A) :
    r.eqv (det r n (replaceRow k v m))
      (sumFrom r n Nat.zero (fun j => r.mul (v j) (adjugate r n m j k))) :=
  let ⟨p, q, place⟩ := rowsFrom_replace n Nat.zero k (Nat.zero_le k)
      (Nat.lt_of_lt_of_eq hk (Nat.zero_add _).symm) m
  let g := minor r n Nat.zero
  let cut := combine r n Nat.zero (identity r) v
  have read : ∀ u, r.eqv (det r n (replaceRow k u m)) (g (p.append (.cons u q))) := fun u =>
    rel_of_eq law (congrArg g (place u))
  have inside : r.eqv (det r n (replaceRow k v m)) (det r n (replaceRow k cut m)) :=
    det_congr law n (fun i j _ hj => (Nat.lt_trichotomy k i).elim
      (fun h => unchanged (fun e => Nat.lt_irrefl i (Eq.subst (motive := fun t => Nat.lt t i) e h)))
      (fun h => h.elim
        (fun e => Eq.subst (motive := fun t =>
            r.eqv (replaceRow k v m t j) (replaceRow k cut m t j)) e
          (law.trans (at_row v j) (law.trans (law.symm (combine_identity law n Nat.zero j v
            (Nat.zero_le j) (Nat.lt_of_lt_of_eq hj (Nat.zero_add _).symm)))
          (law.symm (at_row cut j)))))
        (fun h => unchanged (fun e => Nat.lt_irrefl i (Eq.subst (motive := Nat.lt i) e h)))))
  law.trans inside (law.trans (read cut)
    (law.trans ((minor_form r law n Nat.zero).slot_combine law p q n Nat.zero (identity r) v)
      (sumFrom_congr law n Nat.zero _ _ (fun j _ _ =>
        law.mul_congr (law.refl _) (law.symm (read (identity r j)))))))
where
  at_row (v : Nat → A) (j : Nat) : r.eqv (replaceRow k v m k j) (v j) :=
    rel_of_eq law (congrArg (fun u => u j) (replaceRow_self k v m))
  unchanged {v w : Nat → A} {i j : Nat} (h : Not (Eq k i)) :
      r.eqv (replaceRow k v m i j) (replaceRow k w m i j) :=
    rel_of_eq law (congrArg (fun u => u j)
      ((replaceRow_ne v m h).trans (replaceRow_ne w m h).symm))

/-- The product of a matrix and its adjugate is the determinant times the identity matrix. -/
theorem product_adjugate (n : Nat) (m : Nat → Nat → A) {i k : Nat} (hi : Nat.lt i n)
    (hk : Nat.lt k n) :
    r.eqv (RangeMatrix.product r n m (adjugate r n m) i k)
      (r.mul (det r n m) (identity r i k)) :=
  law.trans (law.symm (sumFrom_eq_sumRange law n (fun j => r.mul (m i j) (adjugate r n m j k))))
    (law.trans (law.symm (det_replaceRow_eq_sum law n k hk (m i) m)) (det_replaceRow law n m hi hk))

end Omega.Determinant
