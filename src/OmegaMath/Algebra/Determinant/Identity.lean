/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Product
public import OmegaMath.Algebra.BigOperators.RangeRing
public import OmegaMath.Matrix.LandauIdentity
public import OmegaInit.Data.Nat.Basic

/-!
Omega original.

The identity matrix has determinant one. Together with linearity in the rows and the vanishing at
two equal rows this determines the determinant: every form takes at the rows of a matrix the value
of the determinant times its value at the identity. So the determinant depends only on the entries
inside the square. A row can be replaced by another one, and the determinant is linear in the new
row.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr)

/-- The value `same` when the two indices are equal and the value `other` when they are not. With
one and zero these are the entries of the identity matrix. -/
def pick {B : Type} (same other : B) (i j : Nat) : B := Bool.rec other same (Nat.beq i j)

/-- At equal indices the first value is chosen. -/
theorem pick_self {B : Type} (same other : B) (i : Nat) : Eq (pick same other i i) same :=
  Nat.rec (motive := fun i => Eq (pick same other i i) same) rfl (fun _ ih => ih) i

/-- At different indices the second value is chosen. -/
theorem pick_ne {B : Type} (same other : B) {i j : Nat} (h : Not (Eq i j)) :
    Eq (pick same other i j) other :=
  Nat.rec (motive := fun i => ∀ j : Nat, Not (Eq i j) → Eq (pick same other i j) other)
    (fun j => Nat.casesOn (motive := fun j => Not (Eq Nat.zero j) →
        Eq (pick same other Nat.zero j) other) j
      (fun h => False.elim (h rfl)) (fun _ _ => rfl))
    (fun i ih j => Nat.casesOn (motive := fun j => Not (Eq i.succ j) →
        Eq (pick same other i.succ j) other) j
      (fun _ => rfl) (fun j h => ih j (fun e => h (congrArg Nat.succ e)))) i j h

/-- The choice does not depend on the order of the indices. -/
theorem pick_comm {B : Type} (same other : B) (i j : Nat) :
    Eq (pick same other i j) (pick same other j i) :=
  Nat.rec (motive := fun i => ∀ j : Nat, Eq (pick same other i j) (pick same other j i))
    (fun j => Nat.casesOn (motive := fun j =>
        Eq (pick same other Nat.zero j) (pick same other j Nat.zero)) j rfl (fun _ => rfl))
    (fun i ih j => Nat.casesOn (motive := fun j =>
        Eq (pick same other i.succ j) (pick same other j i.succ)) j rfl (fun j => ih j)) i j

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} (law : r.Laws)
include law

/-- Equal elements are related. -/
theorem rel_of_eq {a b : A} (e : Eq a b) : r.eqv a b :=
  Eq.subst (motive := r.eqv a) e (law.refl a)

/-- The diagonal entries of the identity matrix are one. -/
theorem identity_self (i : Nat) : r.eqv (identity r i i) r.one :=
  rel_of_eq law (RangeMatrix.identity_self r i)

/-- The other entries of the identity matrix are zero. -/
theorem identity_ne {i j : Nat} (h : Not (Eq i j)) : r.eqv (identity r i j) r.zero :=
  rel_of_eq law (RangeMatrix.identity_of_ne r h)

/-! ### Sums over a range of indices -/

/-- Sums whose terms agree on the range agree. -/
theorem sumFrom_congr (n a : Nat) (f g : Nat → A)
    (same : ∀ i, Nat.le a i → Nat.lt i (a.add n) → r.eqv (f i) (g i)) :
    r.eqv (sumFrom r n a f) (sumFrom r n a g) :=
  Nat.rec (motive := fun n => ∀ a,
      (∀ i, Nat.le a i → Nat.lt i (a.add n) → r.eqv (f i) (g i)) →
        r.eqv (sumFrom r n a f) (sumFrom r n a g)) (fun _ _ => law.refl _)
    (fun n ih a same => law.add_congr (same a (Nat.le_refl a)
        (Nat.lt_add_of_pos_right (Nat.succ_pos n)))
      (ih a.succ (fun i hi hi' => same i (Nat.le_of_succ_le hi)
        (Nat.lt_of_lt_of_eq hi' (Nat.succ_add _ _))))) n a same

/-- A sum of zeros is zero. -/
theorem sumFrom_eq_zero (n a : Nat) (f : Nat → A)
    (zero : ∀ i, Nat.le a i → Nat.lt i (a.add n) → r.eqv (f i) r.zero) :
    r.eqv (sumFrom r n a f) r.zero :=
  Nat.rec (motive := fun n => ∀ a,
      (∀ i, Nat.le a i → Nat.lt i (a.add n) → r.eqv (f i) r.zero) →
        r.eqv (sumFrom r n a f) r.zero) (fun _ _ => law.refl _)
    (fun n ih a zero => law.trans (law.add_congr (zero a (Nat.le_refl a)
        (Nat.lt_add_of_pos_right (Nat.succ_pos n)))
      (ih a.succ (fun i hi hi' => zero i (Nat.le_of_succ_le hi)
        (Nat.lt_of_lt_of_eq hi' (Nat.succ_add _ _)))))
      (law.add_zero _)) n a zero

/-- A sum with a single nonzero term is this term. -/
theorem sumFrom_single (n a k : Nat) (f : Nat → A) (lower : Nat.le a k)
    (upper : Nat.lt k (a.add n)) (zero : ∀ i, Not (Eq i k) → r.eqv (f i) r.zero) :
    r.eqv (sumFrom r n a f) (f k) :=
  Nat.rec (motive := fun n => ∀ a, Nat.le a k → Nat.lt k (a.add n) →
      r.eqv (sumFrom r n a f) (f k))
    (fun _ lower upper => False.elim (Nat.lt_irrefl k (Nat.le_trans upper lower)))
    (fun n ih a lower upper => (Nat.eq_or_lt_of_le lower).elim
      (fun e => law.trans (law.add_congr (rel_of_eq law (congrArg f e))
          (sumFrom_eq_zero law n a.succ f (fun i hi _ => zero i (fun e' =>
            Nat.lt_irrefl a (Eq.subst (motive := Nat.lt a) (e'.trans e.symm) hi)))))
        (law.add_zero _))
      (fun l => law.trans (law.add_congr
          (zero a (fun e => Nat.lt_irrefl a (Eq.subst (motive := Nat.lt a) e.symm l)))
          (ih a.succ l
            (Nat.lt_of_lt_of_eq upper (Nat.succ_add _ _).symm))) (law.zero_add _))) n a lower upper

/-- Summing over the indices from the first one on agrees with summing up to the last one. -/
theorem sumFrom_eq_sumRange (n : Nat) (f : Nat → A) :
    r.eqv (sumFrom r n Nat.zero f) (sumRange r.zero r.add f n) :=
  have general : ∀ n a : Nat, r.eqv (sumFrom r n a f)
      (sumRange r.zero r.add (fun i => f (a.add i)) n) := fun n =>
    Nat.rec (motive := fun n => ∀ a, r.eqv (sumFrom r n a f)
        (sumRange r.zero r.add (fun i => f (a.add i)) n)) (fun _ => law.refl _)
      (fun n ih a => law.trans (law.add_congr (law.refl _) (law.trans (ih a.succ)
          (RangeRing.sum_congr r law _ (fun i => f (a.add i.succ))
            (fun i => rel_of_eq law (congrArg f (Nat.succ_add a i))) n)))
        (law.symm (RangeRing.sum_succ_head r law (fun i => f (a.add i)) n))) n
  law.trans (general n Nat.zero) (RangeRing.sum_congr r law _ f
    (fun i => rel_of_eq law (congrArg f (Nat.zero_add i))) n)

/-! ### The identity matrix and the uniqueness of forms -/

/-- On the listed columns a row is the combination of the rows of the identity matrix with the
entries of the row as coefficients. -/
theorem combine_identity (n c k : Nat) (v : Nat → A) (lower : Nat.le c k)
    (upper : Nat.lt k (c.add n)) : r.eqv (combine r n c (identity r) v k) (v k) :=
  law.trans (sumFrom_single law n c k (fun j => r.mul (v j) (identity r j k)) lower upper
      (fun _ h => law.trans (law.mul_congr (law.refl _) (identity_ne law h)) (law.mul_zero _)))
    (law.trans (law.mul_congr (law.refl _) (identity_self law k)) (law.mul_one _))

/-- The determinant of the identity matrix is one. -/
theorem minor_identity (n c : Nat) : r.eqv (minor r n c (rowsFrom n c (identity r))) r.one :=
  Nat.rec (motive := fun n => ∀ c, r.eqv (minor r n c (rowsFrom n c (identity r))) r.one)
    (fun _ => law.refl _)
    (fun n ih c => law.trans (law.sub_congr (law.mul_congr (identity_self law c) (ih c.succ))
        (expand_of_column_zero r law c n c.succ (identity r) (fun _ hi => identity_ne law (fun e =>
          Nat.lt_irrefl c (Eq.subst (motive := Nat.lt c) e hi))) _))
      (Polynomial.prove r law (.nil r) ((Expr.one.mul .one).sub .zero) .one rfl)) n c

/-- The determinant of the identity matrix of any size is one. -/
theorem det_identity (n : Nat) : r.eqv (det r n (identity r)) r.one := minor_identity law n Nat.zero

/-- Every form takes at the rows of a square matrix, cut off outside of the square, the value of
the determinant times its value at the rows of the identity matrix. -/
theorem Form.unique {g : List (Nat → A) → A} (h : Form r g) (n c a : Nat) (m : Nat → Nat → A) :
    r.eqv (g (rowsFrom n a (fun i => Determinant.combine r n c (identity r) (m i))))
      (r.mul (minor r n c (rowsFrom n a m)) (g (rowsFrom n c (identity r)))) :=
  Eq.subst (motive := fun l => r.eqv (g l)
      (r.mul (minor r n c (rowsFrom n a m)) (g (rowsFrom n c (identity r)))))
    (each_rowsFrom (Determinant.combine r n c (identity r)) n a m)
    ((h.combine r law (identity r) n c (rowsFrom n a m)).right (length_rowsFrom n a m))

/-- Listed rows that agree in the ring give the same value of a form. -/
theorem Form.rows_congr_range (n a : Nat) (m m' : Nat → Nat → A)
    (same : ∀ i, Nat.le a i → Nat.lt i (a.add n) → ∀ j, r.eqv (m i j) (m' i j))
    {g : List (Nat → A) → A} (h : Form r g) :
    r.eqv (g (rowsFrom n a m)) (g (rowsFrom n a m')) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A), Form r g →
      (∀ i, Nat.le a i → Nat.lt i (a.add n) → ∀ j, r.eqv (m i j) (m' i j)) →
        r.eqv (g (rowsFrom n a m)) (g (rowsFrom n a m')))
    (fun _ _ _ _ => law.refl _)
    (fun n ih a _ h same => law.trans
      (h.congr .nil _ _ _ (same a (Nat.le_refl a) (Nat.lt_add_of_pos_right (Nat.succ_pos n))))
      (ih a.succ _ (h.cons r (m' a)) (fun i hi hi' =>
        same i (Nat.le_of_succ_le hi) (Nat.lt_of_lt_of_eq hi' (Nat.succ_add _ _))))) n a g h same

/-- The determinant of the listed rows on the listed columns depends only on the entries in these
rows and columns. -/
theorem minor_congr_entries (n c a : Nat) (m m' : Nat → Nat → A)
    (same : ∀ i, Nat.le a i → Nat.lt i (a.add n) → ∀ j, Nat.le c j → Nat.lt j (c.add n) →
      r.eqv (m i j) (m' i j)) :
    r.eqv (minor r n c (rowsFrom n a m)) (minor r n c (rowsFrom n a m')) :=
  have form := minor_form r law n c
  have cut : ∀ m : Nat → Nat → A, r.eqv
      (minor r n c (rowsFrom n a (fun i => combine r n c (identity r) (m i))))
      (minor r n c (rowsFrom n a m)) := fun m =>
    law.trans (form.unique law n c a m)
      (law.trans (law.mul_congr (law.refl _) (minor_identity law n c)) (law.mul_one _))
  law.trans (law.symm (cut m)) (law.trans (form.rows_congr_range law n a _ _
    (fun i hi hi' _ => sumFrom_congr law n c _ _ (fun j hj hj' =>
      law.mul_congr (same i hi hi' j hj hj') (law.refl _)))) (cut m'))

/-- The determinant of size `n` depends only on the entries with both indices below `n`. -/
theorem det_congr (n : Nat) {m m' : Nat → Nat → A}
    (same : ∀ i j, Nat.lt i n → Nat.lt j n → r.eqv (m i j) (m' i j)) :
    r.eqv (det r n m) (det r n m') :=
  minor_congr_entries law n Nat.zero Nat.zero m m' (fun i _ hi j _ hj =>
    same i j (Nat.lt_of_lt_of_eq hi (Nat.zero_add _)) (Nat.lt_of_lt_of_eq hj (Nat.zero_add _)))

end Omega.Determinant
