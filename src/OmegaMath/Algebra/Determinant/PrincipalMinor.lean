/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.List.Lemmas
public import OmegaMath.Algebra.Determinant.CharacteristicPolynomial

/-!
Omega original.

Principal minors as determinants of smaller matrices. If the row `t` of a matrix is the row `t` of
the identity matrix, then the determinant does not change when the row and the column with the index
`t` are removed. Hence the coefficients of the characteristic polynomial are, up to the sign, the
sums of the determinants of the matrices that remain when rows and columns with the same indices are
removed.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open RangeMatrix (identity)
open Polynomial (Expr)

private def x (i : Nat) : Expr := .var i

/-- The index with the number `i` among all indices except `t`. -/
def skip (t i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) Nat.succ
    (fun _ next i => Nat.casesOn i Nat.zero (fun i => (next i).succ)) t i

/-- Indices before the removed one keep their number. -/
theorem skip_of_lt {t i : Nat} (h : Nat.lt i t) : Eq (skip t i) i :=
  Nat.rec (motive := fun t => ∀ i, Nat.lt i t → Eq (skip t i) i)
    (fun _ h => False.elim (Nat.not_succ_le_zero _ h))
    (fun t ih i => Nat.casesOn (motive := fun i => Nat.lt i t.succ → Eq (skip t.succ i) i) i
      (fun _ => rfl) (fun i h => congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ h)))) t i h

/-- Indices after the removed one are moved by one. -/
theorem skip_of_le {t i : Nat} (h : Nat.le t i) : Eq (skip t i) i.succ :=
  Nat.rec (motive := fun t => ∀ i, Nat.le t i → Eq (skip t i) i.succ) (fun _ _ => rfl)
    (fun t ih i => Nat.casesOn (motive := fun i => Nat.le t.succ i → Eq (skip t.succ i) i.succ) i
      (fun h => False.elim (Nat.not_succ_le_zero _ h))
      (fun i h => congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ h)))) t i h

/-- Without the index `t` an index below `n` becomes one below `n + 1`. -/
theorem skip_lt {t n i : Nat} (h : Nat.lt i n) : Nat.lt (skip t i) n.succ :=
  (Nat.lt_or_ge i t).elim
    (fun l => Eq.subst (motive := fun k => Nat.lt k n.succ) (skip_of_lt l).symm (Nat.le.step h))
    (fun g => Eq.subst (motive := fun k => Nat.lt k n.succ) (skip_of_le g).symm
      (Nat.succ_le_succ h))

/-- The matrix without the row and the column `t`. -/
def removeIndex {B : Type} (t : Nat) (m : Nat → Nat → B) (i j : Nat) : B := m (skip t i) (skip t j)

private theorem removeIndex_pick {B : Type} (a b : B) (t : Nat) :
    ∀ i j, Eq (removeIndex t (pick a b) i j) (pick a b i j) :=
  Nat.rec (motive := fun t => ∀ i j, Eq (removeIndex t (pick a b) i j) (pick a b i j))
    (fun _ _ => rfl)
    (fun _ ih i j => Nat.casesOn (motive := fun i => Eq (removeIndex _ (pick a b) i j)
        (pick a b i j)) i (Nat.casesOn (motive := fun j => Eq (removeIndex _ (pick a b) Nat.zero j)
        (pick a b Nat.zero j)) j rfl (fun _ => rfl))
      (fun i => Nat.casesOn (motive := fun j => Eq (removeIndex _ (pick a b) i.succ j)
        (pick a b i.succ j)) j rfl (fun j => ih i j))) t

/-- Two lists of the same length with related members at the same places. -/
inductive RowsRelated {B C : Type} (R : B → C → Prop) : List B → List C → Prop
  | nil : RowsRelated R .nil .nil
  | cons {v : B} {w : C} {l : List B} {k : List C} :
      R v w → RowsRelated R l k → RowsRelated R (.cons v l) (.cons w k)

private theorem RowsRelated.append {B C : Type} {R : B → C → Prop} {p q : List B} {p' q' : List C}
    (h : RowsRelated R p p') (h' : RowsRelated R q q') :
    RowsRelated R (p.append q) (p'.append q') :=
  RowsRelated.rec (motive := fun p p' _ => RowsRelated R (p.append q) (p'.append q')) h'
    (fun e _ ih => .cons e ih) h

private theorem RowsRelated.mono {B C : Type} {R S : B → C → Prop} (f : ∀ v w, R v w → S v w)
    {l : List B} {k : List C} (h : RowsRelated R l k) : RowsRelated S l k :=
  RowsRelated.rec (motive := fun l k _ => RowsRelated S l k) .nil
    (fun e _ ih => .cons (f _ _ e) ih) h

private theorem RowsRelated.same {B : Type} {R : B → B → Prop} (f : ∀ v, R v v) (l : List B) :
    RowsRelated R l l :=
  List.rec (motive := fun l => RowsRelated R l l) .nil (fun v _ ih => .cons (f v) ih) l

private theorem RowsRelated.rowsFrom {B C : Type} {R : B → C → Prop} {m : Nat → B} {m' : Nat → C}
    (n : Nat) : ∀ a a', (∀ i, Nat.lt i n → R (m (a.add i)) (m' (a'.add i))) →
      RowsRelated R (rowsFrom n a m) (rowsFrom n a' m') :=
  Nat.rec (motive := fun n => ∀ a a', (∀ i, Nat.lt i n → R (m (a.add i)) (m' (a'.add i))) →
      RowsRelated R (Determinant.rowsFrom n a m) (Determinant.rowsFrom n a' m')) (fun _ _ _ => .nil)
    (fun n ih a a' h => .cons (h Nat.zero (Nat.succ_le_succ (Nat.zero_le n)))
      (ih a.succ a'.succ (fun i hi => Eq.subst (motive := fun k => R (m k) (m' (a'.succ.add i)))
        (Nat.succ_add a i).symm (Eq.subst (motive := fun k => R (m (a.add i).succ) (m' k))
          (Nat.succ_add a' i).symm (h i.succ (Nat.succ_le_succ hi)))))) n

private theorem rowsFrom_snoc {B : Type} (m : Nat → B) (l : List B) (t : Nat) :
    ∀ a, Eq ((rowsFrom t a m).append (.cons (m (a.add t)) l)) ((rowsFrom t.succ a m).append l) :=
  Nat.rec (motive := fun t => ∀ a,
      Eq ((rowsFrom t a m).append (.cons (m (a.add t)) l)) ((rowsFrom t.succ a m).append l))
    (fun _ => rfl) (fun t ih a => congrArg (List.cons (m a))
      (Eq.subst (motive := fun k => Eq ((rowsFrom t a.succ m).append (.cons (m k) l))
        ((rowsFrom t.succ a.succ m).append l)) (Nat.succ_add a t) (ih a.succ))) t

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The power `(-1) ^ t`. -/
private def sign (t : Nat) : A := Nat.rec (motive := fun _ => A) r.one (fun _ s => r.neg s) t

/-- The sum of the determinants of all matrices that remain when `k` of the indices `t, …, t+n-1` of
the matrix `m` of size `t + n` are removed, each with its row and its column. -/
def removedSum (n t k : Nat) (m : Nat → Nat → A) : A :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Nat → A) → A)
    (fun t k m => Nat.rec (motive := fun _ => A) (det r t m) (fun _ _ => r.zero) k)
    (fun _ next t k m => Nat.rec (motive := fun _ => A) (next t.succ Nat.zero m)
      (fun k _ => r.add (next t k (removeIndex t m)) (next t.succ k.succ m)) k) n t k m

/-- The second row has the entries of the first one without the column `t`. -/
private def Shorter (t : Nat) (v w : Nat → A) : Prop := ∀ j, r.eqv (v (skip t j)) (w j)

variable {r} (law : r.Laws)
include law

private theorem sign_mul_sign (t : Nat) (a : A) :
    r.eqv (r.mul (sign r t) (r.mul (sign r t) a)) a :=
  Nat.rec (motive := fun t => r.eqv (r.mul (sign r t) (r.mul (sign r t) a)) a)
    (law.trans (law.one_mul _) (law.one_mul a))
    (fun t ih => law.trans (Polynomial.prove r law (.cons (sign r t) (.cons a (.nil r)))
      ((x 0).neg.mul ((x 0).neg.mul (x 1))) ((x 0).mul ((x 0).mul (x 1))) rfl) ih) t

private theorem expand_rows {R : (Nat → A) → (Nat → A) → Prop} {c c' : Nat} (s : A)
    (column : ∀ v w, R v w → r.eqv (v c) (w c')) {l l' : List (Nat → A)} (h : RowsRelated R l l') :
    ∀ g g' : List (Nat → A) → A, (∀ k k', RowsRelated R k k' → r.eqv (g k) (r.mul s (g' k'))) →
      r.eqv (expand r c g l) (r.mul s (expand r c' g' l')) :=
  RowsRelated.rec (motive := fun l l' _ => ∀ g g' : List (Nat → A) → A,
      (∀ k k', RowsRelated R k k' → r.eqv (g k) (r.mul s (g' k'))) →
        r.eqv (expand r c g l) (r.mul s (expand r c' g' l')))
    (fun _ _ _ => law.symm (law.mul_zero s))
    (fun {_ w _ k} e h ih _ g' same => law.trans
      (law.sub_congr (law.mul_congr (column _ _ e) (same _ _ h))
        (ih _ (fun l => g' (.cons w l)) (fun _ _ hk => same _ _ (.cons e hk))))
      (Polynomial.prove r law (.cons (w c') (.cons s (.cons (g' k)
          (.cons (expand r c' (fun l => g' (.cons w l)) k) (.nil r)))))
        (((x 0).mul ((x 1).mul (x 2))).sub ((x 1).mul (x 3)))
        ((x 1).mul (((x 0).mul (x 2)).sub (x 3))) rfl)) h

/-- The determinant on the columns `a, …, a+n-1` depends only on the entries in these columns, and
not on their position. -/
theorem minor_rows (n : Nat) : ∀ (a b : Nat) (l l' : List (Nat → A)),
    RowsRelated (fun v w => ∀ i, Nat.lt i n → r.eqv (v (a.add i)) (w (b.add i))) l l' →
      r.eqv (minor r n a l) (minor r n b l') :=
  Nat.rec (motive := fun n => ∀ (a b : Nat) (l l' : List (Nat → A)),
      RowsRelated (fun v w => ∀ i, Nat.lt i n → r.eqv (v (a.add i)) (w (b.add i))) l l' →
        r.eqv (minor r n a l) (minor r n b l'))
    (fun a b _ _ h => RowsRelated.casesOn (motive := fun l l' _ =>
      r.eqv (minor r Nat.zero a l) (minor r Nat.zero b l')) h (law.refl _) (fun _ _ => law.refl _))
    (fun n ih a b _ _ h => law.trans (expand_rows law r.one
      (fun _ _ e => e Nat.zero (Nat.succ_le_succ (Nat.zero_le n))) h _
      (minor r n b.succ) (fun k k' hk => law.trans (ih a.succ b.succ k k' (hk.mono
        (fun v w e i hi => Eq.subst (motive := fun t => r.eqv (v t) (w (b.succ.add i)))
          (Nat.succ_add a i).symm (Eq.subst (motive := fun t => r.eqv (v (a.add i).succ) (w t))
            (Nat.succ_add b i).symm (e i.succ (Nat.succ_le_succ hi))))))
        (law.symm (law.one_mul _)))) (law.one_mul _)) n

/-- A first row with the single entry one in the column `c + t` removes this column, with the sign
`(-1) ^ t`. -/
private theorem minor_unit_head (t : Nat) : ∀ (n c p : Nat) (l l' : List (Nat → A)), Nat.le t n →
    Eq (c.add t) p → RowsRelated (Shorter r p) l l' →
      r.eqv (minor r n.succ c (.cons (identity r p) l)) (r.mul (sign r t) (minor r n c l')) :=
  Nat.rec (motive := fun t => ∀ (n c p : Nat) (l l' : List (Nat → A)), Nat.le t n →
      Eq (c.add t) p → RowsRelated (Shorter r p) l l' →
        r.eqv (minor r n.succ c (.cons (identity r p) l)) (r.mul (sign r t) (minor r n c l')))
    (fun n c p l l' _ e h =>
      have rest :
          r.eqv (expand r c (fun k => minor r n c.succ (.cons (identity r p) k)) l) r.zero :=
        expand_zero r law c l _ (fun k _ => law.trans
          (minor_rows law n c.succ c.succ _ (.cons (fun _ => r.zero) k) (.cons (fun i _ =>
              identity_ne law (fun e' => Nat.lt_irrefl c
                (Eq.subst (motive := fun t => Nat.le c.succ t)
                (e'.symm.trans e.symm) (Nat.le_add_right c.succ i))))
            (RowsRelated.same (fun _ _ _ => law.refl _) k)))
          ((minor_form r law n c.succ).zero_row law .nil k))
      have moved : r.eqv (minor r n c.succ l) (minor r n c l') :=
        minor_rows law n c.succ c l l' (h.mono (fun v w s i _ => Eq.subst
          (motive := fun t => r.eqv (v t) (w (c.add i))) ((skip_of_le (Eq.subst
            (motive := fun t => Nat.le t (c.add i)) e (Nat.le_add_right c i))).trans
              (Nat.succ_add c i).symm) (s (c.add i))))
      law.trans (law.sub_congr (law.mul_congr
          (Eq.subst (motive := fun t => r.eqv (identity r t c) r.one)
          e (identity_self law c)) moved) rest)
        (Polynomial.prove r law (.cons (minor r n c l') (.nil r))
          ((Expr.one.mul (x 0)).sub .zero) (Expr.one.mul (x 0)) rfl))
    (fun t ih n c p l l' => Nat.casesOn (motive := fun n => Nat.le t.succ n → Eq (c.add t.succ) p →
        RowsRelated (Shorter r p) l l' → r.eqv (minor r n.succ c (.cons (identity r p) l))
          (r.mul (sign r t.succ) (minor r n c l'))) n
      (fun h => False.elim (Nat.not_succ_le_zero _ h))
      (fun n small e h =>
        have before : Nat.lt c p := Eq.subst (motive := Nat.lt c) e
          (Nat.lt_add_of_pos_right (Nat.succ_pos t))
        let E := expand r c (fun k => minor r n.succ c.succ (.cons (identity r p) k)) l
        have rest : r.eqv E (r.mul (sign r t) (minor r n.succ c l')) :=
          expand_rows law (sign r t) (fun v w s => Eq.subst (motive := fun t => r.eqv (v t) (w c))
            (skip_of_lt before) (s c)) h _ (minor r n c.succ) (fun k k' hk => ih n c.succ p k k'
              (Nat.le_of_succ_le_succ small) ((Nat.succ_add c t).trans e) hk)
        law.trans (law.sub_congr (law.mul_congr (identity_ne law (fun e' => Nat.lt_irrefl c
            (Eq.subst (motive := Nat.lt c) e' before))) (law.refl _)) rest)
          (Polynomial.prove r law (.cons (minor r n.succ c.succ l) (.cons (sign r t)
              (.cons (minor r n.succ c l') (.nil r))))
            ((Expr.zero.mul (x 0)).sub ((x 1).mul (x 2))) ((x 1).neg.mul (x 2)) rfl))) t

/-- Moving a row to the front of a list changes the value of a form by the sign `(-1) ^ t`, where
`t` is the number of rows before it. -/
private theorem Form.move (d : Nat → A) (q p : List (Nat → A)) : ∀ g : List (Nat → A) → A,
    Form r g → r.eqv (g (p.append (.cons d q)))
      (r.mul (sign r p.length) (g (.cons d (p.append q)))) :=
  List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
      r.eqv (g (p.append (.cons d q))) (r.mul (sign r p.length) (g (.cons d (p.append q)))))
    (fun _ _ => law.symm (law.one_mul _))
    (fun v p ih g h => law.trans (ih _ (h.cons r v))
      (law.trans (law.mul_congr (law.refl _) (h.swap r law v d (p.append q)))
        (Polynomial.prove r law (.cons (sign r p.length)
            (.cons (g (.cons d (.cons v (p.append q)))) (.nil r)))
          ((x 0).mul (x 1).neg) ((x 0).neg.mul (x 1)) rfl))) p

private theorem minor_remove (n t : Nat) (small : Nat.le t n) (p q l : List (Nat → A))
    (size : Eq p.length t) (h : RowsRelated (Shorter r t) (p.append q) l) :
    r.eqv (minor r n.succ Nat.zero (p.append (.cons (identity r t) q))) (minor r n Nat.zero l) :=
  law.trans (Form.move law (identity r t) q p _ (minor_form r law n.succ Nat.zero))
    (law.trans (law.mul_congr (rel_of_eq law (congrArg (sign r) size))
        (minor_unit_head law t n Nat.zero t _ l small (Nat.zero_add t) h))
      (sign_mul_sign law t _))

private theorem shorter_row (t : Nat) (m : Nat → Nat → A) {i k : Nat} (e : Eq (skip t i) k) :
    Shorter r t (m k) (removeIndex t m i) := fun j =>
  Eq.subst (motive := fun k => r.eqv (m k (skip t j)) (m (skip t i) (skip t j))) e (law.refl _)

private theorem shorter_head (t : Nat) (m : Nat → Nat → A) :
    RowsRelated (Shorter r t) (rowsFrom t Nat.zero m) (rowsFrom t Nat.zero (removeIndex t m)) :=
  RowsRelated.rowsFrom t Nat.zero Nat.zero (fun i hi => shorter_row law t m
    (skip_of_lt (Eq.subst (motive := fun k => Nat.lt k t) (Nat.zero_add i).symm hi)))

private theorem det_removeIndex_unit (t s : Nat) (m : Nat → Nat → A)
    (unit : ∀ j, r.eqv (m t j) (identity r t j)) :
    r.eqv (det r (t.add s).succ m) (det r (t.add s) (removeIndex t m)) :=
  have split : ∀ (m : Nat → Nat → A) (s a b : Nat), Eq (a.add b) t → Eq (rowsFrom (b.add s) a m)
      ((rowsFrom b a m).append (rowsFrom s t m)) := fun m s a b => Nat.rec (motive := fun b => ∀ a,
      Eq (a.add b) t → Eq (rowsFrom (b.add s) a m) ((rowsFrom b a m).append (rowsFrom s t m)))
    (fun a e => Eq.subst (motive := fun k => Eq (rowsFrom (Nat.zero.add s) a m) (rowsFrom s k m)) e
      (congrArg (fun k => rowsFrom k a m) (Nat.zero_add s)))
    (fun b ih a e => (congrArg (fun k => rowsFrom k a m) (Nat.succ_add b s)).trans
      (congrArg (List.cons (m a)) (ih a.succ ((Nat.succ_add a b).trans e)))) b a
  have whole := split m s.succ Nat.zero t (Nat.zero_add t)
  have left := split (removeIndex t m) s Nat.zero t (Nat.zero_add t)
  law.trans (rel_of_eq law (congrArg (minor r (t.add s).succ Nat.zero) whole))
    (law.trans ((minor_form r law _ Nat.zero).congr _ _ (identity r t) _ unit)
      (law.trans (minor_remove law (t.add s) t (Nat.le_add_right t s) _ _ _
          (length_rowsFrom t Nat.zero m) ((shorter_head law t m).append
            (RowsRelated.rowsFrom (m' := removeIndex t m) s t.succ t (fun i _ => shorter_row law t m
              ((skip_of_le (Nat.le_add_right t i)).trans (Nat.succ_add t i).symm)))))
        (rel_of_eq law (congrArg (minor r (t.add s) Nat.zero) left.symm))))

/-- **Removing an index.** If the row `t` of a matrix of size `t + s + 1` is the row `t` of the
identity matrix, then its determinant is that of the matrix of size `t + s` without the row and the
column `t`. Only the entries of the matrix matter. -/
theorem det_removeIndex (t s : Nat) (m : Nat → Nat → A)
    (unit : ∀ j, Nat.lt j (t.add s).succ → r.eqv (m t j) (identity r t j)) :
    r.eqv (det r (t.add s).succ m) (det r (t.add s) (removeIndex t m)) :=
  let u := identity r t
  let m' := replaceRow t u m
  have other : ∀ {i : Nat}, Not (Eq t i) → ∀ j, r.eqv (m i j) (m' i j) := fun ne j =>
    rel_of_eq law (congrArg (fun v : Nat → A => v j) (replaceRow_ne u m ne).symm)
  have row : ∀ j, Eq (m' t j) (u j) := fun j =>
    congrArg (fun v : Nat → A => v j) (replaceRow_self t u m)
  have same : ∀ i j, Nat.lt j (t.add s).succ → r.eqv (m i j) (m' i j) := fun i j hj =>
    (Nat.lt_trichotomy t i).elim
      (fun l => other (fun e => Nat.lt_irrefl t (Eq.subst (motive := Nat.lt t) e.symm l)) j)
      (fun c => c.elim (fun e => Eq.subst (motive := fun i => r.eqv (m i j) (m' i j)) e
          (law.trans (unit j hj) (rel_of_eq law (row j).symm)))
        (fun g => other (fun e => Nat.lt_irrefl i (Eq.subst (motive := Nat.lt i) e g)) j))
  law.trans (det_congr law _ (fun i j _ hj => same i j hj))
    (law.trans (det_removeIndex_unit law t s m' (fun j => rel_of_eq law (row j)))
      (det_congr law _ (fun _ _ _ hj => law.symm (same _ _ (skip_lt hj)))))

/-! ### Sums of principal minors -/

private theorem unitRowSum_shorter (t : Nat) (m : Nat → Nat → A) (n : Nat) :
    ∀ (a k : Nat) (g g' : List (Nat → A) → A), Nat.le t a →
      (∀ l l', RowsRelated (Shorter r t) l l' → r.eqv (g l) (g' l')) →
        r.eqv (unitRowSum r n a.succ k m g) (unitRowSum r n a k (removeIndex t m) g') :=
  Nat.rec (motive := fun n => ∀ (a k : Nat) (g g' : List (Nat → A) → A), Nat.le t a →
      (∀ l l', RowsRelated (Shorter r t) l l' → r.eqv (g l) (g' l')) →
        r.eqv (unitRowSum r n a.succ k m g) (unitRowSum r n a k (removeIndex t m) g'))
    (fun a k g g' _ same => Nat.casesOn (motive := fun k => r.eqv
        (unitRowSum r Nat.zero a.succ k m g) (unitRowSum r Nat.zero a k (removeIndex t m) g')) k
      (same _ _ .nil) (fun _ => law.refl _))
    (fun n ih a k g g' h same =>
      have e := skip_of_le h
      have row : Shorter r t (m a.succ) (removeIndex t m a) := shorter_row law t m e
      have unit : Shorter r t (identity r a.succ) (identity r a) := fun j => law.trans
        (shorter_row law t (identity r) e j) (rel_of_eq law (removeIndex_pick r.one r.zero t a j))
      have next : ∀ k, r.eqv (unitRowSum r n a.succ.succ k m (fun l => g (.cons (m a.succ) l)))
          (unitRowSum r n a.succ k (removeIndex t m) (fun l => g' (.cons (removeIndex t m a) l))) :=
        fun k => ih a.succ k _ _ (Nat.le_succ_of_le h) (fun _ _ hl => same _ _ (.cons row hl))
      Nat.casesOn (motive := fun k => r.eqv (unitRowSum r n.succ a.succ k m g)
          (unitRowSum r n.succ a k (removeIndex t m) g')) k (next Nat.zero)
        (fun k => law.add_congr (ih a.succ k _ _ (Nat.le_succ_of_le h)
          (fun _ _ hl => same _ _ (.cons unit hl))) (next k.succ))) n

private theorem unitRowSum_eq_removedSum (n : Nat) :
    ∀ (t k : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A),
      (∀ l, r.eqv (g l) (minor r (t.add n) Nat.zero ((rowsFrom t Nat.zero m).append l))) →
        r.eqv (unitRowSum r n t k m g) (removedSum r n t k m) :=
  Nat.rec (motive := fun n => ∀ (t k : Nat) (m : Nat → Nat → A) (g : List (Nat → A) → A),
      (∀ l, r.eqv (g l) (minor r (t.add n) Nat.zero ((rowsFrom t Nat.zero m).append l))) →
        r.eqv (unitRowSum r n t k m g) (removedSum r n t k m))
    (fun t k m g same => Nat.casesOn (motive := fun k =>
        r.eqv (unitRowSum r Nat.zero t k m g) (removedSum r Nat.zero t k m)) k
      (law.trans (same .nil) (rel_of_eq law
        (congrArg (minor r t Nat.zero) (List.append_nil (rowsFrom t Nat.zero m)))))
      (fun _ => law.refl _))
    (fun n ih t k m g same =>
      have kept : ∀ k, r.eqv (unitRowSum r n t.succ k m (fun l => g (.cons (m t) l)))
          (removedSum r n t.succ k m) := fun k => ih t.succ k m _ (fun l => law.trans (same _)
        (rel_of_eq law ((congrArg (fun s => minor r s Nat.zero ((rowsFrom t Nat.zero m).append
          (.cons (m t) l))) (Nat.succ_add t n).symm).trans
            (congrArg (minor r (t.succ.add n) Nat.zero)
            (Eq.subst (motive := fun s => Eq ((rowsFrom t Nat.zero m).append (.cons (m s) l))
              ((rowsFrom t.succ Nat.zero m).append l)) (Nat.zero_add t)
                (rowsFrom_snoc m l t Nat.zero))))))
      Nat.casesOn (motive := fun k =>
          r.eqv (unitRowSum r n.succ t k m g) (removedSum r n.succ t k m)) k (kept Nat.zero)
        (fun k => law.add_congr
          (law.trans (unitRowSum_shorter law t m n t k _ (fun l => minor r (t.add n) Nat.zero
              ((rowsFrom t Nat.zero (removeIndex t m)).append l)) (Nat.le_refl t) (fun l _ hl =>
                law.trans (same _) (minor_remove law (t.add n) t (Nat.le_add_right t n) _ l _
                  (length_rowsFrom t Nat.zero m) ((shorter_head law t m).append hl))))
            (ih t k (removeIndex t m) _ (fun _ => law.refl _))) (kept k.succ))) n

/-- **Principal minors.** The sum of the principal minors, written with rows of the identity matrix,
is the sum of the determinants of the matrices that remain when `k` of the `n` indices are removed,
each with its row and its column. -/
theorem principalMinorSum_eq_removedSum (n k : Nat) (m : Nat → Nat → A) :
    r.eqv (principalMinorSum r n k m) (removedSum r n Nat.zero k m) :=
  unitRowSum_eq_removedSum law n Nat.zero k m _ (fun l =>
    rel_of_eq law (congrArg (fun s => minor r s Nat.zero l) (Nat.zero_add n).symm))

/-- The coefficient of degree `k` of the characteristic polynomial of a matrix of size `l + k` is,
with the sign `(-1) ^ l`, the sum of the determinants of the matrices that remain when `k` indices
are removed. -/
theorem coeff_charpoly_eq_removedSum (l k : Nat) (m : Nat → Nat → A) :
    r.eqv (CoeffList.coeff r.toCommSemiringOps (charpoly r (l.add k) m) k)
      (r.mul (r.toCommSemiringOps.pow (r.neg r.one) l) (removedSum r (l.add k) Nat.zero k m)) :=
  law.trans (coeff_charpoly law l k m)
    (law.mul_congr (law.refl _) (principalMinorSum_eq_removedSum law (l.add k) k m))

end Omega.Determinant
