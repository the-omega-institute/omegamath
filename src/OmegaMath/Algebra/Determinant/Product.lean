/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Cauchy

/-!
Omega original.

The determinant of a product of square matrices, and of the matrix of weighted products of two
arrays with a row of ones and rows of inverses `1/(p j - z i)`.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The combination of the rows `N c, …, N (c+n-1)` with the entries of `v` as coefficients. -/
def combine (n c : Nat) (N : Nat → Nat → A) (v : Nat → A) (k : Nat) : A :=
  sumFrom r n c (fun j => r.mul (v j) (N j k))

private theorem split_first (law : r.Laws) (c : Nat) (u : Nat → A)
    (rest : (Nat → A) → Nat → A) (l : List (Nat → A)) (g : List (Nat → A) → A) (h : Form r g) :
    r.eqv (g (each (fun v k => r.add (r.mul (v c) (u k)) (rest v k)) l))
      (r.add (g (each rest l)) (expand r c (fun l => g (.cons u (each rest l))) l)) :=
  let f := fun v k => r.add (r.mul (v c) (u k)) (rest v k)
  have ignore : ∀ (l : List (Nat → A)) (g : List (Nat → A) → A), Form r g → Kills r u g →
      r.eqv (g (each f l)) (g (each rest l)) := fun l =>
    List.rec (motive := fun l => ∀ g : List (Nat → A) → A, Form r g → Kills r u g →
        r.eqv (g (each f l)) (g (each rest l)))
      (fun _ _ _ => law.refl _)
      (fun v l ih g h kills =>
        law.trans (h.congr .nil (f v) (combination r (v c) u r.one (rest v)) (each f l)
            (fun _ => law.add_congr (law.refl _) (law.symm (law.one_mul _))))
          (law.trans (h.linear .nil (v c) u r.one (rest v) (each f l))
            (law.trans (law.add_congr (law.mul_congr (law.refl _) (kills .nil (each f l)))
                (law.refl _))
              (law.trans (Polynomial.prove r law (.cons (v c) (.cons (g (.cons (rest v) (each f l)))
                  (.nil r))) (((x 0).mul .zero).add ((Expr.one).mul (x 1))) (x 1) rfl)
                (ih _ (h.cons r (rest v)) (fun p => kills (.cons (rest v) p))))))) l
  List.rec (motive := fun l => ∀ g : List (Nat → A) → A, Form r g →
      r.eqv (g (each f l))
        (r.add (g (each rest l)) (expand r c (fun l => g (.cons u (each rest l))) l)))
    (fun _ _ => law.symm (law.add_zero _))
    (fun v l ih g h =>
      let R := g (.cons (rest v) (each rest l))
      let T := expand r c (fun k => g (.cons u (.cons (rest v) (each rest k)))) l
      have swapped : r.eqv (expand r c (fun k => g (.cons (rest v) (.cons u (each rest k)))) l)
          (r.neg T) :=
        law.trans (expand_congr r law c l _ (fun k => r.add
            (r.mul (r.neg r.one) (g (.cons u (.cons (rest v) (each rest k)))))
            (r.mul r.zero r.zero)) (fun k _ => law.trans (h.swap r law (rest v) u (each rest k))
              (Polynomial.prove r law (.cons (g (.cons u (.cons (rest v) (each rest k))))
                (.nil r)) (x 0).neg (((Expr.one).neg.mul (x 0)).add (Expr.zero.mul .zero)) rfl)))
          (law.trans (expand_linear r law c (r.neg r.one) r.zero l
              (fun k => g (.cons u (.cons (rest v) (each rest k)))) (fun _ => r.zero))
            (Polynomial.prove r law (.cons T (.cons (expand r c (fun _ => r.zero) l) (.nil r)))
              (((Expr.one).neg.mul (x 0)).add (Expr.zero.mul (x 1))) (x 0).neg rfl))
      law.trans (h.congr .nil (f v) (combination r (v c) u r.one (rest v)) (each f l)
          (fun _ => law.add_congr (law.refl _) (law.symm (law.one_mul _))))
        (law.trans (h.linear .nil (v c) u r.one (rest v) (each f l))
          (law.trans (law.add_congr
              (law.mul_congr (law.refl _) (ignore l _ (h.cons r u) (h.kills r law u)))
              (law.mul_congr (law.refl _) (law.trans (ih _ (h.cons r (rest v)))
                (law.add_congr (law.refl R) swapped))))
            (Polynomial.prove r law (.cons (v c) (.cons (g (.cons u (each rest l)))
                (.cons R (.cons T (.nil r)))))
              (((x 0).mul (x 1)).add ((Expr.one).mul ((x 2).add (x 3).neg)))
              ((x 2).add (((x 0).mul (x 1)).sub (x 3))) rfl)))) l g h

/-- A form takes the value zero at more than `n` combinations of `n` rows. At `n` combinations its
value is the determinant of the coefficients times the value at the `n` rows. -/
theorem Form.combine (law : r.Laws) (N : Nat → Nat → A) (n c : Nat) (l : List (Nat → A))
    {g : List (Nat → A) → A} (h : Form r g) :
    And (Nat.lt n l.length → r.eqv (g (each (Determinant.combine r n c N) l)) r.zero)
      (Eq l.length n → r.eqv (g (each (Determinant.combine r n c N) l))
        (r.mul (minor r n c l) (g (rowsFrom n c N)))) :=
  Nat.rec (motive := fun n => ∀ (c : Nat) (l : List (Nat → A)) (g : List (Nat → A) → A),
      Form r g → And
        (Nat.lt n l.length → r.eqv (g (each (Determinant.combine r n c N) l)) r.zero)
        (Eq l.length n → r.eqv (g (each (Determinant.combine r n c N) l))
          (r.mul (minor r n c l) (g (rowsFrom n c N)))))
    (fun c l g h => List.casesOn (motive := fun l => And
        (Nat.lt 0 l.length → r.eqv (g (each (Determinant.combine r 0 c N) l)) r.zero)
        (Eq l.length 0 → r.eqv (g (each (Determinant.combine r 0 c N) l))
          (r.mul (minor r 0 c l) (g .nil)))) l
      ⟨fun lt => False.elim (Nat.lt_irrefl 0 lt), fun _ => law.symm (law.one_mul _)⟩
      (fun _ l =>
        let zero : Nat → A := fun _ => r.zero
        let rest := each (Determinant.combine r 0 c N) l
        ⟨fun _ => law.trans (h.congr .nil zero (combination r r.zero zero r.zero zero) rest
              (fun _ => Polynomial.prove r law (.nil r) .zero
                ((Expr.zero.mul .zero).add (Expr.zero.mul .zero)) rfl))
            (law.trans (h.linear .nil r.zero zero r.zero zero rest)
              (Polynomial.prove r law (.cons (g (.cons zero rest)) (.nil r))
                ((Expr.zero.mul (x 0)).add (Expr.zero.mul (x 0))) .zero rfl)),
          fun e => False.elim (Nat.succ_ne_zero _ e)⟩))
    (fun n ih c l g h =>
      let rest := Determinant.combine r n c.succ N
      let inner := fun k => g (.cons (N c) (each rest k))
      have split := split_first r law c (N c) rest l g h
      have next := fun k => ih c.succ k _ (h.cons r (N c))
      ⟨fun lt => law.trans split (law.trans (law.add_congr
          ((ih c.succ l g h).left (Nat.lt_of_succ_lt lt))
          (expand_zero r law c l inner (fun k e => (next k).left
            (Nat.lt_of_succ_lt_succ (Eq.subst (motive := Nat.lt n.succ) e.symm lt)))))
          (law.add_zero _)),
        fun e =>
          let value := g (rowsFrom n.succ c N)
          have lead := (ih c.succ l g h).left (Eq.subst (motive := Nat.lt n) e.symm
            (Nat.lt_succ_self n))
          have tail : r.eqv (Determinant.expand r c inner l)
              (Determinant.expand r c (fun k => r.add (r.mul value (minor r n c.succ k))
                (r.mul r.zero r.zero)) l) :=
            expand_congr r law c l _ _ (fun k e' => law.trans
              ((next k).right (Nat.succ.inj (e'.trans e)))
              (Polynomial.prove r law (.cons (minor r n c.succ k) (.cons value (.nil r)))
                ((x 0).mul (x 1)) (((x 1).mul (x 0)).add (Expr.zero.mul .zero)) rfl))
          law.trans split (law.trans (law.add_congr lead (law.trans tail
              (expand_linear r law c value r.zero l (minor r n c.succ) (fun _ => r.zero))))
            (Polynomial.prove r law (.cons value (.cons (minor r n.succ c l)
                (.cons (Determinant.expand r c (fun _ => r.zero) l) (.nil r))))
              (Expr.zero.add (((x 0).mul (x 1)).add (Expr.zero.mul (x 2))))
              ((x 1).mul (x 0)) rfl))⟩) n c l g h

/-- The determinant of a product of two square matrices is the product of the determinants. -/
theorem det_mul (law : r.Laws) (n : Nat) (m m' : Nat → Nat → A) :
    r.eqv (det r n (fun i k => sumFrom r n 0 (fun j => r.mul (m i j) (m' j k))))
      (r.mul (det r n m) (det r n m')) :=
  Eq.subst (motive := fun l => r.eqv (minor r n 0 l) (r.mul (det r n m) (det r n m')))
    (each_rowsFrom (combine r n 0 m') n 0 m)
    (((minor_form r law n 0).combine r law m' n 0 (rowsFrom n 0 m)).right
      (length_rowsFrom n 0 m))

/-! ### Arrays with a row or a column of ones -/

/-- The row of ones for the index zero and the row `u i` for every other index `i`. -/
def bordered (u : Nat → Nat → A) (i : Nat) : Nat → A :=
  Nat.rec (fun _ => r.one) (fun i _ => u i.succ) i

private theorem at_positive {motive : Nat → Prop} (h : ∀ i : Nat, motive i.succ) (i : Nat)
    (hi : Nat.le 1 i) : motive i :=
  Nat.casesOn (motive := fun i => Nat.le 1 i → motive i) i
    (fun hi => False.elim (Nat.not_succ_le_zero 0 hi)) (fun i _ => h i) hi

private theorem entry_difference (law : r.Laws) (p p' z u w e : A)
    (hu : r.eqv (r.mul u (r.sub p z)) r.one) (hw : r.eqv (r.mul w (r.sub p' z)) r.one)
    (he : r.eqv e r.one) :
    r.eqv (r.add (r.mul r.one u) (r.mul (r.neg (r.mul e r.one)) w))
      (r.mul w (r.mul (r.sub p' p) u)) :=
  let vars : Variables A := .cons p (.cons p' (.cons z (.cons u (.cons w (.nil r)))))
  law.trans (law.add_congr (law.refl _) (law.mul_congr (law.neg_congr
      (law.mul_congr he (law.refl _))) (law.refl _)))
    (law.symm (law.trans (Polynomial.prove r law vars
      ((x 4).mul (((x 1).sub (x 0)).mul (x 3)))
      ((((x 4).mul ((x 1).sub (x 2))).mul (x 3)).sub (((x 3).mul ((x 0).sub (x 2))).mul (x 4))) rfl)
      (law.trans (law.sub_congr (law.mul_congr hw (law.refl _)) (law.mul_congr hu (law.refl _)))
        (Polynomial.prove r law vars (((Expr.one).mul (x 3)).sub ((Expr.one).mul (x 4)))
          (((Expr.one).mul (x 3)).add (((Expr.one).mul .one).neg.mul (x 4))) rfl))))

/-- The product of `p 0 - p j` for `0 < j ≤ n` and of the differences that a matrix of the entries
`1/(p j - z i)` with `0 < i ≤ n` and `0 < j ≤ n` contributes. -/
private def numerator (n : Nat) (p z : Nat → A) : A :=
  r.mul (productFrom r n 1 (fun j => r.sub (p 0) (p j)))
    (r.mul (differences r n 1 (fun i => r.neg (z i))) (differences r n 1 p))

private def poles (n : Nat) (p z : Nat → A) : A :=
  grid r n n.succ 1 0 (fun i j => r.sub (p j) (z i))

private theorem finish (law : r.Laws) (n : Nat) (p z : Nat → A) (u : Nat → Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one) (core value : A)
    (cauchy : r.eqv (r.mul core (grid r n n 1 1 (fun i j => r.sub (p j) (z i))))
      (r.mul (differences r n 1 (fun i => r.neg (z i))) (differences r n 1 p)))
    (h : r.eqv value (r.mul (productFrom r n 1 (fun i => u i 0))
      (r.mul (productFrom r n 1 (fun j => r.sub (p 0) (p j))) core))) :
    r.eqv (r.mul value (poles r n p z)) (numerator r n p z) :=
  let U := productFrom r n 1 (fun i => u i 0)
  let S := productFrom r n 1 (fun i => r.sub (p 0) (z i))
  let G := grid r n n 1 1 (fun i j => r.sub (p j) (z i))
  let T := productFrom r n 1 (fun j => r.sub (p 0) (p j))
  have one : r.eqv (r.mul U S) r.one :=
    law.trans (law.symm (productFrom_mul r law n 1 _ _))
      (law.trans (productFrom_congr r law n 1 _ _ (fun i _ => unit i 0))
        (productFrom_one r law n 1))
  law.trans (law.mul_congr h (grid_succ_column r law n n 1 0 _))
    (law.trans (Polynomial.prove r law (.cons U (.cons T (.cons core (.cons S (.cons G (.nil r))))))
        (((x 0).mul ((x 1).mul (x 2))).mul ((x 3).mul (x 4)))
        (((x 0).mul (x 3)).mul ((x 1).mul ((x 2).mul (x 4)))) rfl)
      (law.trans (law.mul_congr one (law.mul_congr (law.refl _) cauchy)) (law.one_mul _)))

/-- The determinant of the array with a first row of ones, after clearing the denominators. -/
private theorem det_bordered (law : r.Laws) (n : Nat) (p z : Nat → A) (u : Nat → Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one) :
    r.eqv (r.mul (det r n.succ (bordered r u)) (poles r n p z)) (numerator r n p z) :=
  let core := minor r n 1 (rowsFrom n 1 u)
  let t := fun j => r.sub (p 0) (p j)
  have entries := (minor_form r law n 1).rows_congr r law n 1
    (fun i => combination r r.one (bordered r u i) (r.neg (r.mul (bordered r u i 0) r.one))
      (bordered r u 0)) (fun i j => r.mul (u i 0) (scaled r t (u i) j))
    (at_positive (fun i j =>
      law.trans (Polynomial.prove r law (.cons (u i.succ j) (.cons (u i.succ 0) (.nil r)))
          (((Expr.one).mul (x 0)).add (((x 1).mul .one).neg.mul .one))
          (((Expr.one).mul (x 0)).add (((Expr.one).mul .one).neg.mul (x 1))) rfl)
        (entry_difference r law (p j) (p 0) (z i.succ) (u i.succ j) (u i.succ 0) r.one
          (unit i.succ j) (unit i.succ 0) (law.refl _))))
  have rows := (minor_form r law n 1).scale_rows r law n 1 (fun i => u i 0)
    (fun i => scaled r t (u i))
  have columns : r.eqv (minor r n 1 (rowsFrom n 1 (fun i => scaled r t (u i))))
      (r.mul (productFrom r n 1 t) core) :=
    Eq.subst (motive := fun l => r.eqv (minor r n 1 l) (r.mul (productFrom r n 1 t) core))
      (each_rowsFrom (scaled r t) n 1 u) (minor_scaled r law n 1 t (rowsFrom n 1 u))
  finish r law n p z u unit core _
    (law.trans (law.mul_congr (law.refl _) (productFrom_congr r law n 1 _ _ (fun i _ =>
        productFrom_congr r law n 1 _ _ (fun j _ => law.add_comm (p j) (r.neg (z i))))))
      (minor_cauchy r law n 1 1 (fun i => r.neg (z i)) p u (fun i j => law.trans
        (law.mul_congr (law.refl _) (law.add_comm (r.neg (z i)) (p j))) (unit i j))))
    (law.trans (minor_pivot r law n 0 0 (bordered r u) r.one (law.one_mul _))
      (law.trans (law.one_mul _) (law.trans entries (law.trans rows
        (law.mul_congr (law.refl _) columns)))))

/-- Exchanging the two indices of a grid does not change the product. -/
theorem grid_swap (law : r.Laws) (n m a c : Nat) (f : Nat → Nat → A) :
    r.eqv (grid r n m a c f) (grid r m n c a (fun j i => f i j)) :=
  Nat.rec (motive := fun n => ∀ a, r.eqv (grid r n m a c f) (grid r m n c a (fun j i => f i j)))
    (fun _ => law.symm (productFrom_one r law m c))
    (fun n ih a => law.trans (law.mul_congr (law.refl _) (ih a.succ))
      (law.symm (grid_succ_column r law m n c a (fun j i => f i j)))) n a

/-- The determinant on the columns from `1` on does not depend on the column `0`. -/
private theorem ignore_column_zero (law : r.Laws) (n : Nat) (m m' : Nat → Nat → A)
    (same : ∀ i j : Nat, r.eqv (m i.succ j.succ) (m' i.succ j.succ)) :
    r.eqv (minor r n 1 (rowsFrom n 1 m)) (minor r n 1 (rowsFrom n 1 m')) :=
  let t : Nat → A := fun i => Nat.rec (motive := fun _ => A) r.zero (fun _ _ => r.one) i
  have at_zero : ∀ a : A, r.eqv (r.mul (t 0) a) r.zero := fun a => law.zero_mul a
  have ones : r.eqv (productFrom r n 1 t) r.one :=
    law.trans (productFrom_congr r law n 1 t (fun _ => r.one)
      (at_positive (fun _ => law.refl _))) (productFrom_one r law n 1)
  have clear : ∀ m : Nat → Nat → A, r.eqv
      (minor r n 1 (rowsFrom n 1 (fun i => scaled r t (m i)))) (minor r n 1 (rowsFrom n 1 m)) :=
    fun m => law.trans (Eq.subst (motive := fun l => r.eqv (minor r n 1 l)
        (r.mul (productFrom r n 1 t) (minor r n 1 (rowsFrom n 1 m))))
        (each_rowsFrom (scaled r t) n 1 m) (minor_scaled r law n 1 t (rowsFrom n 1 m)))
      (law.trans (law.mul_congr ones (law.refl _)) (law.one_mul _))
  law.trans (law.symm (clear m)) (law.trans ((minor_form r law n 1).rows_congr r law n 1 _ _
    (at_positive (fun i j => Nat.casesOn
      (motive := fun j => r.eqv (scaled r t (m i.succ) j) (scaled r t (m' i.succ) j)) j
      (law.trans (at_zero (m i.succ 0)) (law.symm (at_zero (m' i.succ 0))))
      (fun j => law.mul_congr (law.refl _) (same i j))))) (clear m'))

/-- The determinant of the array with a first column of ones, after clearing the denominators. -/
private theorem det_bordered_transpose (law : r.Laws) (n : Nat) (p z : Nat → A)
    (u : Nat → Nat → A) (unit : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one) :
    r.eqv (r.mul (det r n.succ (fun j i => bordered r u i j)) (poles r n p z))
      (numerator r n p z) :=
  let m := fun j i => bordered r u i j
  let u' := fun j i => u i j
  let core := minor r n 1 (rowsFrom n 1 u')
  let t := fun j => r.sub (p 0) (p j)
  let w := fun i => u i 0
  have entries := ignore_column_zero r law n
    (fun j => combination r r.one (m j) (r.neg (r.mul (m j 0) r.one)) (m 0))
    (fun j i => r.mul (t j) (scaled r w (u' j) i)) (fun j i => law.trans
      (entry_difference r law (p j.succ) (p 0) (z i.succ) (u i.succ j.succ) (u i.succ 0) r.one
        (unit i.succ j.succ) (unit i.succ 0) (law.refl _))
      (Polynomial.prove r law (.cons (u i.succ 0) (.cons (t j.succ)
          (.cons (u i.succ j.succ) (.nil r))))
        ((x 0).mul ((x 1).mul (x 2))) ((x 1).mul ((x 0).mul (x 2))) rfl))
  have rows := (minor_form r law n 1).scale_rows r law n 1 t (fun j => scaled r w (u' j))
  have columns : r.eqv (minor r n 1 (rowsFrom n 1 (fun j => scaled r w (u' j))))
      (r.mul (productFrom r n 1 w) core) :=
    Eq.subst (motive := fun l => r.eqv (minor r n 1 l) (r.mul (productFrom r n 1 w) core))
      (each_rowsFrom (scaled r w) n 1 u') (minor_scaled r law n 1 w (rowsFrom n 1 u'))
  finish r law n p z u unit core _
    (law.trans (law.mul_congr (law.refl _) (grid_swap r law n n 1 1 _))
      (law.trans (minor_cauchy r law n 1 1 p (fun i => r.neg (z i)) u' (fun j i => unit i j))
        (law.mul_comm _ _)))
    (law.trans (minor_pivot r law n 0 0 m r.one (law.one_mul _))
      (law.trans (law.one_mul _) (law.trans entries (law.trans rows
        (law.trans (law.mul_congr (law.refl _) columns)
          (Polynomial.prove r law (.cons (productFrom r n 1 t) (.cons (productFrom r n 1 w)
              (.cons core (.nil r))))
            ((x 0).mul ((x 1).mul (x 2))) ((x 1).mul ((x 0).mul (x 2))) rfl))))))

private theorem product_pair (law : r.Laws) (n a : Nat) (f g f' g' : Nat → A)
    (same : ∀ i, r.eqv (r.mul (f i) (g i)) (r.mul (f' i) (g' i))) :
    r.eqv (r.mul (productFrom r n a f) (productFrom r n a g))
      (r.mul (productFrom r n a f') (productFrom r n a g')) :=
  law.trans (law.symm (productFrom_mul r law n a f g))
    (law.trans (productFrom_congr r law n a _ _ (fun i _ => same i))
      (productFrom_mul r law n a f' g'))

private theorem interchange (law : r.Laws) (a b c d : A) :
    r.eqv (r.mul (r.mul a b) (r.mul c d)) (r.mul (r.mul a c) (r.mul b d)) :=
  Polynomial.prove r law (.cons a (.cons b (.cons c (.cons d (.nil r)))))
    (((x 0).mul (x 1)).mul ((x 2).mul (x 3))) (((x 0).mul (x 2)).mul ((x 1).mul (x 3))) rfl

private theorem differences_neg (law : r.Laws) (n a : Nat) (z z' : Nat → A) :
    r.eqv (r.mul (differences r n a (fun i => r.neg (z i)))
        (differences r n a (fun i => r.neg (z' i))))
      (r.mul (differences r n a z) (differences r n a z')) :=
  Nat.rec (motive := fun n => ∀ a, r.eqv (r.mul (differences r n a (fun i => r.neg (z i)))
      (differences r n a (fun i => r.neg (z' i))))
        (r.mul (differences r n a z) (differences r n a z')))
    (fun _ => law.refl _)
    (fun n ih a => law.trans (interchange r law _ _ _ _) (law.trans
      (law.mul_congr (product_pair r law n a.succ _ _ (fun k => r.sub (z k) (z a))
        (fun k => r.sub (z' k) (z' a)) (fun k => Polynomial.prove r law
          (.cons (z k) (.cons (z a) (.cons (z' k) (.cons (z' a) (.nil r)))))
          (((x 0).neg.sub (x 1).neg).mul ((x 2).neg.sub (x 3).neg))
          (((x 0).sub (x 1)).mul ((x 2).sub (x 3))) rfl)) (ih a.succ))
      (interchange r law _ _ _ _))) n a

/-- The determinant of the matrix of the sums of `b i j * w j * b' k j` over `j < n` is the product
of the weights and of the determinants of `b` and of the transpose of `b'`. -/
theorem det_weighted_gram (law : r.Laws) (n : Nat) (b b' : Nat → Nat → A) (w : Nat → A) :
    r.eqv (det r n (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j))))
      (r.mul (r.mul (productFrom r n 0 w) (det r n b)) (det r n (fun j k => b' k j))) :=
  let W := productFrom r n 0 w
  let d := det r n b
  have weighted : r.eqv (det r n (fun i j => r.mul (b i j) (w j))) (r.mul W d) :=
    law.trans ((minor_form r law n 0).rows_congr r law n 0 _
        (fun i => scaled r w (b i)) (fun i _ j => law.mul_comm (b i j) (w j)))
      (Eq.subst (motive := fun l => r.eqv (minor r n 0 l) (r.mul W d))
        (each_rowsFrom (scaled r w) n 0 b)
        (minor_scaled r law n 0 w (rowsFrom n 0 b)))
  law.trans (det_mul r law n (fun i j => r.mul (b i j) (w j)) (fun j k => b' k j))
    (law.mul_congr weighted (law.refl _))

/-- A nonzero minor of order equal to the number of points. Select the rows of `b` and `b'`
independently, or use `b' = b` for a principal Gram minor. The second determinant is that of
the transpose. With rank defined by the greatest order of a nonzero minor, this certificate
and `det_weighted_gram_of_few` give rank `n`. They do not select rows of a rectangular array. -/
theorem det_weighted_gram_ne_zero (law : r.Laws)
    (no_zero_divisors : ∀ a b, r.eqv (r.mul a b) r.zero → Or (r.eqv a r.zero) (r.eqv b r.zero))
    (one_ne_zero : Not (r.eqv r.one r.zero)) (n : Nat) (b b' : Nat → Nat → A) (w : Nat → A)
    (weights : ∀ j, Nat.lt j n → Not (r.eqv (w j) r.zero))
    (left : Not (r.eqv (det r n b) r.zero))
    (right : Not (r.eqv (det r n (fun j k => b' k j)) r.zero)) :
    Not (r.eqv (det r n (fun i k =>
      sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j)))) r.zero) :=
  have mul : ∀ {a b}, Not (r.eqv a r.zero) → Not (r.eqv b r.zero) →
      Not (r.eqv (r.mul a b) r.zero) :=
    fun {a b} ha hb h => (no_zero_divisors a b h).elim ha hb
  have prod : ∀ m a, Eq (a.add m) n → Not (r.eqv (productFrom r m a w) r.zero) := fun m =>
    Nat.rec (motive := fun m => ∀ a, Eq (a.add m) n →
        Not (r.eqv (productFrom r m a w) r.zero))
      (fun _ _ => one_ne_zero)
      (fun m ih a e =>
        have below : Nat.lt a n := Eq.subst (motive := fun k => Nat.le a.succ k) e
          (Nat.succ_le_succ (Nat.le_add_right a m))
        mul (weights a below) (ih a.succ ((Nat.succ_add a m).trans e))) m
  fun h => mul (mul (prod n 0 (Nat.zero_add n)) left) right
    (law.trans (law.symm (det_weighted_gram r law n b b' w)) h)

private theorem sumFrom_zero (law : r.Laws) (n a : Nat) (f : Nat → A)
    (zero : ∀ i, Nat.le a i → r.eqv (f i) r.zero) : r.eqv (sumFrom r n a f) r.zero :=
  Nat.rec (motive := fun n => ∀ a, (∀ i, Nat.le a i → r.eqv (f i) r.zero) →
      r.eqv (sumFrom r n a f) r.zero) (fun _ _ => law.refl _)
    (fun _ ih a zero => law.trans (law.add_congr (zero a (Nat.le_refl a))
      (ih a.succ (fun i hi => zero i (Nat.le_trans (Nat.le_succ a) hi)))) (law.add_zero _))
    n a zero

private theorem sumFrom_pad (law : r.Laws) (K m n a : Nat) (e : Eq (a.add n) K) (f g : Nat → A)
    (same : ∀ i, Nat.lt i K → r.eqv (f i) (g i)) (zero : ∀ i, Nat.le K i → r.eqv (f i) r.zero) :
    r.eqv (sumFrom r (m.add n) a f) (sumFrom r n a g) :=
  Nat.rec (motive := fun n => ∀ a, Eq (a.add n) K →
      r.eqv (sumFrom r (m.add n) a f) (sumFrom r n a g))
    (fun a e => sumFrom_zero r law m a f (fun i hi => zero i
      (Eq.subst (motive := fun K => Nat.le K i) e hi)))
    (fun n ih a e =>
      have below : Nat.lt a K := Eq.subst (motive := fun t => Nat.le a.succ t) e
        (Nat.succ_le_succ (Nat.le_add_right a n))
      law.add_congr (same a below)
      (ih a.succ ((Nat.succ_add a n).trans e))) n a e

private theorem productFrom_pad (law : r.Laws) (K m n a : Nat) (e : Eq (a.add n) K) (f : Nat → A)
    (zero : r.eqv (f K) r.zero) : r.eqv (productFrom r (m.succ.add n) a f) r.zero :=
  Nat.rec (motive := fun n => ∀ a, Eq (a.add n) K →
      r.eqv (productFrom r (m.succ.add n) a f) r.zero)
    (fun _ e => law.trans (law.mul_congr (Eq.subst (motive := fun a => r.eqv (f a) r.zero) e.symm
      zero) (law.refl _)) (law.zero_mul _))
    (fun n ih a e => law.trans (law.mul_congr (law.refl _) (ih a.succ ((Nat.succ_add a n).trans e)))
      (law.mul_zero _)) n a e

/-- A sum of `n` products of a column and a row has determinant zero when the size `m+1+n` of the
matrix is larger than `n`. So all minors of `b * diag(w) * b'` with more rows than there are points
vanish, and the rank is at most the number of points. -/
theorem det_weighted_gram_of_few (law : r.Laws) (m n : Nat) (b b' : Nat → Nat → A) (w : Nat → A) :
    r.eqv (det r (m.succ.add n) (fun i k =>
      sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j)))) r.zero :=
  let N := m.succ.add n
  let w' : Nat → A := fun j => Bool.rec (motive := fun _ => A) r.zero (w j) (Nat.ble j.succ n)
  have inside : ∀ j, Nat.lt j n → Eq (w' j) (w j) := fun j hj =>
    congrArg (fun t => Bool.rec (motive := fun _ => A) r.zero (w j) t) (Nat.ble_eq_true_of_le hj)
  have outside : ∀ j, Nat.le n j → Eq (w' j) r.zero := fun j hj =>
    Bool.rec (motive := fun t => Eq (Nat.ble j.succ n) t →
        Eq (Bool.rec (motive := fun _ => A) r.zero (w j) t) r.zero) (fun _ => rfl)
      (fun e => False.elim (Nat.lt_irrefl j (Nat.le_trans (Nat.le_of_ble_eq_true e) hj)))
      (Nat.ble j.succ n) rfl
  have reflEq : ∀ {a c : A}, Eq a c → r.eqv a c := fun {a} {_} e =>
    Eq.subst (motive := r.eqv a) e (law.refl a)
  have padded := (minor_form r law N 0).rows_congr r law N 0
    (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (b i j) (w j)) (b' k j)))
    (fun i k => sumFrom r N 0 (fun j => r.mul (r.mul (b i j) (w' j)) (b' k j)))
    (fun _ _ _ => law.symm (sumFrom_pad r law n m.succ n 0 (Nat.zero_add n) _ _
      (fun j hj => law.mul_congr (law.mul_congr (law.refl _) (reflEq (inside j hj))) (law.refl _))
      (fun j hj => law.trans (law.mul_congr (law.trans (law.mul_congr (law.refl _)
        (reflEq (outside j hj))) (law.mul_zero _)) (law.refl _)) (law.zero_mul _))))
  law.trans padded (law.trans (det_weighted_gram r law N b b' w')
    (law.trans (law.mul_congr (law.trans (law.mul_congr (productFrom_pad r law n m n 0
      (Nat.zero_add n) w' (reflEq (outside n (Nat.le_refl n)))) (law.refl _)) (law.zero_mul _))
        (law.refl _)) (law.zero_mul _)))

/-- With `u i j (p j - z i) = 1` and `u' k j (p j - z' k) = 1`, the matrix of the sums `K i k` of
`u i j * w j * u' k j` satisfies `K i k (z i - z' k) = f i - f' k`, where `f i` and `f' k` are the
sums of `u i j * w j` and of `u' k j * w j`. -/
theorem divided_difference (law : r.Laws) (n a : Nat) (p w : Nat → A) (z z' : A) (u u' : Nat → A)
    (unit : ∀ j, r.eqv (r.mul (u j) (r.sub (p j) z)) r.one)
    (unit' : ∀ j, r.eqv (r.mul (u' j) (r.sub (p j) z')) r.one) :
    r.eqv (r.mul (sumFrom r n a (fun j => r.mul (r.mul (u j) (w j)) (u' j))) (r.sub z z'))
      (r.sub (sumFrom r n a (fun j => r.mul (u j) (w j)))
        (sumFrom r n a (fun j => r.mul (u' j) (w j)))) :=
  Nat.rec (motive := fun n => ∀ a,
      r.eqv (r.mul (sumFrom r n a (fun j => r.mul (r.mul (u j) (w j)) (u' j))) (r.sub z z'))
        (r.sub (sumFrom r n a (fun j => r.mul (u j) (w j)))
          (sumFrom r n a (fun j => r.mul (u' j) (w j)))))
    (fun _ => Polynomial.prove r law (.cons z (.cons z' (.nil r))) (Expr.zero.mul ((x 0).sub (x 1)))
      (Expr.zero.sub .zero) rfl)
    (fun n ih a =>
      let S := sumFrom r n a.succ (fun j => r.mul (r.mul (u j) (w j)) (u' j))
      let F := sumFrom r n a.succ (fun j => r.mul (u j) (w j))
      let F' := sumFrom r n a.succ (fun j => r.mul (u' j) (w j))
      law.trans (Polynomial.prove r law (.cons (u a) (.cons (w a) (.cons (u' a) (.cons z (.cons z'
          (.cons (p a) (.cons S (.nil r))))))))
          (((((x 0).mul (x 1)).mul (x 2)).add (x 6)).mul ((x 3).sub (x 4)))
          (((((x 2).mul ((x 5).sub (x 4))).mul ((x 0).mul (x 1))).sub
            (((x 0).mul ((x 5).sub (x 3))).mul ((x 2).mul (x 1)))).add
              ((x 6).mul ((x 3).sub (x 4)))) rfl)
        (law.trans (law.add_congr (law.sub_congr (law.mul_congr (unit' a) (law.refl _))
            (law.mul_congr (unit a) (law.refl _))) (ih a.succ))
          (Polynomial.prove r law (.cons (r.mul (u a) (w a)) (.cons (r.mul (u' a) (w a)) (.cons F
            (.cons F' (.nil r))))) (((Expr.one.mul (x 0)).sub (Expr.one.mul (x 1))).add
              ((x 2).sub (x 3))) (((x 0).add (x 2)).sub ((x 1).add (x 3))) rfl))) n a

/-- Let `u i j (p j - z i) = 1` and `u' k j (p j - z' k) = 1`. The determinant of the `n` by `n`
matrix of the sums of `u i j * w j * u' k j` over `j < n`, multiplied by all denominators, is the
product of the weights, of the squared differences of the points `p`, and of the differences of the
lists `z` and `z'`. -/
theorem det_weighted_quotients (law : r.Laws) (n : Nat) (p w z z' : Nat → A)
    (u u' : Nat → Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one)
    (unit' : ∀ i j, r.eqv (r.mul (u' i j) (r.sub (p j) (z' i))) r.one) :
    r.eqv
      (r.mul (det r n (fun i k => sumFrom r n 0 (fun j => r.mul (r.mul (u i j) (w j)) (u' k j))))
        (r.mul (grid r n n 0 0 (fun i j => r.add (r.neg (z i)) (p j)))
          (grid r n n 0 0 (fun j k => r.add (p j) (r.neg (z' k))))))
      (r.mul (productFrom r n 0 w) (r.mul (r.square (differences r n 0 p))
        (r.mul (differences r n 0 z) (differences r n 0 z')))) :=
  let W := productFrom r n 0 w
  let d := det r n u
  let d' := det r n (fun j k => u' k j)
  let P := grid r n n 0 0 (fun i j => r.add (r.neg (z i)) (p j))
  let P' := grid r n n 0 0 (fun j k => r.add (p j) (r.neg (z' k)))
  let D := differences r n 0 p
  let N := differences r n 0 (fun i => r.neg (z i))
  let N' := differences r n 0 (fun i => r.neg (z' i))
  have first := det_cauchy r law n (fun i => r.neg (z i)) p u (fun i j =>
    law.trans (law.mul_congr (law.refl _) (law.add_comm _ _)) (unit i j))
  have second := det_cauchy r law n p (fun i => r.neg (z' i)) (fun j k => u' k j)
    (fun j k => unit' k j)
  law.trans (law.mul_congr (det_weighted_gram r law n u u' w) (law.refl _))
    (law.trans (Polynomial.prove r law (.cons W (.cons d (.cons d' (.cons P (.cons P' (.nil r))))))
        ((((x 0).mul (x 1)).mul (x 2)).mul ((x 3).mul (x 4)))
        ((x 0).mul (((x 1).mul (x 3)).mul ((x 2).mul (x 4)))) rfl)
      (law.mul_congr (law.refl W) (law.trans (law.mul_congr first second)
        (law.trans (Polynomial.prove r law (.cons N (.cons D (.cons N' (.nil r))))
            (((x 0).mul (x 1)).mul ((x 1).mul (x 2))) (((x 1).mul (x 1)).mul ((x 0).mul (x 2))) rfl)
          (law.mul_congr (law.refl _) (differences_neg r law n 0 z z'))))))

/-- Let `u i j (p j - z i) = 1` and `u' i j (p j - z' i) = 1`, and let `G` be the matrix of the sums
of `b i j * w j * b' k j` over `0 ≤ j ≤ n`, where `b` and `b'` are the arrays `u` and `u'` with a
first row of ones. Then `G` has `n+1` rows, and its determinant times all denominators is the
product of the weights, of the squared differences of the points `p`, and of the differences of the
two lists `z 1, …, z n` and `z' 1, …, z' n`. For complex numbers and `z' i` conjugate to `z i`, the
matrix consists of the total weight, the readings at the points `z i` and their divided
differences. -/
theorem det_weighted_products (law : r.Laws) (n : Nat) (p w z z' : Nat → A) (u u' : Nat → Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.sub (p j) (z i))) r.one)
    (unit' : ∀ i j, r.eqv (r.mul (u' i j) (r.sub (p j) (z' i))) r.one) :
    r.eqv
      (r.mul (det r n.succ (fun i k => sumFrom r n.succ 0 (fun j =>
          r.mul (r.mul (bordered r u i j) (w j)) (bordered r u' k j))))
        (r.mul (grid r n n.succ 1 0 (fun i j => r.sub (p j) (z i)))
          (grid r n n.succ 1 0 (fun i j => r.sub (p j) (z' i)))))
      (r.mul (productFrom r n.succ 0 w) (r.mul (r.square (differences r n.succ 0 p))
        (r.mul (differences r n 1 z) (differences r n 1 z')))) :=
  let b := bordered r u
  let b' := bordered r u'
  let W := productFrom r n.succ 0 w
  let d := det r n.succ b
  let d' := det r n.succ (fun j k => b' k j)
  let T := productFrom r n 1 (fun j => r.sub (p 0) (p j))
  let D := differences r n 1 p
  let N := differences r n 1 (fun i => r.neg (z i))
  let N' := differences r n 1 (fun i => r.neg (z' i))
  have whole := det_weighted_gram r law n.succ b b' w
  have squares := product_pair r law n 1 (fun j => r.sub (p 0) (p j)) (fun j => r.sub (p 0) (p j))
    (fun j => r.sub (p j) (p 0)) (fun j => r.sub (p j) (p 0)) (fun j => Polynomial.prove r law
      (.cons (p 0) (.cons (p j) (.nil r))) (((x 0).sub (x 1)).mul ((x 0).sub (x 1)))
      (((x 1).sub (x 0)).mul ((x 1).sub (x 0))) rfl)
  law.trans (law.mul_congr whole (law.refl _))
    (law.trans (Polynomial.prove r law (.cons W (.cons d (.cons d' (.cons (poles r n p z)
        (.cons (poles r n p z') (.nil r)))))) ((((x 0).mul (x 1)).mul (x 2)).mul ((x 3).mul (x 4)))
        ((x 0).mul (((x 1).mul (x 3)).mul ((x 2).mul (x 4)))) rfl)
      (law.mul_congr (law.refl W) (law.trans
        (law.mul_congr (det_bordered r law n p z u unit)
          (det_bordered_transpose r law n p z' u' unit'))
        (law.trans (Polynomial.prove r law (.cons T (.cons N (.cons D (.cons N' (.nil r)))))
            (((x 0).mul ((x 1).mul (x 2))).mul ((x 0).mul ((x 3).mul (x 2))))
            ((((x 0).mul (x 0)).mul ((x 2).mul (x 2))).mul ((x 1).mul (x 3))) rfl)
          (law.mul_congr (law.trans (law.mul_congr squares (law.refl _))
            (interchange r law _ _ _ _)) (differences_neg r law n 1 z z'))))))

end Omega.Determinant
