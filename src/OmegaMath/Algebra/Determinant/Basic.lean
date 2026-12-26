/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaInit.Data.List.Basic

/-!
Omega original.

The determinant over any commutative ring, for every size, by expansion along the first column. The
rows form a list. The expansion keeps the rows it has passed inside the function it is applied to,
so no index arithmetic for deleted rows is needed. The determinant is linear in every row and
vanishes when two rows agree. This gives row operations and the reduction by one pivot.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The combination `a v + b w` of two rows. -/
def combination (a : A) (v : Nat → A) (b : A) (w : Nat → A) (j : Nat) : A :=
  r.add (r.mul a (v j)) (r.mul b (w j))

/-- The alternating sum over the rows of the entry in column `c` times the value of `g` at the list
of the other rows. -/
def expand (c : Nat) (g : List (Nat → A) → A) (l : List (Nat → A)) : A :=
  List.rec (motive := fun _ => (List (Nat → A) → A) → A) (fun _ => r.zero)
    (fun v l next g => r.sub (r.mul (v c) (g l)) (next (fun l => g (.cons v l)))) l g

/-- The determinant of the listed rows on the `n` columns `c, …, c+n-1`. For no columns it is one
for the empty list and zero otherwise. -/
def minor (n c : Nat) (l : List (Nat → A)) : A :=
  Nat.rec (motive := fun _ => Nat → List (Nat → A) → A)
    (fun _ l => List.rec r.one (fun _ _ _ => r.zero) l)
    (fun _ next c l => expand r c (next c.succ) l) n c l

/-- The rows `a, …, a+n-1` of a matrix as a list. -/
def rowsFrom {B : Type} (n a : Nat) (m : Nat → B) : List B :=
  Nat.rec (motive := fun _ => Nat → List B) (fun _ => .nil)
    (fun _ next a => .cons (m a) (next a.succ)) n a

/-- The determinant of the `n` by `n` matrix with entries `m i j` for `i, j < n`. -/
def det (n : Nat) (m : Nat → Nat → A) : A := minor r n 0 (rowsFrom n 0 m)

/-- The product of `f i` for `a ≤ i < a+n`. -/
def productFrom (n a : Nat) (f : Nat → A) : A :=
  Nat.rec (motive := fun _ => Nat → A) (fun _ => r.one) (fun _ next a => r.mul (f a) (next a.succ))
    n a

/-- The sum of `f i` for `a ≤ i < a+n`. -/
def sumFrom (n a : Nat) (f : Nat → A) : A :=
  Nat.rec (motive := fun _ => Nat → A) (fun _ => r.zero) (fun _ next a => r.add (f a) (next a.succ))
    n a

/-- A function of a list of rows that respects the relation of the ring, is linear in every row and
vanishes when two neighbouring rows agree. -/
structure Form (g : List (Nat → A) → A) : Prop where
  congr : ∀ (p : List (Nat → A)) (v w : Nat → A) (q : List (Nat → A)),
    (∀ j, r.eqv (v j) (w j)) → r.eqv (g (p.append (.cons v q))) (g (p.append (.cons w q)))
  linear : ∀ (p : List (Nat → A)) (a : A) (v : Nat → A) (b : A) (w : Nat → A)
    (q : List (Nat → A)), r.eqv (g (p.append (.cons (combination r a v b w) q)))
      (r.add (r.mul a (g (p.append (.cons v q)))) (r.mul b (g (p.append (.cons w q)))))
  alternating : ∀ (p : List (Nat → A)) (v : Nat → A) (q : List (Nat → A)),
    r.eqv (g (p.append (.cons v (.cons v q)))) r.zero

private def x (i : Nat) : Expr := .var i

/-- Fixing the first row of a form gives a form in the other rows. -/
theorem Form.cons {g : List (Nat → A) → A} (h : Form r g) (v : Nat → A) :
    Form r (fun l => g (.cons v l)) :=
  ⟨fun p => h.congr (.cons v p), fun p => h.linear (.cons v p),
    fun p => h.alternating (.cons v p)⟩

/-- The expansion depends only on the values of the function at lists with one row less. -/
theorem expand_congr (law : r.Laws) (c : Nat) (l : List (Nat → A)) (g h : List (Nat → A) → A)
    (same : ∀ k, Eq k.length.succ l.length → r.eqv (g k) (h k)) :
    r.eqv (expand r c g l) (expand r c h l) :=
  List.rec (motive := fun l => ∀ g h : List (Nat → A) → A,
      (∀ k, Eq k.length.succ l.length → r.eqv (g k) (h k)) →
        r.eqv (expand r c g l) (expand r c h l))
    (fun _ _ _ => law.refl _)
    (fun v l ih g h same => law.sub_congr (law.mul_congr (law.refl _) (same l rfl))
      (ih (fun k => g (.cons v k)) (fun k => h (.cons v k))
        (fun k e => same (.cons v k) (congrArg Nat.succ e)))) l g h same

/-- The expansion is linear in the function. -/
theorem expand_linear (law : r.Laws) (c : Nat) (a b : A) (l : List (Nat → A))
    (g h : List (Nat → A) → A) :
    r.eqv (expand r c (fun k => r.add (r.mul a (g k)) (r.mul b (h k))) l)
      (r.add (r.mul a (expand r c g l)) (r.mul b (expand r c h l))) :=
  List.rec (motive := fun l => ∀ g h : List (Nat → A) → A,
      r.eqv (expand r c (fun k => r.add (r.mul a (g k)) (r.mul b (h k))) l)
        (r.add (r.mul a (expand r c g l)) (r.mul b (expand r c h l))))
    (fun _ _ => Polynomial.prove r law (.cons a (.cons b (.nil r))) .zero
      (((x 0).mul .zero).add ((x 1).mul .zero)) rfl)
    (fun v l ih g h => law.trans (law.sub_congr (law.refl _)
        (ih (fun k => g (.cons v k)) (fun k => h (.cons v k))))
      (Polynomial.prove r law (.cons a (.cons b (.cons (v c) (.cons (g l) (.cons (h l)
          (.cons (expand r c (fun k => g (.cons v k)) l)
            (.cons (expand r c (fun k => h (.cons v k)) l) (.nil r))))))))
        (((x 2).mul (((x 0).mul (x 3)).add ((x 1).mul (x 4)))).sub
          (((x 0).mul (x 5)).add ((x 1).mul (x 6))))
        (((x 0).mul (((x 2).mul (x 3)).sub (x 5))).add
          ((x 1).mul (((x 2).mul (x 4)).sub (x 6)))) rfl)) l g h

/-- The expansion of a function that vanishes is zero. -/
theorem expand_zero (law : r.Laws) (c : Nat) (l : List (Nat → A)) (g : List (Nat → A) → A)
    (zero : ∀ k, Eq k.length.succ l.length → r.eqv (g k) r.zero) :
    r.eqv (expand r c g l) r.zero :=
  law.trans (expand_congr r law c l g _ (fun k e => law.trans (zero k e)
      (Polynomial.prove r law (.cons (g k) (.nil r)) .zero
        ((Expr.zero.mul (x 0)).add (Expr.zero.mul (x 0))) rfl)))
    (law.trans (expand_linear r law c r.zero r.zero l g g)
      (Polynomial.prove r law (.cons (expand r c g l) (.nil r))
        ((Expr.zero.mul (x 0)).add (Expr.zero.mul (x 0))) .zero rfl))

/-- The expansion of a form is a form. -/
theorem Form.expand (law : r.Laws) (c : Nat) {g : List (Nat → A) → A} (h : Form r g) :
    Form r (expand r c g) :=
  ⟨fun p v w q same => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
        r.eqv (Determinant.expand r c g (p.append (.cons v q)))
          (Determinant.expand r c g (p.append (.cons w q))))
      (fun _ h => law.sub_congr (law.mul_congr (same c) (law.refl _))
        (expand_congr r law c q _ _ (fun k _ => h.congr .nil v w k same)))
      (fun a p ih _ h => law.sub_congr (law.mul_congr (law.refl _) (h.congr p v w q same))
        (ih _ (h.cons r a))) p g h,
    fun p a v b w q => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
        r.eqv (Determinant.expand r c g (p.append (.cons (combination r a v b w) q)))
          (r.add (r.mul a (Determinant.expand r c g (p.append (.cons v q))))
            (r.mul b (Determinant.expand r c g (p.append (.cons w q))))))
      (fun g h => law.trans (law.sub_congr (law.refl _)
          (law.trans (expand_congr r law c q _ _ (fun k _ => h.linear .nil a v b w k))
            (expand_linear r law c a b q (fun k => g (.cons v k)) (fun k => g (.cons w k)))))
        (Polynomial.prove r law (.cons a (.cons b (.cons (v c) (.cons (w c) (.cons (g q)
            (.cons (Determinant.expand r c (fun k => g (.cons v k)) q)
              (.cons (Determinant.expand r c (fun k => g (.cons w k)) q) (.nil r))))))))
          (((((x 0).mul (x 2)).add ((x 1).mul (x 3))).mul (x 4)).sub
            (((x 0).mul (x 5)).add ((x 1).mul (x 6))))
          (((x 0).mul (((x 2).mul (x 4)).sub (x 5))).add
            ((x 1).mul (((x 3).mul (x 4)).sub (x 6)))) rfl))
      (fun u p ih g h => law.trans (law.sub_congr
          (law.mul_congr (law.refl _) (h.linear p a v b w q)) (ih _ (h.cons r u)))
        (Polynomial.prove r law (.cons a (.cons b (.cons (u c)
            (.cons (g (p.append (.cons v q))) (.cons (g (p.append (.cons w q)))
              (.cons (Determinant.expand r c (fun k => g (.cons u k)) (p.append (.cons v q)))
                (.cons (Determinant.expand r c (fun k => g (.cons u k)) (p.append (.cons w q)))
                  (.nil r))))))))
          (((x 2).mul (((x 0).mul (x 3)).add ((x 1).mul (x 4)))).sub
            (((x 0).mul (x 5)).add ((x 1).mul (x 6))))
          (((x 0).mul (((x 2).mul (x 3)).sub (x 5))).add
            ((x 1).mul (((x 2).mul (x 4)).sub (x 6)))) rfl)) p g h,
    fun p v q => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
        r.eqv (Determinant.expand r c g (p.append (.cons v (.cons v q)))) r.zero)
      (fun g h => law.trans (law.sub_congr (law.refl _) (law.sub_congr (law.refl _)
          (expand_zero r law c q _ (fun k _ => h.alternating .nil v k))))
        (Polynomial.prove r law (.cons (r.mul (v c) (g (.cons v q))) (.nil r))
          ((x 0).sub ((x 0).sub .zero)) .zero rfl))
      (fun u p ih _ h => law.trans (law.sub_congr
          (law.mul_congr (law.refl _) (h.alternating p v q)) (ih _ (h.cons r u)))
        (Polynomial.prove r law (.cons (u c) (.nil r)) (((x 0).mul .zero).sub .zero) .zero rfl))
      p g h⟩

/-- The determinant of a list of rows is a form. -/
theorem minor_form (law : r.Laws) (n c : Nat) : Form r (minor r n c) :=
  Nat.rec (motive := fun n => ∀ c, Form r (minor r n c))
    (fun c =>
      have none : ∀ (p : List (Nat → A)) (v : Nat → A) (q : List (Nat → A)),
          Eq (minor r 0 c (p.append (.cons v q))) r.zero := fun p v q =>
        List.casesOn (motive := fun p => Eq (minor r 0 c (p.append (.cons v q))) r.zero) p rfl
          (fun _ _ => rfl)
      have rel : ∀ {a b : A}, Eq a b → r.eqv a b := fun {a} _ e =>
        Eq.subst (motive := r.eqv a) e (law.refl a)
      ⟨fun p v w q _ => rel ((none p v q).trans (none p w q).symm),
        fun p a v b w q => law.trans (rel (none p _ q)) (law.trans
          (Polynomial.prove r law (.cons a (.cons b (.nil r))) .zero
            (((x 0).mul .zero).add ((x 1).mul .zero)) rfl)
          (law.symm (law.add_congr (law.mul_congr (law.refl a) (rel (none p v q)))
            (law.mul_congr (law.refl b) (rel (none p w q)))))),
        fun p v _ => rel (none p v _)⟩)
    (fun _ ih c => (ih c.succ).expand r law c) n c

/-- Exchanging the first two rows changes the sign of a form. -/
theorem Form.swap (law : r.Laws) {g : List (Nat → A) → A} (h : Form r g) (v w : Nat → A)
    (q : List (Nat → A)) : r.eqv (g (.cons v (.cons w q))) (r.neg (g (.cons w (.cons v q)))) :=
  let s := combination r r.one v r.one w
  have sum : r.eqv (g (.cons s (.cons s q))) (r.add
      (r.mul r.one (r.add (r.mul r.one r.zero) (r.mul r.one (g (.cons v (.cons w q))))))
      (r.mul r.one (r.add (r.mul r.one (g (.cons w (.cons v q)))) (r.mul r.one r.zero)))) :=
    law.trans (h.linear .nil r.one v r.one w (.cons s q)) (law.add_congr
      (law.mul_congr (law.refl _) (law.trans (h.linear (.cons v .nil) r.one v r.one w q)
        (law.add_congr (law.mul_congr (law.refl _) (h.alternating .nil v q)) (law.refl _))))
      (law.mul_congr (law.refl _) (law.trans (h.linear (.cons w .nil) r.one v r.one w q)
        (law.add_congr (law.refl _) (law.mul_congr (law.refl _) (h.alternating .nil w q))))))
  law.eq_neg_of_add_eq_zero (law.trans (Polynomial.prove r law
    (.cons (g (.cons v (.cons w q))) (.cons (g (.cons w (.cons v q))) (.nil r)))
    ((x 1).add (x 0)) (((Expr.one).mul (((Expr.one).mul .zero).add ((Expr.one).mul (x 0)))).add
      ((Expr.one).mul (((Expr.one).mul (x 1)).add ((Expr.one).mul .zero)))) rfl)
    (law.trans (law.symm sum) (h.alternating .nil s q)))

/-- The function vanishes at every list of rows that contains the row `v`. -/
def Kills (v : Nat → A) (g : List (Nat → A) → A) : Prop :=
  ∀ p q : List (Nat → A), r.eqv (g (p.append (.cons v q))) r.zero

/-- A form vanishes when the first row occurs again. -/
theorem Form.kills (law : r.Laws) {g : List (Nat → A) → A} (h : Form r g) (v : Nat → A) :
    Kills r v (fun l => g (.cons v l)) :=
  fun p q => List.rec (motive := fun p => ∀ g : List (Nat → A) → A, Form r g →
      r.eqv (g (.cons v (p.append (.cons v q)))) r.zero)
    (fun _ h => h.alternating .nil v q)
    (fun u p ih _ h => law.trans (h.swap r law v u (p.append (.cons v q)))
      (law.trans (law.neg_congr (ih _ (h.cons r u))) law.neg_zero)) p g h

/-- Multiples of a row that the form ignores can be added to all listed rows. -/
theorem Form.add_multiples (law : r.Laws) (v : Nat → A) (n a : Nat) (m : Nat → Nat → A)
    (b : Nat → A) {g : List (Nat → A) → A} (h : Form r g) (kills : Kills r v g) :
    r.eqv (g (rowsFrom n a (fun i => combination r r.one (m i) (b i) v))) (g (rowsFrom n a m)) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A), Form r g → Kills r v g →
      r.eqv (g (rowsFrom n a (fun i => combination r r.one (m i) (b i) v))) (g (rowsFrom n a m)))
    (fun _ _ _ _ => law.refl _)
    (fun n ih a g h kills =>
      let rest := rowsFrom n a.succ (fun i => combination r r.one (m i) (b i) v)
      law.trans (h.linear .nil r.one (m a) (b a) v rest)
        (law.trans (law.add_congr (law.refl _) (law.mul_congr (law.refl _) (kills .nil rest)))
          (law.trans (Polynomial.prove r law (.cons (g (.cons (m a) rest)) (.cons (b a) (.nil r)))
              (((Expr.one).mul (x 0)).add ((x 1).mul .zero)) (x 0) rfl)
            (ih a.succ _ (h.cons r (m a)) (fun p => kills (.cons (m a) p)))))) n a g h kills

/-- Rows from the index `a` on that agree in the ring give the same value of a form. -/
theorem Form.rows_congr (law : r.Laws) (n a : Nat) (m m' : Nat → Nat → A)
    (same : ∀ i, Nat.le a i → ∀ j, r.eqv (m i j) (m' i j)) {g : List (Nat → A) → A}
    (h : Form r g) : r.eqv (g (rowsFrom n a m)) (g (rowsFrom n a m')) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A), Form r g →
      (∀ i, Nat.le a i → ∀ j, r.eqv (m i j) (m' i j)) →
        r.eqv (g (rowsFrom n a m)) (g (rowsFrom n a m')))
    (fun _ _ _ _ => law.refl _)
    (fun _ ih a _ h same => law.trans (h.congr .nil _ _ _ (same a (Nat.le_refl a)))
      (ih a.succ _ (h.cons r (m' a)) (fun i hi => same i (Nat.le_of_succ_le hi))))
    n a g h same

/-- Factors of the rows leave a form as their product. -/
theorem Form.scale_rows (law : r.Laws) (n a : Nat) (s : Nat → A) (m : Nat → Nat → A)
    {g : List (Nat → A) → A} (h : Form r g) :
    r.eqv (g (rowsFrom n a (fun i j => r.mul (s i) (m i j))))
      (r.mul (productFrom r n a s) (g (rowsFrom n a m))) :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A), Form r g →
      r.eqv (g (rowsFrom n a (fun i j => r.mul (s i) (m i j))))
        (r.mul (productFrom r n a s) (g (rowsFrom n a m))))
    (fun _ _ _ => law.symm (law.one_mul _))
    (fun n ih a g h =>
      let rest := rowsFrom n a.succ (fun i j => r.mul (s i) (m i j))
      have single : r.eqv (g (.cons (fun j => r.mul (s a) (m a j)) rest))
          (r.mul (s a) (g (.cons (m a) rest))) :=
        law.trans (h.congr .nil _ (combination r (s a) (m a) r.zero (m a)) rest
            (fun j => Polynomial.prove r law (.cons (s a) (.cons (m a j) (.nil r)))
              ((x 0).mul (x 1)) (((x 0).mul (x 1)).add (Expr.zero.mul (x 1))) rfl))
          (law.trans (h.linear .nil (s a) (m a) r.zero (m a) rest)
            (Polynomial.prove r law (.cons (s a) (.cons (g (.cons (m a) rest)) (.nil r)))
              (((x 0).mul (x 1)).add (Expr.zero.mul (x 1))) ((x 0).mul (x 1)) rfl))
      law.trans single (law.trans (law.mul_congr (law.refl _) (ih a.succ _ (h.cons r (m a))))
        (law.symm (law.mul_assoc _ _ _)))) n a g h

/-- The expansion along a column is zero when the listed rows are zero in this column. -/
theorem expand_of_column_zero (law : r.Laws) (c n a : Nat) (m : Nat → Nat → A)
    (zero : ∀ i, Nat.le a i → r.eqv (m i c) r.zero) (g : List (Nat → A) → A) :
    r.eqv (expand r c g (rowsFrom n a m)) r.zero :=
  Nat.rec (motive := fun n => ∀ (a : Nat) (g : List (Nat → A) → A),
      (∀ i, Nat.le a i → r.eqv (m i c) r.zero) →
        r.eqv (expand r c g (rowsFrom n a m)) r.zero)
    (fun _ _ _ => law.refl _)
    (fun n ih a g zero => law.trans (law.sub_congr
        (law.mul_congr (zero a (Nat.le_refl a)) (law.refl _))
          (ih a.succ (fun k => g (.cons (m a) k)) (fun i hi => zero i (Nat.le_of_succ_le hi))))
      (Polynomial.prove r law (.cons (g (rowsFrom n a.succ m)) (.nil r))
        ((Expr.zero.mul (x 0)).sub .zero) .zero rfl)) n a g zero

/-- Elimination with an invertible pivot. If `e` is inverse to the entry of row `a` in column `c`,
the determinant is this entry times the determinant of the remaining rows, from which multiples of
row `a` have been subtracted, on the remaining columns. -/
theorem minor_pivot (law : r.Laws) (n a c : Nat) (m : Nat → Nat → A) (e : A)
    (unit : r.eqv (r.mul (m a c) e) r.one) :
    r.eqv (minor r n.succ c (rowsFrom n.succ a m))
      (r.mul (m a c) (minor r n c.succ (rowsFrom n a.succ (fun i =>
        combination r r.one (m i) (r.neg (r.mul (m i c) e)) (m a))))) :=
  let m' := fun i => combination r r.one (m i) (r.neg (r.mul (m i c) e)) (m a)
  have form := minor_form r law n.succ c
  have rest : ∀ i, Nat.le a.succ i → r.eqv (m' i c) r.zero := fun i _ =>
    law.trans (Polynomial.prove r law (.cons (m i c) (.cons e (.cons (m a c) (.nil r))))
        (((Expr.one).mul (x 0)).add (((x 0).mul (x 1)).neg.mul (x 2)))
        ((x 0).sub ((x 0).mul ((x 2).mul (x 1)))) rfl)
      (law.trans (law.sub_congr (law.refl _) (law.mul_congr (law.refl _) unit))
        (Polynomial.prove r law (.cons (m i c) (.nil r)) ((x 0).sub ((x 0).mul .one)) .zero rfl))
  law.trans (law.symm ((form.cons r (m a)).add_multiples r law (m a) n a.succ m
      (fun i => r.neg (r.mul (m i c) e)) (form.kills r law (m a))))
    (law.trans (law.sub_congr (law.refl _) (expand_of_column_zero r law c n a.succ m' rest
        (fun k => minor r n c.succ (.cons (m a) k))))
      (Polynomial.prove r law (.cons (r.mul (m a c) (minor r n c.succ (rowsFrom n a.succ m')))
        (.nil r)) ((x 0).sub .zero) (x 0) rfl))

/-- Apply a function to every entry of a list. -/
def each {B C : Type} (f : B → C) (l : List B) : List C :=
  List.rec .nil (fun b _ rest => .cons (f b) rest) l

/-- Applying a function to every row of a list of rows. -/
theorem each_rowsFrom {B C : Type} (f : B → C) (n a : Nat) (m : Nat → B) :
    Eq (each f (rowsFrom n a m)) (rowsFrom n a (fun i => f (m i))) :=
  Nat.rec (motive := fun n => ∀ a, Eq (each f (rowsFrom n a m)) (rowsFrom n a (fun i => f (m i))))
    (fun _ => rfl) (fun _ ih a => congrArg (List.cons (f (m a))) (ih a.succ)) n a

/-- The list of `n` rows has length `n`. -/
theorem length_rowsFrom {B : Type} (n a : Nat) (m : Nat → B) : Eq (rowsFrom n a m).length n :=
  Nat.rec (motive := fun n => ∀ a, Eq (rowsFrom n a m).length n) (fun _ => rfl)
    (fun _ ih a => congrArg Nat.succ (ih a.succ)) n a

/-- Multiply the entry in column `j` of a row by `t j`. -/
def scaled (t v : Nat → A) (j : Nat) : A := r.mul (t j) (v j)

private theorem expand_scaled (law : r.Laws) (c : Nat) (t : Nat → A) (k : A)
    (l : List (Nat → A)) (g h : List (Nat → A) → A)
    (same : ∀ p, r.eqv (g (each (scaled r t) p)) (r.mul k (h p))) :
    r.eqv (expand r c g (each (scaled r t) l)) (r.mul (r.mul (t c) k) (expand r c h l)) :=
  List.rec (motive := fun l => ∀ g h : List (Nat → A) → A,
      (∀ p, r.eqv (g (each (scaled r t) p)) (r.mul k (h p))) →
        r.eqv (expand r c g (each (scaled r t) l)) (r.mul (r.mul (t c) k) (expand r c h l)))
    (fun _ _ _ => law.symm (law.mul_zero _))
    (fun v l ih g h same => law.trans (law.sub_congr (law.mul_congr (law.refl _) (same l))
        (ih (fun p => g (.cons (scaled r t v) p)) (fun p => h (.cons v p))
          (fun p => same (.cons v p))))
      (Polynomial.prove r law (.cons (t c) (.cons k (.cons (v c) (.cons (h l)
          (.cons (expand r c (fun p => h (.cons v p)) l) (.nil r))))))
        ((((x 0).mul (x 2)).mul ((x 1).mul (x 3))).sub (((x 0).mul (x 1)).mul (x 4)))
        (((x 0).mul (x 1)).mul (((x 2).mul (x 3)).sub (x 4))) rfl)) l g h same

/-- Factors of the columns leave the determinant as their product. -/
theorem minor_scaled (law : r.Laws) (n c : Nat) (t : Nat → A) (l : List (Nat → A)) :
    r.eqv (minor r n c (each (scaled r t) l)) (r.mul (productFrom r n c t) (minor r n c l)) :=
  Nat.rec (motive := fun n => ∀ (c : Nat) (l : List (Nat → A)),
      r.eqv (minor r n c (each (scaled r t) l)) (r.mul (productFrom r n c t) (minor r n c l)))
    (fun c l => List.casesOn (motive := fun l => r.eqv (minor r 0 c (each (scaled r t) l))
        (r.mul r.one (minor r 0 c l))) l (law.symm (law.one_mul _))
      (fun _ _ => law.symm (law.one_mul _)))
    (fun n ih c l => expand_scaled r law c t (productFrom r n c.succ t) l (minor r n c.succ)
      (minor r n c.succ) (ih c.succ)) n c l

/-- The product of two sequences multiplies the products. -/
theorem productFrom_mul (law : r.Laws) (n a : Nat) (f g : Nat → A) :
    r.eqv (productFrom r n a (fun i => r.mul (f i) (g i)))
      (r.mul (productFrom r n a f) (productFrom r n a g)) :=
  Nat.rec (motive := fun n => ∀ a, r.eqv (productFrom r n a (fun i => r.mul (f i) (g i)))
      (r.mul (productFrom r n a f) (productFrom r n a g)))
    (fun _ => law.symm (law.one_mul _))
    (fun n ih a => law.trans (law.mul_congr (law.refl _) (ih a.succ))
      (Polynomial.prove r law (.cons (f a) (.cons (g a) (.cons (productFrom r n a.succ f)
          (.cons (productFrom r n a.succ g) (.nil r)))))
        (((x 0).mul (x 1)).mul ((x 2).mul (x 3))) (((x 0).mul (x 2)).mul ((x 1).mul (x 3))) rfl))
    n a

/-- A product depends only on the values of its factors from the first index on. -/
theorem productFrom_congr (law : r.Laws) (n a : Nat) (f g : Nat → A)
    (same : ∀ i, Nat.le a i → r.eqv (f i) (g i)) :
    r.eqv (productFrom r n a f) (productFrom r n a g) :=
  Nat.rec (motive := fun n => ∀ a, (∀ i, Nat.le a i → r.eqv (f i) (g i)) →
      r.eqv (productFrom r n a f) (productFrom r n a g))
    (fun _ _ => law.refl _)
    (fun _ ih a same => law.mul_congr (same a (Nat.le_refl a))
      (ih a.succ (fun i hi => same i (Nat.le_of_succ_le hi)))) n a same

/-- A product of ones is one. -/
theorem productFrom_one (law : r.Laws) (n a : Nat) :
    r.eqv (productFrom r n a (fun _ => r.one)) r.one :=
  Nat.rec (motive := fun n => ∀ a, r.eqv (productFrom r n a (fun _ => r.one)) r.one)
    (fun _ => law.refl _) (fun _ ih a => law.trans (law.one_mul _) (ih a.succ)) n a

end Omega.Determinant
