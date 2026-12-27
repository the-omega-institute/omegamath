/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Basic

/-!
Omega original.

The determinant of a matrix with the entries `1/(x i + y j)`, in any commutative ring that contains
these inverses, and the determinants with one additional row or column of ones.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

private def x (i : Nat) : Expr := .var i

/-- The product of `x k - x j` over all `a ≤ j < k < a+n`. -/
def differences (n a : Nat) (f : Nat → A) : A :=
  Nat.rec (motive := fun _ => Nat → A) (fun _ => r.one)
    (fun n next a => r.mul (productFrom r n a.succ (fun k => r.sub (f k) (f a))) (next a.succ))
    n a

/-- The product of `f i j` over `a ≤ i < a+n` and `c ≤ j < c+m`. -/
def grid (n m a c : Nat) (f : Nat → Nat → A) : A :=
  productFrom r n a (fun i => productFrom r m c (f i))

/-- A grid product with its first column split off. -/
theorem grid_succ_column (law : r.Laws) (n m a c : Nat) (f : Nat → Nat → A) :
    r.eqv (grid r n m.succ a c f)
      (r.mul (productFrom r n a (fun i => f i c)) (grid r n m a c.succ f)) :=
  productFrom_mul r law n a (fun i => f i c) (fun i => productFrom r m c.succ (f i))

private theorem inverse_product (law : r.Laws) (n a : Nat) (f g : Nat → A)
    (unit : ∀ i, r.eqv (r.mul (f i) (g i)) r.one) :
    r.eqv (r.mul (productFrom r n a f) (productFrom r n a g)) r.one :=
  law.trans (law.symm (productFrom_mul r law n a f g))
    (law.trans (productFrom_congr r law n a _ _ (fun i _ => unit i)) (productFrom_one r law n a))

/-- Replace a factor `p * q` that equals one. -/
private theorem drop_unit (law : r.Laws) {p t s : A} (unit : r.eqv p r.one)
    (h : r.eqv t (r.mul p s)) : r.eqv t s :=
  law.trans h (law.trans (law.mul_congr unit (law.refl s)) (law.one_mul s))

private theorem eliminated_entry (law : r.Laws) (xi xa yj yc p q s : A)
    (hp : r.eqv (r.mul p (r.add xi yj)) r.one) (hq : r.eqv (r.mul q (r.add xi yc)) r.one)
    (hs : r.eqv (r.mul s (r.add xa yj)) r.one) :
    r.eqv (r.add (r.mul r.one p) (r.mul (r.neg (r.mul q (r.add xa yc))) s))
      (r.mul (r.mul (r.sub xi xa) q) (r.mul (r.mul (r.sub yj yc) s) p)) :=
  let vars : Variables A := .cons xi (.cons xa (.cons yj (.cons yc (.cons p (.cons q
    (.cons s (.nil r)))))))
  law.symm (law.trans
    (Polynomial.prove r law vars
      ((((x 0).sub (x 1)).mul (x 5)).mul ((((x 2).sub (x 3)).mul (x 6)).mul (x 4)))
      ((((((x 5).mul ((x 0).add (x 3))).mul ((x 6).mul ((x 1).add (x 2)))).mul (x 4))).add
        (((x 4).mul ((x 0).add (x 2))).mul (((x 5).mul ((x 1).add (x 3))).neg.mul (x 6)))) rfl)
    (law.add_congr (law.mul_congr (law.trans (law.mul_congr hq hs) (law.one_mul _)) (law.refl p))
      (law.trans (law.mul_congr hp (law.refl _)) (law.one_mul _))))

/-- The product form of the determinant of the matrix `u` with `u i j (x i + y j) = 1`, for the
rows from `a` on and the columns from `c` on. Repeated values are allowed. -/
theorem minor_cauchy (law : r.Laws) (n a c : Nat) (f g : Nat → A) (u : Nat → Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.add (f i) (g j))) r.one) :
    r.eqv (r.mul (minor r n c (rowsFrom n a u))
        (grid r n n a c (fun i j => r.add (f i) (g j))))
      (r.mul (differences r n a f) (differences r n c g)) :=
  Nat.rec (motive := fun n => ∀ a c,
      r.eqv (r.mul (minor r n c (rowsFrom n a u))
          (grid r n n a c (fun i j => r.add (f i) (g j))))
        (r.mul (differences r n a f) (differences r n c g)))
    (fun _ _ => law.refl _)
    (fun n ih a c =>
      let sum := fun i j => r.add (f i) (g j)
      let dx := fun i => r.sub (f i) (f a)
      let dy := fun j => r.sub (g j) (g c)
      let sx := fun i => r.mul (dx i) (u i c)
      let sy := fun j => r.mul (dy j) (u a j)
      let inner := minor r n c.succ (rowsFrom n a.succ u)
      have pivot := minor_pivot r law n a c u (sum a c) (unit a c)
      have entries := (minor_form r law n c.succ).rows_congr r law n a.succ _
        (fun i j => r.mul (sx i) (scaled r sy (u i) j)) (fun i _ j =>
          eliminated_entry r law (f i) (f a) (g j) (g c) (u i j) (u i c) (u a j) (unit i j)
            (unit i c) (unit a j))
      have rows := (minor_form r law n c.succ).scale_rows r law n a.succ sx
        (fun i => scaled r sy (u i))
      have columns : r.eqv (minor r n c.succ (rowsFrom n a.succ (fun i => scaled r sy (u i))))
          (r.mul (productFrom r n c.succ sy) inner) :=
        Eq.subst (motive := fun l => r.eqv (minor r n c.succ l)
            (r.mul (productFrom r n c.succ sy) inner)) (each_rowsFrom (scaled r sy) n a.succ u)
          (minor_scaled r law n c.succ sy (rowsFrom n a.succ u))
      have value : r.eqv (minor r n.succ c (rowsFrom n.succ a u))
          (r.mul (u a c) (r.mul (r.mul (productFrom r n a.succ dx)
              (productFrom r n a.succ (fun i => u i c)))
            (r.mul (r.mul (productFrom r n c.succ dy) (productFrom r n c.succ (u a))) inner))) :=
        law.trans pivot (law.mul_congr (law.refl _) (law.trans entries (law.trans rows
          (law.mul_congr (productFrom_mul r law n a.succ dx (fun i => u i c))
            (law.trans columns (law.mul_congr (productFrom_mul r law n c.succ dy (u a))
              (law.refl _)))))))
      have denominators : r.eqv (grid r n.succ n.succ a c sum)
          (r.mul (r.mul (sum a c) (productFrom r n c.succ (sum a)))
            (r.mul (productFrom r n a.succ (fun i => sum i c))
              (grid r n n a.succ c.succ sum))) :=
        law.mul_congr (law.refl _) (grid_succ_column r law n n a.succ c sum)
      have ux := inverse_product r law n a.succ (fun i => u i c) (fun i => sum i c)
        (fun i => unit i c)
      have uy := inverse_product r law n c.succ (u a) (sum a) (unit a)
      have units := law.trans (law.mul_congr (unit a c) (law.trans (law.mul_congr ux uy)
        (law.one_mul _))) (law.one_mul _)
      law.trans (law.mul_congr value denominators)
        (drop_unit r law units (law.trans
          (Polynomial.prove r law (.cons (u a c) (.cons (productFrom r n a.succ dx)
              (.cons (productFrom r n a.succ (fun i => u i c)) (.cons (productFrom r n c.succ dy)
                (.cons (productFrom r n c.succ (u a)) (.cons inner (.cons (sum a c)
                  (.cons (productFrom r n c.succ (sum a))
                    (.cons (productFrom r n a.succ (fun i => sum i c))
                      (.cons (grid r n n a.succ c.succ sum) (.nil r)))))))))))
            (((x 0).mul (((x 1).mul (x 2)).mul (((x 3).mul (x 4)).mul (x 5)))).mul
              (((x 6).mul (x 7)).mul ((x 8).mul (x 9))))
            ((((x 0).mul (x 6)).mul (((x 2).mul (x 8)).mul ((x 4).mul (x 7)))).mul
              (((x 1).mul (x 3)).mul ((x 5).mul (x 9)))) rfl)
          (law.mul_congr (law.refl _) (law.trans
            (law.mul_congr (law.refl _) (ih a.succ c.succ))
            (Polynomial.prove r law (.cons (productFrom r n a.succ dx)
                (.cons (productFrom r n c.succ dy) (.cons (differences r n a.succ f)
                  (.cons (differences r n c.succ g) (.nil r)))))
              (((x 0).mul (x 1)).mul ((x 2).mul (x 3)))
              (((x 0).mul (x 2)).mul ((x 1).mul (x 3))) rfl))))) ) n a c

/-- The determinant of the `n` by `n` matrix `u` with `u i j (x i + y j) = 1`, multiplied by the
product of all `x i + y j`, is the product of `(x k - x j)(y k - y j)` over `j < k < n`. -/
theorem det_cauchy (law : r.Laws) (n : Nat) (f g : Nat → A) (u : Nat → Nat → A)
    (unit : ∀ i j, r.eqv (r.mul (u i j) (r.add (f i) (g j))) r.one) :
    r.eqv (r.mul (det r n u) (grid r n n 0 0 (fun i j => r.add (f i) (g j))))
      (r.mul (differences r n 0 f) (differences r n 0 g)) :=
  minor_cauchy r law n 0 0 f g u unit

end Omega.Determinant
