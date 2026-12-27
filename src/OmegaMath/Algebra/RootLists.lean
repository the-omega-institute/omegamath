/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Products over pairs of listed roots: the discriminant of a list and the product of all differences
between two lists, in any commutative ring.
-/

noncomputable section

@[expose] public section

namespace Omega.RootLists

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The product of the differences `a - b` over the entries `b` of a list. -/
def differencesFrom (a : A) (l : List A) : A :=
  List.rec r.one (fun b _ rest => r.mul (r.sub a b) rest) l

/-- The product of all differences between the entries of a first and a second list. -/
def crossProduct (l m : List A) : A :=
  List.rec r.one (fun a _ rest => r.mul (differencesFrom r a m) rest) l

/-- The product of the squared differences over all unordered pairs of positions in a list. -/
def discriminant (l : List A) : A :=
  List.rec r.one (fun a l rest => r.mul (r.square (differencesFrom r a l)) rest) l

/-- The product of differences from one element over a concatenated list splits. -/
theorem differencesFrom_append (law : r.Laws) (a : A) (l m : List A) :
    r.eqv (differencesFrom r a (l.append m))
      (r.mul (differencesFrom r a l) (differencesFrom r a m)) :=
  List.rec (motive := fun l => r.eqv (differencesFrom r a (l.append m))
      (r.mul (differencesFrom r a l) (differencesFrom r a m)))
    (law.symm (law.one_mul _))
    (fun b _ ih => law.trans (law.mul_congr (law.refl (r.sub a b)) ih)
      (law.symm (law.mul_assoc _ _ _))) l

/-- The discriminant of a concatenated list of roots is the product of both discriminants and of
the square of the product of all differences between the lists. Repeated roots are allowed. -/
theorem discriminant_append (law : r.Laws) (l m : List A) :
    r.eqv (discriminant r (l.append m))
      (r.mul (r.mul (discriminant r l) (discriminant r m)) (r.square (crossProduct r l m))) :=
  let x : Expr := .var 0
  let y : Expr := .var 1
  let z : Expr := .var 2
  let w : Expr := .var 3
  List.rec (motive := fun l => r.eqv (discriminant r (l.append m))
      (r.mul (r.mul (discriminant r l) (discriminant r m)) (r.square (crossProduct r l m))))
    (Polynomial.prove r law (.cons (discriminant r m) (.nil r)) x
      (((Expr.one).mul x).mul (Expr.one).square) rfl)
    (fun a l ih =>
      have split := differencesFrom_append r law a l m
      law.trans (law.mul_congr (law.mul_congr split split) ih)
        (Polynomial.prove r law (.cons (discriminant r m) (.cons (differencesFrom r a l)
            (.cons (differencesFrom r a m) (.cons (discriminant r l)
              (.cons (crossProduct r l m) (.nil r))))))
          ((y.mul z).square.mul ((w.mul x).mul (Expr.var 4).square))
          (((y.square.mul w).mul x).mul (z.mul (.var 4)).square) rfl)) l

/-- The factorization of a monic polynomial over a concatenated list of roots. -/
theorem value_append (law : r.Laws) (a : A) (l m : List A) :
    r.eqv (crossProduct r (.cons a .nil) (l.append m))
      (r.mul (crossProduct r (.cons a .nil) l) (crossProduct r (.cons a .nil) m)) :=
  law.trans (law.mul_one _) (law.trans (differencesFrom_append r law a l m)
    (law.symm (law.mul_congr (law.mul_one _) (law.mul_one _))))

end Omega.RootLists
