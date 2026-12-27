/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Basic
public import OmegaMath.Geometry.BargmannGram.Identities
public import OmegaMath.Geometry.Cayley3D.Matrix
public import OmegaMath.Matrix.LagrangeSchur.Gram
public import OmegaMath.Matrix.Mat2

/-!
Omega original.

The determinant of general size agrees with the explicit formulas for the sizes two, three and four.
The formulas are stated over every commutative ring and then for the matrices of fixed size with
their own determinant functions.
-/

noncomputable section

@[expose] public section

namespace Omega.Determinant

open Polynomial (Expr Variables)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The entry of a list at a position, or the default value beyond the end. -/
def entry {B : Type} (default : B) (l : List B) (k : Nat) : B :=
  List.rec (motive := fun _ => Nat → B) (fun _ => default)
    (fun a _ rest k => Nat.rec (motive := fun _ => B) a (fun k _ => rest k) k) l k

/-- The determinant of a matrix of size two with the rows `(a, b)` and `(c, d)`. -/
def formulaTwo (a b c d : A) : A := r.sub (r.mul a d) (r.mul b c)

/-- The determinant of a matrix of size three, expanded along the first row. -/
def formulaThree (a b c d e f g h i : A) : A :=
  r.add (r.sub (r.mul a (formulaTwo r e f h i)) (r.mul b (formulaTwo r d f g i))) (r.mul c
    (formulaTwo r d e g h))

/-- The determinant of a matrix of size four with the rows `u`, `v`, `w`, `t`, expanded along the
first row. -/
def formulaFour (u v w t : Nat → A) : A :=
  r.sub (r.add (r.sub
    (r.mul (u 0) (formulaThree r (v 1) (v 2) (v 3) (w 1) (w 2) (w 3) (t 1) (t 2) (t 3)))
    (r.mul (u 1) (formulaThree r (v 0) (v 2) (v 3) (w 0) (w 2) (w 3) (t 0) (t 2) (t 3))))
    (r.mul (u 2) (formulaThree r (v 0) (v 1) (v 3) (w 0) (w 1) (w 3) (t 0) (t 1) (t 3))))
    (r.mul (u 3) (formulaThree r (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) (t 0) (t 1) (t 2)))

private def exprRing : CommRingOps Expr Eq where
  constant := fun b => Bool.rec .zero .one b
  add := .add
  mul := .mul
  neg := .neg

/-- The determinant of size two is `m 0 0 * m 1 1 - m 0 1 * m 1 0`. -/
theorem det_two (law : r.Laws) (m : Nat → Nat → A) :
    r.eqv (det r 2 m) (formulaTwo r (m 0 0) (m 0 1) (m 1 0) (m 1 1)) :=
  let v := fun i j : Nat => Expr.var (Nat.add (Nat.mul 2 i) j)
  Polynomial.prove r law (.cons (m 0 0) (.cons (m 0 1) (.cons (m 1 0) (.cons (m 1 1) (.nil r)))))
    (det exprRing 2 v) (formulaTwo exprRing (v 0 0) (v 0 1) (v 1 0) (v 1 1)) rfl

/-- The determinant of size three is given by the expansion along the first row. -/
theorem det_three (law : r.Laws) (m : Nat → Nat → A) :
    r.eqv (det r 3 m) (formulaThree r (m 0 0) (m 0 1) (m 0 2) (m 1 0) (m 1 1) (m 1 2) (m 2 0)
      (m 2 1)
      (m 2 2)) :=
  let v := fun i j : Nat => Expr.var (Nat.add (Nat.mul 3 i) j)
  Polynomial.prove r law (.cons (m 0 0) (.cons (m 0 1) (.cons (m 0 2) (.cons (m 1 0) (.cons (m 1 1)
      (.cons (m 1 2) (.cons (m 2 0) (.cons (m 2 1) (.cons (m 2 2) (.nil r))))))))))
    (det exprRing 3 v)
    (formulaThree exprRing (v 0 0) (v 0 1) (v 0 2) (v 1 0) (v 1 1) (v 1 2) (v 2 0) (v 2 1)
      (v 2 2)) rfl

/-- The determinant of size four is given by the expansion along the first row. -/
theorem det_four (law : r.Laws) (m : Nat → Nat → A) :
    r.eqv (det r 4 m) (formulaFour r (m 0) (m 1) (m 2) (m 3)) :=
  let v := fun i j : Nat => Expr.var (Nat.add (Nat.mul 4 i) j)
  Polynomial.prove r law (.cons (m 0 0) (.cons (m 0 1) (.cons (m 0 2) (.cons (m 0 3)
      (.cons (m 1 0) (.cons (m 1 1) (.cons (m 1 2) (.cons (m 1 3)
      (.cons (m 2 0) (.cons (m 2 1) (.cons (m 2 2) (.cons (m 2 3)
      (.cons (m 3 0) (.cons (m 3 1) (.cons (m 3 2) (.cons (m 3 3) (.nil r)))))))))))))))))
    (det exprRing 4 v) (formulaFour exprRing (v 0) (v 1) (v 2) (v 3)) rfl

/-- The matrix with the listed rows. -/
def ofRows (zero : A) (l : List (List A)) (i j : Nat) : A := entry zero (entry .nil l i) j

/-- The determinant of an integer matrix of size two is the determinant of general size. -/
theorem det_eq_mat2_det (m : Mat2) :
    Eq (det intRing 2 (ofRows Int.zero
      (.cons (.cons m.a (.cons m.b .nil)) (.cons (.cons m.c (.cons m.d .nil)) .nil)))) m.det :=
  det_two intRing intRingLaws _

/-- The entries of an integer matrix of size three by row and column. -/
def mat3Entries (m : Mat3) : Nat → Nat → Int :=
  let row := fun v : Vec3 => List.cons v.x (.cons v.y (.cons v.z .nil))
  ofRows Int.zero (.cons (row m.row1) (.cons (row m.row2) (.cons (row m.row3) .nil)))

/-- The determinant of an integer matrix of size three is the determinant of general size. -/
theorem det_eq_mat3_det (m : Mat3) : Eq (det intRing 3 (mat3Entries m)) m.det :=
  let v := fun i j : Nat => Expr.var (Nat.add (Nat.mul 3 i) j)
  let e := mat3Entries m
  Polynomial.prove intRing intRingLaws (.cons (e 0 0) (.cons (e 0 1) (.cons (e 0 2) (.cons (e 1 0)
      (.cons (e 1 1) (.cons (e 1 2) (.cons (e 2 0) (.cons (e 2 1) (.cons (e 2 2)
        (.nil intRing))))))))))
    (det exprRing 3 v)
    (((v 0 0).mul (((v 1 1).mul (v 2 2)).sub ((v 1 2).mul (v 2 1)))).add
      (((v 0 1).mul (((v 1 2).mul (v 2 0)).sub ((v 1 0).mul (v 2 2)))).add
        ((v 0 2).mul (((v 1 0).mul (v 2 1)).sub ((v 1 1).mul (v 2 0)))))) rfl

/-- The determinant of a rational matrix of size three with a common denominator is the determinant
of general size of the numerators, divided by the cube of the denominator. -/
theorem det_eq_ratMat3_det (m : RatMat3) :
    Eq (IntRatio.value (det intRing 3 (mat3Entries m.num)) ((m.den.mul m.den).mul m.den)) m.det :=
  congrArg (fun d => IntRatio.value d ((m.den.mul m.den).mul m.den)) (det_eq_mat3_det m.num)

/-- The Gram determinant of a list of pairs is the determinant of general size of the matrix of the
sums of products. -/
theorem det_eq_gramDet (law : r.Laws) (l : LagrangeSchur.Sequence
  (LagrangeSchur.CoordinatePair A)) :
    r.eqv (det r 2 (ofRows r.zero
      (.cons (.cons (LagrangeSchur.sumU2 r l) (.cons (LagrangeSchur.sumUV r l) .nil))
        (.cons (.cons (LagrangeSchur.sumUV r l) (.cons (LagrangeSchur.sumV2 r l) .nil)) .nil))))
      (LagrangeSchur.gramDet r l) := det_two r law _

/-- The formula for the Gram determinant of three vectors is the determinant of general size of the
symmetric matrix with the diagonal `a`, `b`, `c` and the products `p`, `q`, `s` beside it. -/
theorem det_eq_gramNumerator (a b c p q s : Int) :
    Eq (det intRing 3 (ofRows Int.zero (.cons (.cons a (.cons p (.cons s .nil)))
      (.cons (.cons p (.cons b (.cons q .nil))) (.cons (.cons s (.cons q (.cons c .nil))) .nil)))))
      (Geometry.BargmannGram.gramNumerator a b c p q s) :=
  let v := fun i : Nat => Expr.var i
  Polynomial.prove intRing intRingLaws (.cons a (.cons b (.cons c (.cons p (.cons q (.cons s
      (.nil intRing))))))) (det exprRing 3 (ofRows .zero
        (.cons (.cons (v 0) (.cons (v 3) (.cons (v 5) .nil)))
          (.cons (.cons (v 3) (.cons (v 1) (.cons (v 4) .nil)))
            (.cons (.cons (v 5) (.cons (v 4) (.cons (v 2) .nil))) .nil)))))
    (((((v 0).mul (v 1)).mul (v 2)).add (Expr.two.mul (((v 3).mul (v 4)).mul (v 5)))).sub
      ((((v 3).square.mul (v 2)).add ((v 4).square.mul (v 0))).add ((v 5).square.mul (v 1)))) rfl

end Omega.Determinant
