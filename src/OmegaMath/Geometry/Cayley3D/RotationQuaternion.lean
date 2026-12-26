/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.AdjointMatrix

/-!
Omega original.

Every rational special orthogonal three-by-three matrix is the rotation matrix of a nonzero
integer quaternion, and that quaternion is unique up to its rational ray.
When the trace differs from minus one, the quaternion is read directly from the entries.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace Mat3

open Quaternion.Polynomial

def trace (a : Mat3) : Int := a.row1.x.add (a.row2.y.add a.row3.z)

/-- The matrix of signed two-by-two minors. -/
def cofactor (a : Mat3) : Mat3 :=
  let b := a.row1
  let c := a.row2
  let d := a.row3
  let cross := fun u v : Vec3 => Vec3.mk ((u.y.mul v.z).sub (u.z.mul v.y))
    ((u.z.mul v.x).sub (u.x.mul v.z)) ((u.x.mul v.y).sub (u.y.mul v.x))
  ⟨cross c d, cross d b, cross b c⟩

private def cofactorExpr (a : ExprMat) : ExprMat :=
  let b := a.row1
  let c := a.row2
  let d := a.row3
  let cross := fun u v : ExprVec => ExprVec.mk ((u.y.mul v.z).sub (u.z.mul v.y))
    ((u.z.mul v.x).sub (u.x.mul v.z)) ((u.x.mul v.y).sub (u.y.mul v.x))
  ⟨cross c d, cross d b, cross b c⟩

private def nine (n : Nat) : Nat := n.succ.succ.succ.succ.succ.succ.succ.succ.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem mul_assoc (a b c : Mat3) : Eq ((a.mul b).mul c) (a.mul (b.mul c)) :=
  let A := ExprMat.variables Nat.zero
  let B := ExprMat.variables (nine Nat.zero)
  let C := ExprMat.variables (nine (nine Nat.zero))
  ((A.mul B).mul C).sound (A.mul (B.mul C)) (.matrix a (.matrix b (.matrix c .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem transpose_mul (a b : Mat3) :
    Eq (a.mul b).transpose (b.transpose.mul a.transpose) :=
  let A := ExprMat.variables Nat.zero
  let B := ExprMat.variables (nine Nat.zero)
  (A.mul B).transpose.sound (B.transpose.mul A.transpose) (.matrix a (.matrix b .nil)) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The determinant of a product is the product of the determinants. -/
theorem det_mul (a b : Mat3) : Eq (a.mul b).det (a.det.mul b.det) :=
  let A := ExprMat.variables Nat.zero
  let B := ExprMat.variables (nine Nat.zero)
  (A.mul B).det.sound (A.det.mul B.det) (.matrix a (.matrix b .nil)) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The cofactor matrix times the transpose is the determinant times the identity. -/
theorem cofactor_mul_transpose (a : Mat3) :
    Eq (a.cofactor.mul a.transpose) (diagonal a.det) :=
  let A := ExprMat.variables Nat.zero
  ((cofactorExpr A).mul A.transpose).sound (ExprMat.diagonal A.det) (.matrix a .nil) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem diagonal_mul (k : Int) (a : Mat3) : Eq ((diagonal k).mul a) (scale k a) :=
  let K := Expr.var Nat.zero
  let A := ExprMat.variables Nat.zero.succ
  ((ExprMat.diagonal K).mul A).sound (A.scale K) (.cons k (.matrix a .nil)) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem mul_diagonal (k : Int) (a : Mat3) : Eq (a.mul (diagonal k)) (scale k a) :=
  let K := Expr.var Nat.zero
  let A := ExprMat.variables Nat.zero.succ
  (A.mul (ExprMat.diagonal K)).sound (A.scale K) (.cons k (.matrix a .nil)) rfl

theorem scale_diagonal (k l : Int) : Eq (scale k (diagonal l)) (diagonal (k.mul l)) :=
  (congrArg (scale k) (diagonal_eq_scale_one l)).trans
    ((scale_mul one k l).trans (diagonal_eq_scale_one (k.mul l)).symm)

/-- An integer matrix is a rotation with common denominator `d` when its columns are orthogonal
of squared length `d²` and its determinant is `d³`. -/
def IsRotation (a : Mat3) (d : Int) : Prop :=
  And (Eq (a.transpose.mul a) (diagonal (d.mul d))) (Eq a.det ((d.mul d).mul d))

/-- Every entry of a rotation is its own cofactor, up to the common denominator. -/
theorem IsRotation.cofactor_eq {a : Mat3} {d : Int} (h : IsRotation a d)
    (hd : Not (Eq d Int.zero)) : Eq a.cofactor (scale d a) :=
  scale_cancel (Int.mul_ne_zero hd hd)
    ((mul_diagonal (d.mul d) a.cofactor).symm.trans
      ((congrArg a.cofactor.mul h.left.symm).trans
        ((mul_assoc a.cofactor a.transpose a).symm.trans
          ((congrArg (fun m : Mat3 => m.mul a) (cofactor_mul_transpose a)).trans
            ((diagonal_mul a.det a).trans
              ((congrArg (fun n : Int => scale n a) h.right).trans
                (scale_mul a (d.mul d) d).symm))))))

/-- The rows of a rotation are orthogonal as well. -/
theorem IsRotation.rows {a : Mat3} {d : Int} (h : IsRotation a d)
    (hd : Not (Eq d Int.zero)) : Eq (a.mul a.transpose) (diagonal (d.mul d)) :=
  scale_cancel hd
    ((((congrArg (fun m : Mat3 => m.mul (a.transpose)) (h.cofactor_eq hd)).trans
        ((congrArg (scale d a).mul (scale_one a.transpose).symm).trans
          ((scale_mul_scale a a.transpose d Int.one).trans
            (congrArg (fun n : Int => scale n (a.mul a.transpose)) (Int.mul_one d))))).symm.trans
      (cofactor_mul_transpose a)).trans
        ((congrArg diagonal (h.right.trans (Int.mul_assoc d d d))).trans
          (scale_diagonal d (d.mul d)).symm))

/-- Rotations with denominators `d` and `e` multiply to a rotation with denominator `d e`. -/
theorem IsRotation.mul {a b : Mat3} {d e : Int} (h : IsRotation a d) (g : IsRotation b e) :
    IsRotation (a.mul b) (d.mul e) :=
  let m := d.mul d
  let n := e.mul e
  And.intro
    ((congrArg (fun t : Mat3 => t.mul (a.mul b)) (transpose_mul a b)).trans
      ((mul_assoc b.transpose a.transpose (a.mul b)).trans
        ((congrArg b.transpose.mul ((mul_assoc a.transpose a b).symm.trans
          ((congrArg (fun t : Mat3 => t.mul b) h.left).trans (diagonal_mul m b)))).trans
          ((congrArg (fun t : Mat3 => t.mul (scale m b)) (scale_one b.transpose).symm).trans
            ((scale_mul_scale b.transpose b Int.one m).trans
              ((Eq.map₂ scale (Int.one_mul m) g.left).trans
                ((scale_diagonal m n).trans
                  (congrArg diagonal (Int.mul_mul_mul_comm d d e e)))))))))
    ((det_mul a b).trans ((Eq.map₂ Int.mul h.right g.right).trans
      ((Int.mul_mul_mul_comm m d n e).trans
        (congrArg (fun t : Int => t.mul (d.mul e)) (Int.mul_mul_mul_comm d d e e)))))

end Mat3

namespace Geometry.Cayley3D

open Quaternion.Polynomial

/-- The unnormalized quaternion read from the entries of a matrix with common denominator `d`.
Its scalar part is `d` plus the trace, and its vector part is the axis of `a - aᵀ`. -/
def entryQuaternion (a : Mat3) (d : Int) : Quaternion :=
  ⟨d.add a.trace, a.row3.y.sub a.row2.z, a.row1.z.sub a.row3.x, a.row2.x.sub a.row1.y⟩

private def entryExpr (a : ExprMat) (d : Expr) : Coordinates :=
  ⟨d.add (a.row1.x.add (a.row2.y.add a.row3.z)), a.row3.y.sub a.row2.z, a.row1.z.sub a.row3.x,
    a.row2.x.sub a.row1.y⟩

private def addMat (a b : ExprMat) : ExprMat :=
  let row := fun u v : ExprVec => ExprVec.mk (u.x.add v.x) (u.y.add v.y) (u.z.add v.z)
  ⟨row a.row1 b.row1, row a.row2 b.row2, row a.row3 b.row3⟩

private def traceExpr (a : ExprMat) : Expr := a.row1.x.add (a.row2.y.add a.row3.z)

private def four : Expr := Expr.one.double.double

private def four' : Int := (Int.one.add Int.one).add (Int.one.add Int.one)

/-- The rotation numerator of the entry quaternion, written through the entries `m`, the
cofactors `x`, the column products `f` and the row products `g`. -/
private def numeratorForm (d : Expr) (m x f g : ExprMat) : ExprMat :=
  let two := Expr.one.double
  let e := addMat x (m.scale d.neg)
  let s := ExprMat.diagonal (d.mul d).neg
  let p := addMat f s
  let q := addMat g s
  addMat (m.scale (four.mul (d.add (traceExpr m))))
    (addMat ((addMat e e.transpose).scale two) (addMat ((addMat p q).scale two.neg)
      (ExprMat.diagonal ((traceExpr p).sub (two.mul (traceExpr e))))))

private def normForm (d : Expr) (m x f : ExprMat) : Expr :=
  let e := addMat x (m.scale d.neg)
  let p := addMat f (ExprMat.diagonal (d.mul d).neg)
  ((four.mul d).mul (d.add (traceExpr m))).add
    ((traceExpr p).add (Expr.one.double.mul (traceExpr e)))

private def cofactorForm (a : ExprMat) : ExprMat :=
  let b := a.row1
  let c := a.row2
  let d := a.row3
  let cross := fun u v : ExprVec => ExprVec.mk ((u.y.mul v.z).sub (u.z.mul v.y))
    ((u.z.mul v.x).sub (u.x.mul v.z)) ((u.x.mul v.y).sub (u.y.mul v.x))
  ⟨cross c d, cross d b, cross b c⟩

private def nine (n : Nat) : Nat := n.succ.succ.succ.succ.succ.succ.succ.succ.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem entry_numerator (a : Mat3) (d : Int) (h : a.IsRotation d)
    (hd : Not (Eq d Int.zero)) :
    Eq (adjointMatrixNum (entryQuaternion a d))
      (Mat3.scale (four'.mul (entryQuaternion a d).w) a) :=
  let D := Expr.var Nat.zero
  let i := Nat.zero.succ
  let M := ExprMat.variables i
  let X := ExprMat.variables (nine i)
  let F := ExprMat.variables (nine (nine i))
  let G := ExprMat.variables (nine (nine (nine i)))
  let v := Values.cons d (.matrix a .nil)
  let w := fun x f g : Mat3 =>
    Values.cons d (.matrix a (.matrix x (.matrix f (.matrix g .nil))))
  let form := fun x f g : Mat3 => (numeratorForm D M X F G).eval (w x f g)
  let e := d.mul d
  have first : Eq (adjointMatrixNum (entryQuaternion a d))
      (form a.cofactor (a.transpose.mul a) (a.mul a.transpose)) :=
    (ExprMat.adjoint (entryExpr M D)).sound
      (numeratorForm D M (cofactorForm M) (M.transpose.mul M) (M.mul M.transpose)) v rfl
  have second : Eq (form (Mat3.scale d a) (Mat3.diagonal e) (Mat3.diagonal e))
      (Mat3.scale (four'.mul (entryQuaternion a d).w) a) :=
    (numeratorForm D M (M.scale D) (ExprMat.diagonal (D.mul D)) (ExprMat.diagonal (D.mul D))).sound
      (M.scale (four.mul (entryExpr M D).w)) v rfl
  first.trans ((congrArg (fun x : Mat3 => form x (a.transpose.mul a) (a.mul a.transpose))
    (h.cofactor_eq hd)).trans ((Eq.map₂ (form (Mat3.scale d a)) h.left (h.rows hd)).trans second))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem entry_norm (a : Mat3) (d : Int) (h : a.IsRotation d)
    (hd : Not (Eq d Int.zero)) :
    Eq ((entryQuaternion a d).dot (entryQuaternion a d))
      (d.mul (four'.mul (entryQuaternion a d).w)) :=
  let D := Expr.var Nat.zero
  let i := Nat.zero.succ
  let M := ExprMat.variables i
  let X := ExprMat.variables (nine i)
  let F := ExprMat.variables (nine (nine i))
  let v := Values.cons d (.matrix a .nil)
  let form := fun x f : Mat3 =>
    (normForm D M X F).eval (.cons d (.matrix a (.matrix x (.matrix f .nil))))
  have first : Eq ((entryQuaternion a d).dot (entryQuaternion a d))
      (form a.cofactor (a.transpose.mul a)) :=
    ((entryExpr M D).dot (entryExpr M D)).sound
      (normForm D M (cofactorForm M) (M.transpose.mul M)) v rfl
  have second : Eq (form (Mat3.scale d a) (Mat3.diagonal (d.mul d)))
      (d.mul (four'.mul (entryQuaternion a d).w)) :=
    (normForm D M (M.scale D) (ExprMat.diagonal (D.mul D))).sound
      (D.mul (four.mul (entryExpr M D).w)) v rfl
  first.trans ((Eq.map₂ form (h.cofactor_eq hd) h.left).trans second)

/-- The integer numerator and the positive denominator of a rational special orthogonal matrix
satisfy the three-dimensional rotation equations. -/
theorem isRotation_of_specialOrthogonal {r : RatMat3} (h : r.SpecialOrthogonal) :
    r.num.IsRotation (Int.ofNat r.den) :=
  let d := Int.ofNat r.den
  have hn : Not (Eq r.den Nat.zero) := Nat.succ_ne_zero r.denPred
  have hdd : Not (Eq (r.den.mul r.den) Nat.zero) := fun e => (Nat.mul_eq_zero.mp e).elim hn hn
  have hddd : Not (Eq ((r.den.mul r.den).mul r.den) Nat.zero) :=
    fun e => (Nat.mul_eq_zero.mp e).elim hdd hn
  And.intro
    ((Mat3.scale_one (r.num.transpose.mul r.num)).symm.trans (h.left.trans
      ((congrArg (fun n : Nat => Mat3.scale (Int.ofNat n) Mat3.one)
        (RatMat3.den_mul r.transpose r)).trans (Mat3.diagonal_eq_scale_one (d.mul d)).symm)))
    ((Int.mul_one r.num.det).symm.trans
      (((IntRatio.value_cross_iff r.num.det Int.one ((r.den.mul r.den).mul r.den) Nat.one hddd
        (Nat.succ_ne_zero Nat.zero)).mp h.right).trans (Int.one_mul _)))

/-- The converse of the previous statement. -/
theorem specialOrthogonal_of_isRotation {r : RatMat3}
    (h : r.num.IsRotation (Int.ofNat r.den)) : r.SpecialOrthogonal :=
  let d := Int.ofNat r.den
  have hn : Not (Eq r.den Nat.zero) := Nat.succ_ne_zero r.denPred
  have hdd : Not (Eq (r.den.mul r.den) Nat.zero) := fun e => (Nat.mul_eq_zero.mp e).elim hn hn
  have hddd : Not (Eq ((r.den.mul r.den).mul r.den) Nat.zero) :=
    fun e => (Nat.mul_eq_zero.mp e).elim hdd hn
  And.intro
    ((Mat3.scale_one (r.num.transpose.mul r.num)).trans (h.left.trans
      ((Mat3.diagonal_eq_scale_one (d.mul d)).trans
        (congrArg (fun n : Nat => Mat3.scale (Int.ofNat n) Mat3.one)
          (RatMat3.den_mul r.transpose r)).symm)))
    ((IntRatio.value_cross_iff r.num.det Int.one ((r.den.mul r.den).mul r.den) Nat.one hddd
      (Nat.succ_ne_zero Nat.zero)).mpr
        ((Int.mul_one r.num.det).trans (h.right.trans (Int.one_mul _).symm)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem adjoint_isRotation (p : Quaternion) :
    (adjointMatrixNum p).IsRotation (p.dot p) :=
  let P := Coordinates.variables Nat.zero
  let A := ExprMat.adjoint P
  let n := P.dot P
  And.intro
    ((A.transpose.mul A).sound (ExprMat.diagonal (n.mul n)) (.quaternion p .nil) rfl)
    (A.det.sound ((n.mul n).mul n) (.quaternion p .nil) rfl)

/-- The rotation matrix of a nonzero quaternion is special orthogonal. -/
theorem adjointMatrix_specialOrthogonal (p : Quaternion) (hp : p.Nonzero) :
    (adjointMatrix p).SpecialOrthogonal :=
  specialOrthogonal_of_isRotation (Eq.subst (motive := (adjointMatrixNum p).IsRotation)
    ((congrArg Int.ofNat (adjointMatrix_den p hp)).trans p.normSq_cast).symm (adjoint_isRotation p))

private theorem four_ne_zero : Not (Eq four' Int.zero) :=
  Int.ofNat_succ_ne_zero Nat.zero.succ.succ.succ

private theorem entry_nonzero {a : Mat3} {d : Int}
    (hw : Not (Eq (entryQuaternion a d).w Int.zero)) : (entryQuaternion a d).Nonzero :=
  fun e => hw e.left

/-- If one plus the trace of a rational rotation is nonzero, the quaternion read from its entries
has exactly that rotation matrix. -/
theorem adjointMatrix_entryQuaternion (r : RatMat3) (h : r.SpecialOrthogonal)
    (ht : Not (Eq ((Int.ofNat r.den).add r.num.trace) Int.zero)) :
    RatMat3.Equiv (adjointMatrix (entryQuaternion r.num (Int.ofNat r.den))) r :=
  let d := Int.ofNat r.den
  let q := entryQuaternion r.num d
  let k := four'.mul q.w
  have hr := isRotation_of_specialOrthogonal h
  have hd : Not (Eq d Int.zero) := RatMat3.den_ne_zero r
  have den : Eq (Int.ofNat (adjointMatrix q).den) (d.mul k) :=
    (congrArg Int.ofNat (adjointMatrix_den q (entry_nonzero ht))).trans
      (q.normSq_cast.trans (entry_norm r.num d hr hd))
  (congrArg (Mat3.scale d) (entry_numerator r.num d hr hd)).trans
    ((Mat3.scale_mul r.num d k).trans (congrArg (fun n : Int => Mat3.scale n r.num) den.symm))

end Geometry.Cayley3D
end Omega
