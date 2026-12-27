/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.MatrixPolynomial

/-!
Omega original.

The rational rotation matrix of a nonzero integer quaternion. It extends the Cayley matrix to
quaternions with zero scalar part, turns conjugation into transposition and products into
matrix products, and determines the quaternion up to its rational ray.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace Mat3

/-- Two successive scales of a matrix multiply. -/
theorem scale_mul (a : Mat3) (k l : Int) : Eq (scale k (scale l a)) (scale (k.mul l) a) :=
  ext (Vec3.scale_mul a.row1 k l) (Vec3.scale_mul a.row2 k l) (Vec3.scale_mul a.row3 k l)

/-- A nonzero integer scale can be cancelled from a matrix equality. -/
theorem scale_cancel {a b : Mat3} {k : Int} (hk : Not (Eq k Int.zero))
    (h : Eq (scale k a) (scale k b)) : Eq a b :=
  let row := fun (u v : Vec3) (e : Eq (Vec3.scale k u) (Vec3.scale k v)) =>
    Vec3.ext (a := u) (b := v) (Int.eq_of_mul_eq_mul_left hk (congrArg Vec3.x e))
      (Int.eq_of_mul_eq_mul_left hk (congrArg Vec3.y e))
      (Int.eq_of_mul_eq_mul_left hk (congrArg Vec3.z e))
  ext (row a.row1 b.row1 (congrArg Mat3.row1 h)) (row a.row2 b.row2 (congrArg Mat3.row2 h))
    (row a.row3 b.row3 (congrArg Mat3.row3 h))

open Quaternion.Polynomial

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- A scaled matrix product collects the two scales in front. -/
theorem scale_mul_scale (a b : Mat3) (k l : Int) :
    Eq ((scale k a).mul (scale l b)) (scale (k.mul l) (a.mul b)) :=
  let i := Nat.zero.succ.succ
  let K := Expr.var Nat.zero
  let L := Expr.var Nat.zero.succ
  let A := ExprMat.variables i
  let B := ExprMat.variables i.succ.succ.succ.succ.succ.succ.succ.succ.succ
  ((A.scale K).mul (B.scale L)).sound ((A.mul B).scale (K.mul L))
    (.cons k (.cons l (.matrix a (.matrix b .nil)))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The determinant of a scaled matrix is scaled by the cube. -/
theorem det_scale (a : Mat3) (k : Int) :
    Eq (scale k a).det (((k.mul k).mul k).mul a.det) :=
  let K := Expr.var Nat.zero
  let A := ExprMat.variables Nat.zero.succ
  (A.scale K).det.sound (((K.mul K).mul K).mul A.det) (.cons k (.matrix a .nil)) rfl

theorem diagonal_eq_scale_one (k : Int) : Eq (diagonal k) (scale k one) :=
  Eq.symm (a := scale k one) (ext
    (Vec3.ext (Int.mul_one k) (Int.mul_zero k) (Int.mul_zero k))
    (Vec3.ext (Int.mul_zero k) (Int.mul_one k) (Int.mul_zero k))
    (Vec3.ext (Int.mul_zero k) (Int.mul_zero k) (Int.mul_one k)))

end Mat3

namespace RatMat3

theorem den_mul (a b : RatMat3) : Eq (a.mul b).den (a.den.mul b.den) :=
  Int.ofNat_inj.mp (IntRatio.denominator_mul a.denPred b.denPred)

theorem den_ne_zero (a : RatMat3) : Not (Eq (Int.ofNat a.den) Int.zero) :=
  Int.ofNat_succ_ne_zero a.denPred

theorem eq_of_num_den {a b : RatMat3} (hn : Eq a.num b.num) (hd : Eq a.den b.den) : Eq a b :=
  Eq.map₂ RatMat3.mk hn (Nat.succ.inj hd)

/-- Equality of rational matrices is reflexive on stored representatives. -/
theorem equiv_refl (a : RatMat3) : Equiv a a := Eq.refl (Mat3.scale (Int.ofNat a.den) a.num)

theorem equiv_of_eq {a b : RatMat3} (h : Eq a b) : Equiv a b :=
  Eq.subst (motive := Equiv a) h (equiv_refl a)

/-- Equality of rational matrices is symmetric. -/
theorem equiv_symm {a b : RatMat3} (h : Equiv a b) : Equiv b a := Eq.symm h

/-- Equality of rational matrices is transitive. -/
theorem equiv_trans {a b c : RatMat3} (h : Equiv a b) (g : Equiv b c) : Equiv a c :=
  let k := Int.ofNat a.den
  let l := Int.ofNat b.den
  let m := Int.ofNat c.den
  let swap := fun (s t : Int) (u : Mat3) =>
    (Mat3.scale_mul u s t).trans
      ((congrArg (fun n : Int => Mat3.scale n u) (Int.mul_comm s t)).trans
      (Mat3.scale_mul u t s).symm)
  Mat3.scale_cancel (den_ne_zero b)
    ((swap l m a.num).trans ((congrArg (Mat3.scale m) h).trans ((swap m k b.num).trans
      ((congrArg (Mat3.scale k) g).trans (swap k l c.num)))))

/-- Transposition respects equality of rational matrices. -/
theorem transpose_congr {a b : RatMat3} (h : Equiv a b) : Equiv a.transpose b.transpose :=
  congrArg Mat3.transpose h

/-- The matrix product respects equality of rational matrices. -/
theorem mul_congr {a b c d : RatMat3} (h : Equiv a b) (g : Equiv c d) :
    Equiv (a.mul c) (b.mul d) :=
  let den := fun u v : RatMat3 => (congrArg Int.ofNat (den_mul u v)).trans
    (Int.ofNat_mul_ofNat u.den v.den).symm
  let split := fun (u v s t : RatMat3) =>
    (congrArg (fun n : Int => Mat3.scale n (u.num.mul v.num)) (den s t)).trans
      (Mat3.scale_mul_scale u.num v.num (Int.ofNat s.den) (Int.ofNat t.den)).symm
  (split a c b d).trans ((Eq.map₂ Mat3.mul h g).trans (split b d a c).symm)

/-- A common positive factor of the numerator and the denominator does not change the matrix. -/
theorem equiv_of_scaled {a b : RatMat3} (k : Int)
    (h : Eq (Mat3.scale (k.mul (Int.ofNat b.den)) a.num)
      (Mat3.scale (k.mul (Int.ofNat a.den)) b.num)) (hk : Not (Eq k Int.zero)) : Equiv a b :=
  Mat3.scale_cancel hk ((Mat3.scale_mul a.num k (Int.ofNat b.den)).trans
    (h.trans (Mat3.scale_mul b.num k (Int.ofNat a.den)).symm))

/-- A rational matrix is special orthogonal when its transpose is a left inverse and its
determinant is one. -/
def SpecialOrthogonal (r : RatMat3) : Prop :=
  And (Equiv (r.transpose.mul r) one) (IntRatio.Equivalent r.det (IntRatio.ofInt Int.one))

end RatMat3

namespace Geometry.Cayley3D

open Quaternion.Polynomial

/-- The integer numerator of the rotation `v ↦ p v p̄`. -/
def adjointMatrixNum (p : Quaternion) : Mat3 := cayleyNum p.w (Vec3.imaginary p)

/-- The rational rotation matrix of a nonzero quaternion, with denominator its squared norm. -/
def adjointMatrix (p : Quaternion) : RatMat3 := ⟨adjointMatrixNum p, p.normSq.pred⟩

/-- A Cayley matrix is the rotation matrix of its integer quaternion. -/
theorem cayley_eq_adjointMatrix (s : RatVec3) :
    Eq (Cayley s) (adjointMatrix (cayleyQuaternion s)) := Omega.rfl

theorem adjointMatrix_den (p : Quaternion) (hp : p.Nonzero) :
    Eq (adjointMatrix p).den p.normSq := adjointDen_eq p hp

/-- The rotation matrix acts on every rational vector as the adjoint action. -/
theorem adjointMatrix_apply (p : Quaternion) (v : RatVec3) :
    Eq ((adjointMatrix p).apply v) (Ad p v) :=
  RatVec3.eq_of_num_den (cayleyNum_apply p.w (Vec3.imaginary p) v.num) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem adjointMatrixNum_conj (p : Quaternion) :
    Eq (adjointMatrixNum p.conj) (adjointMatrixNum p).transpose :=
  let P := Coordinates.variables Nat.zero
  (ExprMat.adjoint P.conj).sound (ExprMat.adjoint P).transpose (.quaternion p .nil) rfl

/-- The rotation of the conjugate quaternion is the transposed rotation. -/
theorem adjointMatrix_conj (p : Quaternion) :
    Eq (adjointMatrix p.conj) (adjointMatrix p).transpose :=
  Eq.map₂ RatMat3.mk (adjointMatrixNum_conj p) (congrArg Nat.pred (Quaternion.normSq_conj p))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The numerators of the rotation matrices multiply like the quaternions. -/
theorem adjointMatrixNum_mul (p q : Quaternion) :
    Eq (adjointMatrixNum (p.mul q)) ((adjointMatrixNum p).mul (adjointMatrixNum q)) :=
  let P := Coordinates.variables Nat.zero
  let Q := Coordinates.variables Nat.zero.succ.succ.succ.succ
  (ExprMat.adjoint (P.mul Q)).sound ((ExprMat.adjoint P).mul (ExprMat.adjoint Q))
    (.quaternion p (.quaternion q .nil)) rfl

/-- The rotation of a product is the product of the rotations. -/
theorem adjointMatrix_mul (p q : Quaternion) (hp : p.Nonzero) (hq : q.Nonzero) :
    Eq (adjointMatrix (p.mul q)) ((adjointMatrix p).mul (adjointMatrix q)) :=
  RatMat3.eq_of_num_den (adjointMatrixNum_mul p q)
    ((adjointMatrix_den (p.mul q) (Quaternion.nonzero_mul hp hq)).trans
      ((Quaternion.normSq_mul p q).trans
        ((Eq.map₂ Nat.mul (adjointMatrix_den p hp).symm (adjointMatrix_den q hq).symm).trans
          (RatMat3.den_mul (adjointMatrix p) (adjointMatrix q)).symm)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem adjointMatrixNum_scale (k : Int) (p : Quaternion) :
    Eq (adjointMatrixNum (Quaternion.scale k p)) (Mat3.scale (k.mul k) (adjointMatrixNum p)) :=
  let K := Expr.var Nat.zero
  let P := Coordinates.variables Nat.zero.succ
  (ExprMat.adjoint (P.scale K)).sound ((ExprMat.adjoint P).scale (K.mul K))
    (.cons k (.quaternion p .nil)) rfl

/-- A nonzero integer multiple of a quaternion has the same rotation. -/
theorem adjointMatrix_scale (k : Int) (hk : Not (Eq k Int.zero)) (p : Quaternion)
    (hp : p.Nonzero) :
    RatMat3.Equiv (adjointMatrix (Quaternion.scale k p)) (adjointMatrix p) :=
  RatMat3.equiv_scaled (adjointMatrix (Quaternion.scale k p)) (adjointMatrix p)
    (k.natAbs.mul k.natAbs)
    ((adjointMatrixNum_scale k p).trans
      (congrArg (fun n : Int => Mat3.scale n (adjointMatrixNum p)) Int.natAbs_mul_self.symm))
    ((adjointMatrix_den (Quaternion.scale k p) (Quaternion.nonzero_scale hp hk)).trans
      ((Quaternion.normSq_scale k p).trans
        (congrArg (fun n : Nat => n.mul (k.natAbs.mul k.natAbs)) (adjointMatrix_den p hp).symm)))

/-- Quaternions on one rational ray have equal rotation matrices. -/
theorem adjointMatrix_of_ray {a b : Quaternion} (h : Ternion.RayEquiv a b) :
    RatMat3.Equiv (adjointMatrix a) (adjointMatrix b) :=
  h.right.right.elim (fun k t => t.elim (fun l e =>
    RatMat3.equiv_trans (RatMat3.equiv_symm (adjointMatrix_scale k e.left a h.left))
      (RatMat3.equiv_trans (RatMat3.equiv_of_eq (congrArg adjointMatrix e.right.right))
        (adjointMatrix_scale l e.right.left b h.right.left))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem pullDot (k : Int) (a b : Vec3) :
    Eq (k.mul (a.dot3 b)) ((Vec3.scale k a).dot3 b) :=
  let i := Nat.zero.succ
  let K := Expr.var Nat.zero
  let A : ExprVec := ⟨.var i, .var i.succ, .var i.succ.succ⟩
  let j := i.succ.succ.succ
  let B : ExprVec := ⟨.var j, .var j.succ, .var j.succ.succ⟩
  (K.mul (A.dot B)).sound ((A.scale K).dot B) (.cons k (.vector a (.vector b .nil))) rfl

/-- Equal rational matrices send every rational vector to equal vectors. -/
theorem apply_congr {a b : RatMat3} (h : RatMat3.Equiv a b) (v : Vec3) :
    RatVec3.Equiv (a.apply (RatVec3.ofInt v)) (b.apply (RatVec3.ofInt v)) :=
  let den := fun c : RatMat3 => (Int.ofNat_inj.mp (IntRatio.denominator_mul c.denPred Nat.zero)
    : Eq (c.apply (RatVec3.ofInt v)).den (c.den.mul Nat.one)).trans (Nat.mul_one c.den)
  let pull := fun (c : Mat3) (k : Int) => (Vec3.ext (pullDot k c.row1 v) (pullDot k c.row2 v)
    (pullDot k c.row3 v) : Eq (Vec3.scale k (c.apply v)) ((Mat3.scale k c).apply v))
  (congrArg (fun n : Nat => Vec3.scale (Int.ofNat n) (a.num.apply v)) (den b)).trans
    ((pull a.num (Int.ofNat b.den)).trans ((congrArg (fun m : Mat3 => m.apply v) h).trans
      ((pull b.num (Int.ofNat a.den)).symm.trans
        (congrArg (fun n : Nat => Vec3.scale (Int.ofNat n) (b.num.apply v)) (den a)).symm)))

/-- Two nonzero quaternions have the same rotation matrix exactly when they lie on one
rational ray. -/
theorem adjointMatrix_equiv_iff_ray (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero) :
    Iff (RatMat3.Equiv (adjointMatrix a) (adjointMatrix b)) (Ternion.RayEquiv a b) :=
  Iff.intro
    (fun h =>
      let axis := fun v : Vec3 =>
        Eq.subst (motive := fun s => RatVec3.Equiv s (Ad b (RatVec3.ofInt v)))
          (adjointMatrix_apply a (RatVec3.ofInt v))
          (Eq.subst (motive := RatVec3.Equiv ((adjointMatrix a).apply (RatVec3.ofInt v)))
            (adjointMatrix_apply b (RatVec3.ofInt v)) (apply_congr h v))
      (ad_two_axes_iff_ray_equiv a b ha hb).mp
        (And.intro (axis ⟨Int.one, Int.zero, Int.zero⟩) (axis ⟨Int.zero, Int.one, Int.zero⟩)))
    adjointMatrix_of_ray

end Geometry.Cayley3D
end Omega
