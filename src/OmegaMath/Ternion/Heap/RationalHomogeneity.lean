/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Ternion.Heap.SpinorHomogeneity
import OmegaMath.Geometry.Cayley3D.MatrixPolynomial

/-!
Omega original.

Two-point homogeneity of rational unit quaternions under two-sided multiplication by rational
quaternions. The factors `p` and `q` need not be units; the product of their squared norms is a
square `c²`, and the motion is `x ↦ p x q / c`.
-/

noncomputable section

@[expose] public section

namespace Omega.PythSpinor

open Quaternion Ternion

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem kernel_cross (m n d e : Int) :
    And (Eq ((m.add d).mul (n.mul Int.two)) (Int.two.mul ((m.mul n).add (d.mul n))))
      (Eq ((n.add e).mul (m.mul Int.two)) (Int.two.mul ((m.mul n).add (e.mul m)))) :=
  let M := Polynomial.Expr.var Nat.zero
  let N := Polynomial.Expr.var Nat.zero.succ
  let D := Polynomial.Expr.var Nat.zero.succ.succ
  let E := Polynomial.Expr.var Nat.zero.succ.succ.succ
  let T := Polynomial.Expr.one.double
  let v := Polynomial.Values.cons m (.cons n (.cons d (.cons e .nil)))
  And.intro (((M.add D).mul (N.mul T)).sound (T.mul ((M.mul N).add (D.mul N))) v rfl)
    (((N.add E).mul (M.mul T)).sound (T.mul ((M.mul N).add (E.mul M))) v rfl)

/-- Two signed kernels are equal exactly when the normalized dot products are equal. -/
theorem kappa_spin_equivalent_iff (x y x' y' : PythSpinor) :
    Iff (IntRatio.Equivalent (kappa_spin x y) (kappa_spin x' y'))
      (Eq ((x.num.dot y.num).mul (Int.ofNat (x'.radius.mul y'.radius)))
        ((x'.num.dot y'.num).mul (Int.ofNat (x.radius.mul y.radius)))) :=
  let m := x.radius.mul y.radius
  let n := x'.radius.mul y'.radius
  let d := x.num.dot y.num
  let e := x'.num.dot y'.num
  let two := Nat.zero.succ.succ
  have hm : Not (Eq m Nat.zero) :=
    nat_mul_ne_zero (Nat.succ_ne_zero x.radiusPred) (Nat.succ_ne_zero y.radiusPred)
  have hn : Not (Eq n Nat.zero) :=
    nat_mul_ne_zero (Nat.succ_ne_zero x'.radiusPred) (Nat.succ_ne_zero y'.radiusPred)
  have cross := IntRatio.value_cross_iff ((Int.ofNat m).add d) ((Int.ofNat n).add e)
    (m.mul two) (n.mul two) (nat_mul_ne_zero hm (Nat.succ_ne_zero _))
    (nat_mul_ne_zero hn (Nat.succ_ne_zero _))
  have ids := kernel_cross (Int.ofNat m) (Int.ofNat n) d e
  Iff.intro
    (fun h => Int.add_left_cancel (Int.eq_of_mul_eq_mul_left
      (Int.ofNat_succ_ne_zero Nat.zero.succ)
      (ids.left.symm.trans ((cross.mp h).trans ids.right))))
    (fun h => cross.mpr (ids.left.trans ((congrArg (fun t : Int =>
      Int.two.mul (((Int.ofNat m).mul (Int.ofNat n)).add t)) h).trans ids.right.symm)))

private def vec (a : Quaternion) : Quaternion := ⟨Int.zero, a.x, a.y, a.z⟩

/-- The standard intertwiner `b' b - N(b)` of the vector parts. -/
private def intertwiner (a b : Quaternion) : Quaternion :=
  let p := (vec b).mul (vec a)
  ⟨p.w.sub ((vec a).dot (vec a)), p.x, p.y, p.z⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem intertwiner_defect (w x y z x' y' z' : Int) :
    let a := Quaternion.mk w x y z
    let b := Quaternion.mk w x' y' z'
    let p := intertwiner a b
    let e := (b.dot b).sub (a.dot a)
    Eq (p.mul a) ⟨(b.mul p).w, (b.mul p).x.add (e.mul x), (b.mul p).y.add (e.mul y),
      (b.mul p).z.add (e.mul z)⟩ :=
  let v := fun n : Nat => Polynomial.Expr.var n
  let W := v Nat.zero
  let X := v Nat.zero.succ
  let Y := v Nat.zero.succ.succ
  let Z := v Nat.zero.succ.succ.succ
  let X' := v Nat.zero.succ.succ.succ.succ
  let Y' := v Nat.zero.succ.succ.succ.succ.succ
  let Z' := v Nat.zero.succ.succ.succ.succ.succ.succ
  let A : Polynomial.Coordinates := ⟨W, X, Y, Z⟩
  let B : Polynomial.Coordinates := ⟨W, X', Y', Z'⟩
  let a : Polynomial.Coordinates := ⟨.zero, X, Y, Z⟩
  let b : Polynomial.Coordinates := ⟨.zero, X', Y', Z'⟩
  let r := b.mul a
  let P : Polynomial.Coordinates := ⟨r.w.sub (a.dot a), r.x, r.y, r.z⟩
  let E := (B.dot B).sub (A.dot A)
  let T := B.mul P
  (P.mul A).sound ⟨T.w, T.x.add (E.mul X), T.y.add (E.mul Y), T.z.add (E.mul Z)⟩
    (.cons w (.cons x (.cons y (.cons z (.cons x' (.cons y' (.cons z' .nil))))))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem opposite_square (w x y z x' y' z' : Int) :
    let a := Quaternion.mk w x y z
    let b := Quaternion.mk w x' y' z'
    Eq ((Int.square (x.add x')).add ((Int.square (y.add y')).add (Int.square (z.add z'))))
      (((b.dot b).sub (a.dot a)).add (Int.two.neg.mul (intertwiner a b).w)) :=
  let v := fun n : Nat => Polynomial.Expr.var n
  let W := v Nat.zero
  let X := v Nat.zero.succ
  let Y := v Nat.zero.succ.succ
  let Z := v Nat.zero.succ.succ.succ
  let X' := v Nat.zero.succ.succ.succ.succ
  let Y' := v Nat.zero.succ.succ.succ.succ.succ
  let Z' := v Nat.zero.succ.succ.succ.succ.succ.succ
  let A : Polynomial.Coordinates := ⟨W, X, Y, Z⟩
  let B : Polynomial.Coordinates := ⟨W, X', Y', Z'⟩
  let a : Polynomial.Coordinates := ⟨.zero, X, Y, Z⟩
  let b : Polynomial.Coordinates := ⟨.zero, X', Y', Z'⟩
  ((X.add X').sq.add ((Y.add Y').sq.add (Z.add Z').sq)).sound
    (((B.dot B).sub (A.dot A)).add
      (Polynomial.Expr.one.double.neg.mul ((b.mul a).w.sub (a.dot a))))
    (.cons w (.cons x (.cons y (.cons z (.cons x' (.cons y' (.cons z' .nil))))))) rfl

private theorem squares_zero (a b c : Int)
    (h : Eq ((Int.square a).add ((Int.square b).add (Int.square c))) Int.zero) :
    And (Eq a Int.zero) (And (Eq b Int.zero) (Eq c Int.zero)) :=
  let root := fun (a : Int) (h : Eq (a.natAbs.mul a.natAbs) Nat.zero) =>
    ((Int.mul_eq_zero.mp (Int.natAbs_mul_self.symm.trans (congrArg Int.ofNat h))).elim
      (fun h => h) (fun h => h) : Eq a Int.zero)
  have total : Eq (Int.ofNat ((a.natAbs.mul a.natAbs).add ((b.natAbs.mul b.natAbs).add
      (c.natAbs.mul c.natAbs)))) Int.zero :=
    (Eq.map₂ Int.add Int.natAbs_mul_self (Eq.map₂ Int.add Int.natAbs_mul_self
      Int.natAbs_mul_self)).trans h
  have parts := Nat.eq_zero_of_add_eq_zero (Int.ofNat_inj.mp total)
  have rest := Nat.eq_zero_of_add_eq_zero parts.right
  And.intro (root a parts.left) (And.intro (root b rest.left) (root c rest.right))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem perpendicular_intertwines (w x y z : Int) :
    And (Eq ((Quaternion.mk Int.zero y x.neg Int.zero).mul ⟨w, x, y, z⟩)
        ((Quaternion.mk w x.neg y.neg z.neg).mul ⟨Int.zero, y, x.neg, Int.zero⟩))
      (Eq ((Quaternion.mk Int.zero Int.one Int.zero Int.zero).mul ⟨w, Int.zero, Int.zero, z⟩)
        ((Quaternion.mk w Int.zero.neg Int.zero.neg z.neg).mul
          ⟨Int.zero, Int.one, Int.zero, Int.zero⟩)) :=
  let W := Polynomial.Expr.var Nat.zero
  let X := Polynomial.Expr.var Nat.zero.succ
  let Y := Polynomial.Expr.var Nat.zero.succ.succ
  let Z := Polynomial.Expr.var Nat.zero.succ.succ.succ
  let O := Polynomial.Expr.zero
  let v := Polynomial.Values.cons w (.cons x (.cons y (.cons z .nil)))
  And.intro
    ((Polynomial.Coordinates.mk O Y X.neg O |>.mul ⟨W, X, Y, Z⟩).sound
      (Polynomial.Coordinates.mk W X.neg Y.neg Z.neg |>.mul ⟨O, Y, X.neg, O⟩) v rfl)
    ((Polynomial.Coordinates.mk O .one O O |>.mul ⟨W, O, O, Z⟩).sound
      (Polynomial.Coordinates.mk W O.neg O.neg Z.neg |>.mul ⟨O, .one, O, O⟩) v rfl)

private theorem intertwine_opposite (w x y z : Int) :
    Exists (fun p : Quaternion => And p.Nonzero
      (Eq (p.mul ⟨w, x, y, z⟩) ((Quaternion.mk w x.neg y.neg z.neg).mul p))) :=
  let first := fun (h : Not (And (Eq x Int.zero) (Eq y Int.zero))) =>
    (Exists.intro ⟨Int.zero, y, x.neg, Int.zero⟩ (And.intro
      (fun e => h (And.intro ((Int.neg_neg x).symm.trans
        ((congrArg Int.neg e.right.right.left).trans Int.neg_zero)) e.right.left))
      (perpendicular_intertwines w x y z).left) :
      Exists (fun p : Quaternion => And p.Nonzero
        (Eq (p.mul ⟨w, x, y, z⟩) ((Quaternion.mk w x.neg y.neg z.neg).mul p))))
  (Int.eq_zero_or_ne_zero x).elim
    (fun hx => (Int.eq_zero_or_ne_zero y).elim
      (fun hy =>
        let I := Quaternion.mk Int.zero Int.one Int.zero Int.zero
        Exists.intro I (And.intro (fun e => int_one_ne_zero e.right.left)
          (Eq.subst (motive := fun x : Int =>
              Eq (I.mul ⟨w, x, y, z⟩) ((Quaternion.mk w x.neg y.neg z.neg).mul I)) hx.symm
            (Eq.subst (motive := fun y : Int => Eq (I.mul ⟨w, Int.zero, y, z⟩)
                ((Quaternion.mk w Int.zero.neg y.neg z.neg).mul I)) hy.symm
              (perpendicular_intertwines w x y z).right))))
      (fun hy => first (fun e => hy e.right)))
    (fun hx => first (fun e => hx e.left))

/-- Two integer quaternions with the same scalar part and the same squared norm are conjugate by
a nonzero integer quaternion. -/
theorem exists_intertwiner (a b : Quaternion) (hw : Eq a.w b.w)
    (hn : Eq (a.dot a) (b.dot b)) :
    Exists (fun p : Quaternion => And p.Nonzero (Eq (p.mul a) (b.mul p))) :=
  let c := Quaternion.mk a.w b.x b.y b.z
  have hb : Eq c b := Quaternion.ext hw rfl rfl rfl
  have zero : Eq ((c.dot c).sub (a.dot a)) Int.zero :=
    Int.sub_eq_zero.mpr ((congrArg (fun q : Quaternion => q.dot q) hb).trans hn.symm)
  let p := intertwiner a c
  Eq.subst (motive := fun b : Quaternion =>
      Exists (fun p : Quaternion => And p.Nonzero (Eq (p.mul a) (b.mul p)))) hb
    ((Int.eq_zero_or_ne_zero p.w).elim
      (fun h =>
        have sum := squares_zero (a.x.add b.x) (a.y.add b.y) (a.z.add b.z)
          ((opposite_square a.w a.x a.y a.z b.x b.y b.z).trans
            ((Eq.map₂ Int.add zero ((congrArg Int.two.neg.mul h).trans
              (Int.mul_zero Int.two.neg))).trans rfl))
        have opposite : Eq (Quaternion.mk a.w a.x.neg a.y.neg a.z.neg) c :=
          Quaternion.ext rfl (Int.neg_eq_of_add_eq_zero sum.left)
            (Int.neg_eq_of_add_eq_zero sum.right.left)
            (Int.neg_eq_of_add_eq_zero sum.right.right)
        Eq.subst (motive := fun b : Quaternion =>
            Exists (fun p : Quaternion => And p.Nonzero (Eq (p.mul a) (b.mul p)))) opposite
          (intertwine_opposite a.w a.x a.y a.z))
      (fun h =>
        let drop := fun (t u : Int) => ((congrArg (fun e : Int => t.add (e.mul u)) zero).trans
          ((congrArg t.add (Int.zero_mul u)).trans (Int.add_zero t))
            : Eq (t.add (((c.dot c).sub (a.dot a)).mul u)) t)
        Exists.intro p (And.intro (fun e => h e.left)
          ((intertwiner_defect a.w a.x a.y a.z b.x b.y b.z).trans
            (Quaternion.ext rfl (drop (c.mul p).x a.x) (drop (c.mul p).y a.y)
              (drop (c.mul p).z a.z))))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cancel_identities (x z : Quaternion) :
    And (Eq (x.mul (x.conj.mul z)) (scale (x.dot x) z))
      (Eq ((z.mul x.conj).mul x) (scale (x.dot x) z)) :=
  let X := Polynomial.Coordinates.variables Nat.zero
  let Z := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ
  let v := Polynomial.Values.quaternion x (.quaternion z .nil)
  And.intro ((X.mul (X.conj.mul Z)).sound (Z.scale (X.dot X)) v rfl)
    (((Z.mul X.conj).mul X).sound (Z.scale (X.dot X)) v rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem scale_through (k : Int) (x y : Quaternion) :
    And (Eq (x.mul (scale k y)) (scale k (x.mul y))) (Eq ((scale k x).mul y) (scale k (x.mul y))) :=
  let K := Polynomial.Expr.var Nat.zero
  let X := Polynomial.Coordinates.variables Nat.zero.succ
  let Y := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ.succ
  let v := Polynomial.Values.cons k (.quaternion x (.quaternion y .nil))
  And.intro ((X.mul (Y.scale K)).sound ((X.mul Y).scale K) v rfl)
    (((X.scale K).mul Y).sound ((X.mul Y).scale K) v rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem relative_scalar (k : Int) (x y : Quaternion) :
    Eq (scale k (y.mul x.conj)).w ((x.dot y).mul k) :=
  let K := Polynomial.Expr.var Nat.zero
  let X := Polynomial.Coordinates.variables Nat.zero.succ
  let Y := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ.succ
  (K.mul (Y.mul X.conj).w).sound ((X.dot Y).mul K)
    (.cons k (.quaternion x (.quaternion y .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem relative_norm (k : Int) (x y : Quaternion) :
    Eq ((scale k (y.mul x.conj)).dot (scale k (y.mul x.conj)))
      ((k.mul k).mul ((x.dot x).mul (y.dot y))) :=
  let K := Polynomial.Expr.var Nat.zero
  let X := Polynomial.Coordinates.variables Nat.zero.succ
  let Y := Polynomial.Coordinates.variables Nat.zero.succ.succ.succ.succ.succ
  let R := (Y.mul X.conj).scale K
  (R.dot R).sound ((K.mul K).mul ((X.dot X).mul (Y.dot Y)))
    (.cons k (.quaternion x (.quaternion y .nil))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem radius_products (r s r' s' n : Int) :
    And (Eq (((r'.mul s').mul (r'.mul s')).mul ((r.mul r).mul (s.mul s)))
        (((r.mul s).mul (r.mul s)).mul ((r'.mul r').mul (s'.mul s'))))
      (And (Eq (r'.mul ((r.mul r).mul n)) (((n.mul r).mul r').mul r))
        (And (Eq (n.mul ((r.mul s).mul (r'.mul r'))) (r'.mul (((n.mul r).mul r').mul s)))
          (Eq (n.mul (((r.mul r).mul n).mul (r'.mul r')))
            (((n.mul r).mul r').mul ((n.mul r).mul r'))))) :=
  let R := Polynomial.Expr.var Nat.zero
  let S := Polynomial.Expr.var Nat.zero.succ
  let R' := Polynomial.Expr.var Nat.zero.succ.succ
  let S' := Polynomial.Expr.var Nat.zero.succ.succ.succ
  let N := Polynomial.Expr.var Nat.zero.succ.succ.succ.succ
  let v := Polynomial.Values.cons r (.cons s (.cons r' (.cons s' (.cons n .nil))))
  let C := (N.mul R).mul R'
  And.intro ((((R'.mul S').mul (R'.mul S')).mul ((R.mul R).mul (S.mul S))).sound
      (((R.mul S).mul (R.mul S)).mul ((R'.mul R').mul (S'.mul S'))) v rfl)
    (And.intro ((R'.mul ((R.mul R).mul N)).sound (C.mul R) v rfl)
      (And.intro ((N.mul ((R.mul S).mul (R'.mul R'))).sound (R'.mul (C.mul S)) v rfl)
        ((N.mul (((R.mul R).mul N).mul (R'.mul R'))).sound (C.mul C) v rfl)))

private theorem norm_product (x y z : Quaternion) :
    Eq (((x.conj.mul y.conj).mul z).dot ((x.conj.mul y.conj).mul z))
      (((x.dot x).mul (y.dot y)).mul (z.dot z)) :=
  (dot_mul_right (x.conj.mul y.conj) (x.conj.mul y.conj) z).trans
    (congrArg (fun n : Int => n.mul (z.dot z)) ((dot_mul_right x.conj x.conj y.conj).trans
      (Eq.map₂ Int.mul (Quaternion.dot_conj x x) (Quaternion.dot_conj y y))))

/-- Signed kernels of rational unit quaternions are equal exactly when nonzero integer
quaternions `p` and `q` with `N(p) N(q) = c²` carry one pair to the other by `x ↦ p x q / c`. -/
theorem kappa_spin_equivalent_iff_exists_motion (x y x' y' : PythSpinor) :
    Iff (IntRatio.Equivalent (kappa_spin x y) (kappa_spin x' y'))
      (Exists (fun p : Quaternion => Exists (fun q : Quaternion => Exists (fun c : Int =>
        And (Not (Eq c Int.zero)) (And (Eq ((p.dot p).mul (q.dot q)) (c.mul c))
          (And (Eq (scale (Int.ofNat x'.radius) ((p.mul x.num).mul q))
              (scale (c.mul (Int.ofNat x.radius)) x'.num))
            (Eq (scale (Int.ofNat y'.radius) ((p.mul y.num).mul q))
              (scale (c.mul (Int.ofNat y.radius)) y'.num)))))))) :=
  let r := Int.ofNat x.radius
  let s := Int.ofNat y.radius
  let r' := Int.ofNat x'.radius
  let s' := Int.ofNat y'.radius
  let X := x.num
  let Y := y.num
  let X' := x'.num
  let Y' := y'.num
  have hr : Not (Eq r Int.zero) := Int.ofNat_succ_ne_zero x.radiusPred
  have hr' : Not (Eq r' Int.zero) := Int.ofNat_succ_ne_zero x'.radiusPred
  let norm := fun u : PythSpinor => (u.num.normSq_cast.symm.trans (congrArg Int.ofNat u.normSq_eq)
    : Eq (u.num.dot u.num) ((Int.ofNat u.radius).mul (Int.ofNat u.radius)))
  let k := r'.mul s'
  let l := r.mul s
  Iff.intro
    (fun h =>
      let A := Y.mul X.conj
      let A' := Y'.mul X'.conj
      have scalarPart : Eq (scale k A).w (scale l A').w :=
        (relative_scalar k X Y).trans (((kappa_spin_equivalent_iff x y x' y').mp h).trans
          (relative_scalar l X' Y').symm)
      have normPart : Eq ((scale k A).dot (scale k A)) ((scale l A').dot (scale l A')) :=
        (relative_norm k X Y).trans ((congrArg (k.mul k).mul
          (Eq.map₂ Int.mul (norm x) (norm y))).trans
            ((radius_products r s r' s' Int.one).left.trans ((congrArg (l.mul l).mul
              (Eq.map₂ Int.mul (norm x') (norm y'))).symm.trans (relative_norm l X' Y').symm)))
      (exists_intertwiner (scale k A) (scale l A') scalarPart normPart).elim (fun p e =>
        let n := p.dot p
        let q := (X.conj.mul p.conj).mul X'
        let c := (n.mul r).mul r'
        let tail := p.conj.mul X'
        have ids := (radius_products r s r' s' n).right
        have hn : Not (Eq n Int.zero) := fun z => normSq_ne_zero e.left
          (Int.ofNat_inj.mp (p.normSq_cast.trans z))
        have qe : Eq q (X.conj.mul tail) := Quaternion.mul_assoc X.conj p.conj X'
        have xq : Eq ((p.mul X).mul q) (scale ((r.mul r).mul n) X') :=
          (Quaternion.mul_assoc p X q).trans ((congrArg (fun t : Quaternion => p.mul (X.mul t))
            qe).trans ((congrArg p.mul (cancel_identities X tail).left).trans
              ((scale_through (X.dot X) p tail).left.trans
                ((congrArg (scale (X.dot X)) (cancel_identities p X').left).trans
                  ((scale_mul X' (X.dot X) n).trans
                    (congrArg (fun t : Int => scale (t.mul n) X') (norm x)))))))
        have yq : Eq ((p.mul Y).mul q) (p.mul (A.mul tail)) :=
          (Quaternion.mul_assoc p Y q).trans (congrArg p.mul
            ((congrArg Y.mul qe).trans (Quaternion.mul_assoc Y X.conj tail).symm))
        have moved : Eq (scale k ((p.mul Y).mul q)) (scale (n.mul (l.mul (r'.mul r'))) Y') :=
          (congrArg (scale k) yq).trans ((scale_through k p (A.mul tail)).left.symm.trans
            ((congrArg p.mul (scale_through k A tail).right.symm).trans
              ((Quaternion.mul_assoc p (scale k A) tail).symm.trans
                ((congrArg (fun t : Quaternion => t.mul tail) e.right).trans
                  ((Quaternion.mul_assoc (scale l A') p tail).trans
                    ((congrArg (scale l A').mul (cancel_identities p X').left).trans
                      ((scale_through n (scale l A') X').left.trans
                        ((congrArg (scale n) ((scale_through l A' X').right.trans
                          ((congrArg (scale l) (cancel_identities X' Y').right).trans
                            ((scale_mul Y' l (X'.dot X')).trans
                              (congrArg (fun t : Int => scale (l.mul t) Y') (norm x')))))).trans
                                (scale_mul Y' n (l.mul (r'.mul r')))))))))))
        Exists.intro p (Exists.intro q (Exists.intro c (And.intro
          (Int.mul_ne_zero (Int.mul_ne_zero hn hr) hr')
          (And.intro
            ((congrArg n.mul ((norm_product X p X').trans (Eq.map₂ Int.mul
              (congrArg (fun t : Int => t.mul n) (norm x)) (norm x')))).trans ids.right.right)
            (And.intro
              ((congrArg (scale r') xq).trans ((scale_mul X' r' ((r.mul r).mul n)).trans
                (congrArg (fun t : Int => scale t X') ids.left)))
              (scale_cancel hr' ((scale_mul ((p.mul Y).mul q) r' s').trans (moved.trans
                ((congrArg (fun t : Int => scale t Y') ids.right.left).trans
                  (scale_mul Y' r' (c.mul s)).symm)))))))))))
    (fun h => h.elim (fun p h => h.elim (fun q h => h.elim (fun c h =>
      let P := (p.mul X).mul q
      let Q := (p.mul Y).mul q
      let cc := c.mul c
      have dots : Eq (P.dot Q) ((X.dot Y).mul cc) :=
        (dot_mul_right (p.mul X) (p.mul Y) q).trans
          ((congrArg (fun t : Int => t.mul (q.dot q)) (dot_mul_left p X Y)).trans
            ((Int.mul_assoc (X.dot Y) (p.dot p) (q.dot q)).trans
              (congrArg (X.dot Y).mul h.right.left)))
      have both := Eq.map₂ Quaternion.dot h.right.right.left h.right.right.right
      let pull := fun (a b : Int) (u v : Quaternion) => ((dot_scale a u (scale b v)).trans
        ((congrArg a.mul ((dot_comm u (scale b v)).trans ((dot_scale b v u).trans
          (congrArg b.mul (dot_comm v u))))).trans (Int.mul_assoc a b (u.dot v)).symm)
            : Eq ((scale a u).dot (scale b v)) ((a.mul b).mul (u.dot v)))
      have balance : Eq (k.mul ((X.dot Y).mul cc)) (((c.mul r).mul (c.mul s)).mul (X'.dot Y')) :=
        (congrArg k.mul dots.symm).trans ((pull r' s' P Q).symm.trans
          (both.trans (pull (c.mul r) (c.mul s) X' Y')))
      (kappa_spin_equivalent_iff x y x' y').mpr (Int.eq_of_mul_eq_mul_left
        (Int.mul_ne_zero h.left h.left)
        (((Int.mul_comm cc ((X.dot Y).mul k)).trans ((Int.mul_right_comm (X.dot Y) k cc).trans
          (Int.mul_comm ((X.dot Y).mul cc) k))).trans (balance.trans
            ((congrArg (fun t : Int => t.mul (X'.dot Y')) (Int.mul_mul_mul_comm c r c s)).trans
              ((Int.mul_assoc cc l (X'.dot Y')).trans
                (congrArg cc.mul (Int.mul_comm l (X'.dot Y'))))))))))))

end Omega.PythSpinor
