/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Ternion.Heap.Spinor

/-!
Omega original.

Rational unit quaternions on a rational ray. A ray contains one exactly when the squared
norm of any representative is a rational square, and then it contains exactly two, which are
negatives of each other.
-/

noncomputable section

@[expose] public section

namespace Omega.PythSpinor

open Quaternion Ternion

theorem normSq_neg (q : Quaternion) : Eq q.neg.normSq q.normSq :=
  let square := fun n : Nat => n.mul n
  Eq.map₂ Nat.add
    (Eq.map₂ Nat.add (congrArg square (Int.natAbs_neg q.w))
      (congrArg square (Int.natAbs_neg q.x)))
    (Eq.map₂ Nat.add (congrArg square (Int.natAbs_neg q.y))
      (congrArg square (Int.natAbs_neg q.z)))

/-- The opposite rational unit quaternion. -/
def neg (p : PythSpinor) : PythSpinor :=
  ofNumerator p.num.neg p.radiusPred ((normSq_neg p.num).trans p.normSq_eq)

theorem scale_neg (k : Int) (q : Quaternion) : Eq (scale k q.neg) (scale k.neg q) :=
  let entry := fun a : Int => (Int.mul_neg k a).trans (Int.neg_mul k a).symm
  Quaternion.ext (entry q.w) (entry q.x) (entry q.y) (entry q.z)

private theorem cast_radius_ne_zero (p : PythSpinor) : Not (Eq (Int.ofNat p.radius) Int.zero) :=
  Int.ofNat_succ_ne_zero p.radiusPred

/-- Equality of signed spinors places their numerators on one ray. -/
theorem ray_of_equivalent {u v : PythSpinor} (h : Equivalent u v) : RayEquiv u.num v.num :=
  RayEquiv.intro u.nonzero v.nonzero (Int.ofNat v.radius) (Int.ofNat u.radius)
    (cast_radius_ne_zero v) (cast_radius_ne_zero u) h

theorem ray_neg (u : PythSpinor) : RayEquiv u.neg.num u.num :=
  RayEquiv.intro u.neg.nonzero u.nonzero Int.one Int.one.neg int_one_ne_zero
    (fun h => int_one_ne_zero ((Int.neg_neg Int.one).symm.trans ((congrArg Int.neg h).trans
      Int.neg_zero)))
    (scale_neg Int.one u.num)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem difference_of_squares (a b : Int) :
    Eq ((a.sub b).mul (a.add b)) ((a.mul a).sub (b.mul b)) :=
  let A := Polynomial.Expr.var Nat.zero
  let B := Polynomial.Expr.var Nat.zero.succ
  ((A.sub B).mul (A.add B)).sound ((A.mul A).sub (B.mul B)) (.cons a (.cons b .nil)) rfl

private theorem eq_or_eq_neg (a b : Int) (h : Eq (a.mul a) (b.mul b)) :
    Or (Eq a b) (Eq a b.neg) :=
  (Int.mul_eq_zero.mp ((difference_of_squares a b).trans (Int.sub_eq_zero.mpr h))).elim
    (fun e => Or.inl (Int.sub_eq_zero.mp e))
    (fun e => Or.inr ((Int.neg_neg a).symm.trans
      (congrArg Int.neg (Int.neg_eq_of_add_eq_zero e))))

private theorem swap (k l : Int) (q : Quaternion) :
    Eq (scale k (scale l q)) (scale l (scale k q)) :=
  (scale_mul q k l).trans ((congrArg (fun n : Int => scale n q) (Int.mul_comm k l)).trans
    (scale_mul q l k).symm)

private theorem scaled_norm (k : Int) (u : PythSpinor) :
    Eq ((scale k u.num).dot (scale k u.num))
      ((k.mul (Int.ofNat u.radius)).mul (k.mul (Int.ofNat u.radius))) :=
  let r := Int.ofNat u.radius
  (dot_scale k u.num (scale k u.num)).trans ((congrArg k.mul
    ((dot_comm u.num (scale k u.num)).trans ((dot_scale k u.num u.num).trans
      (congrArg k.mul (u.num.normSq_cast.symm.trans (congrArg Int.ofNat u.normSq_eq)))))).trans
    ((Int.mul_assoc k k (r.mul r)).symm.trans (Int.mul_mul_mul_comm k k r r)))

/-- Two rational unit quaternions lie on one rational ray exactly when they are equal or
opposite. -/
theorem ray_iff_equivalent_or_neg (u v : PythSpinor) :
    Iff (RayEquiv u.num v.num) (Or (Equivalent u v) (Equivalent u v.neg)) :=
  let r := Int.ofNat u.radius
  let s := Int.ofNat v.radius
  Iff.intro
    (fun h => h.right.right.elim (fun k t => t.elim (fun l e =>
      have norms : Eq ((k.mul r).mul (k.mul r)) ((l.mul s).mul (l.mul s)) :=
        (scaled_norm k u).symm.trans ((congrArg (fun q : Quaternion => q.dot q) e.right.right).trans
          (scaled_norm l v))
      have chain : Eq (scale (k.mul r) u.num) (scale l (scale r v.num)) :=
        (congrArg (fun n : Int => scale n u.num) (Int.mul_comm k r)).trans
          ((scale_mul u.num r k).symm.trans ((congrArg (scale r) e.right.right).trans
            (swap r l v.num)))
      (eq_or_eq_neg (k.mul r) (l.mul s) norms).elim
        (fun same => Or.inl (scale_cancel e.right.left
          ((scale_mul u.num l s).trans
            ((congrArg (fun n : Int => scale n u.num) same.symm).trans chain))))
        (fun opposite => Or.inr (scale_cancel (k := l.neg)
          (fun z => e.right.left ((Int.neg_neg l).symm.trans ((congrArg Int.neg z).trans
            Int.neg_zero)))
          ((scale_mul u.num l.neg s).trans ((congrArg (fun n : Int => scale n u.num)
            ((Int.neg_mul l s).trans opposite.symm)).trans (chain.trans
              ((scale_mul v.num l r).trans ((congrArg (fun n : Int => scale n v.num)
                (((Int.neg_neg (l.mul r)).symm.trans
                  (congrArg Int.neg (Int.neg_mul l r).symm)))).trans
                ((scale_neg (l.neg.mul r) v.num).symm.trans
                  (scale_mul v.num.neg l.neg r).symm)))))))))))
    (fun h => h.elim ray_of_equivalent
      (fun e => (ray_of_equivalent e).trans (ray_neg v)))

private theorem twice (a : Int) : Eq (Int.two.mul a) (a.add a) :=
  (Int.add_mul Int.one Int.one a).trans (Eq.map₂ Int.add (Int.one_mul a) (Int.one_mul a))

/-- A rational unit quaternion differs from its opposite. -/
theorem not_equivalent_neg (u : PythSpinor) : Not (Equivalent u u.neg) :=
  fun h =>
    let r := Int.ofNat u.radius
    have hr := cast_radius_ne_zero u
    have h' : Eq (scale r u.num) (scale r u.num.neg) := h
    have e : Eq u.num u.num.neg := scale_cancel hr h'
    let zero := fun (a : Int) (h : Eq a a.neg) =>
      ((Int.mul_eq_zero.mp ((twice a).trans
        ((congrArg a.add h).trans (Int.add_right_neg a)))).elim
          (fun z => False.elim (Int.ofNat_succ_ne_zero Nat.zero.succ z)) (fun z => z)
            : Eq a Int.zero)
    u.nonzero (And.intro (zero u.num.w (congrArg Quaternion.w e))
      (And.intro (zero u.num.x (congrArg Quaternion.x e))
        (And.intro (zero u.num.y (congrArg Quaternion.y e))
          (zero u.num.z (congrArg Quaternion.z e)))))

private theorem of_square_root (q : Quaternion) (r : Nat) (hq : q.Nonzero)
    (h : Eq q.normSq (r.mul r)) : Exists (fun u : PythSpinor => Eq u.num q) :=
  (Nat.rec (motive := fun r => Eq q.normSq (r.mul r) → Exists (fun u : PythSpinor => Eq u.num q))
    (fun h => False.elim (normSq_ne_zero hq (h.trans (Nat.mul_zero Nat.zero))))
    (fun n _ h => Exists.intro (ofNumerator q n h) rfl) r) h

private theorem square_product (a b : Nat) :
    Eq ((a.mul a).mul (b.mul b)) ((b.mul a).mul (b.mul a)) :=
  (Nat.mul_comm (a.mul a) (b.mul b)).trans ((Nat.mul_assoc b b (a.mul a)).trans
    ((congrArg b.mul ((Nat.mul_assoc b a a).symm.trans
      ((congrArg (fun n : Nat => n.mul a) (Nat.mul_comm b a)).trans (Nat.mul_assoc a b a)))).trans
        (Nat.mul_assoc b a (b.mul a)).symm))

/-- A rational ray contains a rational unit quaternion exactly when the squared norm of a
representative is a rational square. The ray then contains exactly two of them, which are
distinct and opposite. -/
theorem exists_unit_on_ray_iff (p : Quaternion) (hp : p.Nonzero) :
    Iff
      (Exists (fun r : Nat => Exists (fun s : Nat => And (Not (Eq s Nat.zero))
        (Eq (p.normSq.mul (s.mul s)) (r.mul r)))))
      (Exists (fun u : PythSpinor => And (RayEquiv u.num p) (And (Not (Equivalent u u.neg))
        (∀ v : PythSpinor,
          Iff (RayEquiv v.num p) (Or (Equivalent v u) (Equivalent v u.neg)))))) :=
  Iff.intro
    (fun h => h.elim (fun r t => t.elim (fun s e =>
      have hs : Not (Eq (Int.ofNat s) Int.zero) := fun z => e.left (Int.ofNat_inj.mp z)
      let q := scale (Int.ofNat s) p
      (of_square_root q r (nonzero_scale hp hs) ((normSq_scale (Int.ofNat s) p).trans
        e.right)).elim (fun u hu =>
          have ray : RayEquiv u.num p :=
            Eq.subst (motive := fun t => RayEquiv t p) hu.symm (ray_scale p hp (Int.ofNat s) hs)
          Exists.intro u (And.intro ray (And.intro (not_equivalent_neg u) (fun v => Iff.intro
            (fun g => (ray_iff_equivalent_or_neg v u).mp (g.trans ray.symm))
            (fun g => ((ray_iff_equivalent_or_neg v u).mpr g).trans ray))))))))
    (fun h => h.elim (fun u e => e.left.right.right.elim (fun k t => t.elim (fun l w =>
      Exists.intro (k.natAbs.mul u.radius) (Exists.intro l.natAbs (And.intro
        (fun z => w.right.left (Int.natAbs_eq_zero.mp z))
        ((normSq_scale l p).symm.trans ((congrArg normSq w.right.right).symm.trans
          ((normSq_scale k u.num).trans
            ((congrArg (fun n : Nat => n.mul (k.natAbs.mul k.natAbs)) u.normSq_eq).trans
              (square_product u.radius k.natAbs)))))))))))

end Omega.PythSpinor
