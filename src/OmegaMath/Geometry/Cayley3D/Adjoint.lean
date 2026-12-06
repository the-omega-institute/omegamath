/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion
public import OmegaMath.Data.IntRatio
public import OmegaMath.Ternion.Heap.Core

/-!
Omega original.

Three-dimensional integer and rational vectors, with the exact quaternion adjoint action.
-/

noncomputable section

@[expose] public section

namespace Omega

structure Vec3 where
  x : Int
  y : Int
  z : Int

namespace Vec3

def dot3 (a b : Vec3) : Int := (a.x.mul b.x).add ((a.y.mul b.y).add (a.z.mul b.z))

def scale (k : Int) (a : Vec3) : Vec3 := ⟨k.mul a.x, k.mul a.y, k.mul a.z⟩

def pure (v : Vec3) : Quaternion := ⟨Int.zero, v.x, v.y, v.z⟩

def imaginary (q : Quaternion) : Vec3 := ⟨q.x, q.y, q.z⟩

theorem ext {a b : Vec3} (hx : Eq a.x b.x) (hy : Eq a.y b.y) (hz : Eq a.z b.z) : Eq a b :=
  (congrArg (fun x => Vec3.mk x a.y a.z) hx).trans (Eq.map₂ (Vec3.mk b.x) hy hz)

theorem scale_one (a : Vec3) : Eq (scale Int.one a) a :=
  ext (Int.one_mul a.x) (Int.one_mul a.y) (Int.one_mul a.z)

theorem scale_mul (a : Vec3) (k l : Int) : Eq (scale k (scale l a)) (scale (k.mul l) a) :=
  ext (Int.mul_assoc k l a.x).symm (Int.mul_assoc k l a.y).symm (Int.mul_assoc k l a.z).symm

theorem dot_pure (a b : Vec3) : Eq (a.pure.dot b.pure) (dot3 a b) :=
  congrArg (fun t : Int => t.add ((a.y.mul b.y).add (a.z.mul b.z)))
    ((congrArg (fun n : Int => n.add (a.x.mul b.x)) (Int.zero_mul Int.zero)).trans (Int.zero_add _))

end Vec3

/-- Three exact rational coordinates with a shared positive denominator. -/
structure RatVec3 where
  num : Vec3
  denPred : Nat

namespace RatVec3

def den (v : RatVec3) : Nat := v.denPred.succ

def ofInt (v : Vec3) : RatVec3 := ⟨v, Nat.zero⟩

def Equiv (u v : RatVec3) : Prop :=
  Eq (Vec3.scale (Int.ofNat v.den) u.num) (Vec3.scale (Int.ofNat u.den) v.num)

def dot3 (u v : RatVec3) : IntRatio := IntRatio.value (u.num.dot3 v.num) (u.den.mul v.den)

theorem eq_of_num_den {u v : RatVec3} (hn : Eq u.num v.num) (hd : Eq u.den v.den) : Eq u v :=
  Eq.map₂ RatVec3.mk hn (Nat.succ.inj hd)

theorem equiv_of_eq {u v : RatVec3} (h : Eq u v) : Equiv u v :=
  Eq.subst (motive := Equiv u) h rfl

theorem equiv_scale (u v : RatVec3) (k : Nat)
    (hn : Eq u.num (Vec3.scale (Int.ofNat k) v.num)) (hd : Eq u.den (v.den.mul k)) :
    Equiv u v :=
  (congrArg (Vec3.scale (Int.ofNat v.den)) hn).trans
    ((Vec3.scale_mul v.num (Int.ofNat v.den) (Int.ofNat k)).trans
      (congrArg (fun n => Vec3.scale (Int.ofNat n) v.num) hd.symm))

theorem dot3_ofInt (u v : Vec3) : Eq (dot3 (ofInt u) (ofInt v)) (IntRatio.ofInt (u.dot3 v)) :=
  congrArg (IntRatio.value (u.dot3 v)) (Nat.mul_one Nat.one)

end RatVec3

namespace Geometry.Cayley3D

open Quaternion.Polynomial

def adjointQuaternion (p : Quaternion) (v : Vec3) : Quaternion :=
  (p.mul v.pure).mul p.conj

def adjointNum (p : Quaternion) (v : Vec3) : Vec3 := Vec3.imaginary (adjointQuaternion p v)

/-- The fallback denominator at the zero quaternion is one. -/
def adjointDen (p : Quaternion) : Nat := p.normSq.pred.succ

theorem adjointDen_eq (p : Quaternion) (hp : p.Nonzero) : Eq (adjointDen p) p.normSq :=
  (Nat.rec (motive := fun n => Not (Eq n Nat.zero) → Eq n.pred.succ n)
    (fun h => False.elim (h rfl)) (fun k _ _ => congrArg Nat.succ (Nat.pred_succ k)) p.normSq)
    (Quaternion.normSq_ne_zero hp)

/-- The rational adjoint rotation for a nonzero quaternion, acting on homogeneous vectors. -/
def Ad (p : Quaternion) (v : RatVec3) : RatVec3 :=
  ⟨adjointNum p v.num, IntRatio.mulDenPred p.normSq.pred v.denPred⟩

theorem ad_den (p : Quaternion) (v : RatVec3) (hp : p.Nonzero) :
    Eq (Ad p v).den (p.normSq.mul v.den) :=
  (Int.ofNat_inj.mp (IntRatio.denominator_mul p.normSq.pred v.denPred)).trans
    (congrArg (fun n : Nat => n.mul v.den) (adjointDen_eq p hp))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem adjoint_pure (p : Quaternion) (v : Vec3) :
    Eq (adjointNum p v).pure (adjointQuaternion p v) :=
  let i := Nat.zero
  let j := i.succ.succ.succ.succ
  let P := Coordinates.variables i
  let V : Coordinates := ⟨.zero, .var j, .var j.succ, .var j.succ.succ⟩
  let values := Values.cons p.w (.cons p.x (.cons p.y (.cons p.z
    (.cons v.x (.cons v.y (.cons v.z .nil))))))
  Quaternion.ext (((P.mul V).mul P.conj).w.sound .zero values rfl).symm
    rfl rfl rfl

theorem adjointNum_dot (p : Quaternion) (u v : Vec3) :
    Eq ((adjointNum p u).dot3 (adjointNum p v))
      ((u.dot3 v).mul (Int.ofNat (p.normSq.mul p.normSq))) :=
  let n := Int.ofNat p.normSq
  let d := u.dot3 v
  have t := Quaternion.dot_mul_right p.conj (p.mul u.pure) (p.mul v.pure)
  have s := Quaternion.dot_mul_left p u.pure v.pure
  (Vec3.dot_pure (adjointNum p u) (adjointNum p v)).symm.trans
    ((Eq.map₂ Quaternion.dot (adjoint_pure p u) (adjoint_pure p v)).trans
      (t.trans ((Eq.map₂ Int.mul (Quaternion.dot_conj p p) s).trans
        ((Eq.map₂ Int.mul p.normSq_cast.symm
          (Eq.map₂ Int.mul p.normSq_cast.symm (Vec3.dot_pure u v))).trans
          ((Int.mul_assoc n n d).symm.trans (Int.mul_comm (n.mul n) d))))))

theorem ad_dot (p : Quaternion) (hp : p.Nonzero) (u v : RatVec3) :
    IntRatio.Equivalent ((Ad p u).dot3 (Ad p v)) (u.dot3 v) :=
  let n := p.normSq
  let d := u.den
  let e := v.den
  have den : Eq ((Ad p u).den.mul (Ad p v).den) ((d.mul e).mul (n.mul n)) :=
    (Eq.map₂ Nat.mul (ad_den p u hp) (ad_den p v hp)).trans
      ((Eq.map₂ Nat.mul (Nat.mul_comm n d) (Nat.mul_comm n e)).trans
        ((Nat.mul_assoc d n (e.mul n)).trans
          ((congrArg d.mul ((Nat.mul_assoc n e n).symm.trans
            ((congrArg (fun k : Nat => k.mul n) (Nat.mul_comm n e)).trans
              (Nat.mul_assoc e n n)))).trans (Nat.mul_assoc d e (n.mul n)).symm)))
  have h := Quaternion.normSq_ne_zero hp
  Eq.subst (motive := fun r => IntRatio.Equivalent r (u.dot3 v))
    (Eq.map₂ IntRatio.value (adjointNum_dot p u.num v.num) den).symm
    (IntRatio.value_scale_of_ne_zero (u.num.dot3 v.num) (d.mul e) (n.mul n)
      (fun e => (Nat.mul_eq_zero.mp e).elim h h))

theorem adjointNum_scale (p : Quaternion) (k : Int) (v : Vec3) :
    Eq (adjointNum (Quaternion.scale k p) v)
      (Vec3.scale (Int.square k) (adjointNum p v)) :=
  have t : Eq (adjointQuaternion (Quaternion.scale k p) v)
      (Quaternion.scale (Int.square k) (adjointQuaternion p v)) :=
    (Eq.map₂ Quaternion.mul (Quaternion.scale_mul_left k p v.pure) (Quaternion.conj_scale k p)).trans
      ((Quaternion.scale_mul_left k (p.mul v.pure) (Quaternion.scale k p.conj)).trans
        ((congrArg (Quaternion.scale k) (Quaternion.scale_mul_right k (p.mul v.pure) p.conj)).trans
          (Quaternion.scale_mul (adjointQuaternion p v) k k)))
  congrArg Vec3.imaginary t

theorem ad_scale (p : Quaternion) (hp : p.Nonzero) (k : Int) (hk : Not (Eq k Int.zero))
    (v : RatVec3) : RatVec3.Equiv (Ad (Quaternion.scale k p) v) (Ad p v) :=
  let d := k.natAbs.mul k.natAbs
  let q := Quaternion.scale k p
  have hq := Quaternion.nonzero_scale hp hk
  have den : Eq (Ad q v).den ((Ad p v).den.mul d) :=
    (ad_den q v hq).trans ((congrArg (fun n : Nat => n.mul v.den) (Quaternion.normSq_scale k p)).trans
      ((Nat.mul_right_comm p.normSq d v.den).trans
        (congrArg (fun n : Nat => n.mul d) (ad_den p v hp).symm)))
  RatVec3.equiv_scale (Ad q v) (Ad p v) d
    ((adjointNum_scale p k v.num).trans
      (congrArg (fun s => Vec3.scale s (adjointNum p v.num)) Int.natAbs_mul_self.symm)) den

theorem adjointNum_hom (p q : Quaternion) (v : Vec3) :
    Eq (adjointNum (p.mul q) v) (adjointNum p (adjointNum q v)) :=
  have t := Quaternion.mul_assoc p q v.pure
  have h : Eq (adjointQuaternion (p.mul q) v) (adjointQuaternion p (adjointNum q v)) :=
    (Eq.map₂ Quaternion.mul t (Quaternion.conj_mul p q)).trans
      ((Quaternion.mul_assoc p (q.mul v.pure) (q.conj.mul p.conj)).trans
        ((congrArg p.mul (Quaternion.mul_assoc (q.mul v.pure) q.conj p.conj).symm).trans
          ((Quaternion.mul_assoc p (adjointQuaternion q v) p.conj).symm.trans
            (congrArg (fun a : Quaternion => (p.mul a).mul p.conj) (adjoint_pure q v).symm))))
  congrArg Vec3.imaginary h

theorem ad_hom_eq (p q : Quaternion) (hp : p.Nonzero) (hq : q.Nonzero) (v : RatVec3) :
    Eq (Ad (p.mul q) v) (Ad p (Ad q v)) :=
  have h := Quaternion.nonzero_mul hp hq
  have t : Eq (Ad (p.mul q) v).den (Ad p (Ad q v)).den :=
    (ad_den (p.mul q) v h).trans ((congrArg (fun n : Nat => n.mul v.den) (Quaternion.normSq_mul p q)).trans
      ((Nat.mul_assoc p.normSq q.normSq v.den).trans
        ((congrArg p.normSq.mul (ad_den q v hq).symm).trans (ad_den p (Ad q v) hp).symm)))
  RatVec3.eq_of_num_den (adjointNum_hom p q v.num) t

theorem ad_hom (p q : Quaternion) (hp : p.Nonzero) (hq : q.Nonzero) (v : RatVec3) :
    RatVec3.Equiv (Ad (p.mul q) v) (Ad p (Ad q v)) :=
  RatVec3.equiv_of_eq (ad_hom_eq p q hp hq v)

private theorem twoAxes_pure_scale (k : Int) (v : Vec3) :
    Eq (Vec3.scale k v).pure (Quaternion.scale k v.pure) :=
  Quaternion.ext (Int.mul_zero k).symm rfl rfl rfl

private theorem twoAxes_ad_den (a : Quaternion) (ha : a.Nonzero) (v : Vec3) :
    Eq (Ad a (RatVec3.ofInt v)).den a.normSq :=
  (ad_den a (RatVec3.ofInt v) ha).trans (Nat.mul_one a.normSq)

private theorem twoAxes_clear (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero)
    (v : Vec3)
    (h : RatVec3.Equiv (Ad a (RatVec3.ofInt v)) (Ad b (RatVec3.ofInt v))) :
    Eq (Quaternion.scale (Int.ofNat b.normSq) (adjointQuaternion a v))
      (Quaternion.scale (Int.ofNat a.normSq) (adjointQuaternion b v)) :=
  have cross : Eq (Vec3.scale (Int.ofNat b.normSq) (adjointNum a v))
      (Vec3.scale (Int.ofNat a.normSq) (adjointNum b v)) :=
    (congrArg (fun n : Nat => Vec3.scale (Int.ofNat n) (adjointNum a v))
      (twoAxes_ad_den b hb v)).symm.trans
      (h.trans (congrArg (fun n : Nat => Vec3.scale (Int.ofNat n) (adjointNum b v))
        (twoAxes_ad_den a ha v)))
  have left := (twoAxes_pure_scale (Int.ofNat b.normSq) (adjointNum a v)).trans
    (congrArg (Quaternion.scale (Int.ofNat b.normSq)) (adjoint_pure a v))
  have right := (twoAxes_pure_scale (Int.ofNat a.normSq) (adjointNum b v)).trans
    (congrArg (Quaternion.scale (Int.ofNat a.normSq)) (adjoint_pure b v))
  left.symm.trans ((congrArg Vec3.pure cross).trans right)

private theorem twoAxes_sandwich_scale (a b q : Quaternion) (k : Int) :
    Eq ((a.conj.mul (Quaternion.scale k q)).mul b)
      (Quaternion.scale k ((a.conj.mul q).mul b)) :=
  (congrArg (fun p : Quaternion => p.mul b) (Quaternion.scale_mul_right k a.conj q)).trans
    (Quaternion.scale_mul_left k (a.conj.mul q) b)

private theorem twoAxes_sandwich_left (a b : Quaternion) (v : Vec3) :
    Eq ((a.conj.mul (adjointQuaternion a v)).mul b)
      (Quaternion.scale (Int.ofNat a.normSq) (v.pure.mul (a.conj.mul b))) :=
  let A := Int.ofNat a.normSq
  let V := v.pure
  have head : Eq (a.conj.mul (adjointQuaternion a v))
      (Quaternion.scale A (V.mul a.conj)) :=
    (Quaternion.mul_assoc a.conj (a.mul V) a.conj).symm.trans
      ((congrArg (fun q : Quaternion => q.mul a.conj)
        (Quaternion.mul_assoc a.conj a V).symm).trans
        ((congrArg (fun q : Quaternion => (q.mul V).mul a.conj)
          (Quaternion.conj_mul_eq_normSq a)).trans
          ((congrArg (fun q : Quaternion => q.mul a.conj) (Quaternion.scalar_mul A V)).trans
            (Quaternion.scale_mul_left A V a.conj))))
  (congrArg (fun q : Quaternion => q.mul b) head).trans
    ((Quaternion.scale_mul_left A (V.mul a.conj) b).trans
      (congrArg (Quaternion.scale A) (Quaternion.mul_assoc V a.conj b)))

private theorem twoAxes_sandwich_right (a b : Quaternion) (v : Vec3) :
    Eq ((a.conj.mul (adjointQuaternion b v)).mul b)
      (Quaternion.scale (Int.ofNat b.normSq) ((a.conj.mul b).mul v.pure)) :=
  let B := Int.ofNat b.normSq
  let V := v.pure
  have tail : Eq ((adjointQuaternion b v).mul b) (Quaternion.scale B (b.mul V)) :=
    (Quaternion.mul_assoc (b.mul V) b.conj b).trans
      ((congrArg (b.mul V).mul (Quaternion.conj_mul_eq_normSq b)).trans
        (Quaternion.mul_scalar B (b.mul V)))
  (Quaternion.mul_assoc a.conj (adjointQuaternion b v) b).trans
    ((congrArg a.conj.mul tail).trans
      ((Quaternion.scale_mul_right B a.conj (b.mul V)).trans
        (congrArg (Quaternion.scale B) (Quaternion.mul_assoc a.conj b V).symm)))

private theorem twoAxes_centralizes (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero)
    (v : Vec3)
    (h : RatVec3.Equiv (Ad a (RatVec3.ofInt v)) (Ad b (RatVec3.ofInt v))) :
    Eq (v.pure.mul (a.conj.mul b)) ((a.conj.mul b).mul v.pure) :=
  let A := Int.ofNat a.normSq
  let B := Int.ofNat b.normSq
  let Z := a.conj.mul b
  have hA : Not (Eq A Int.zero) := fun e => Quaternion.normSq_ne_zero ha (Int.ofNat_inj.mp e)
  have hB : Not (Eq B Int.zero) := fun e => Quaternion.normSq_ne_zero hb (Int.ofNat_inj.mp e)
  have left : Eq ((a.conj.mul (Quaternion.scale B (adjointQuaternion a v))).mul b)
      (Quaternion.scale (A.mul B) (v.pure.mul Z)) :=
    (twoAxes_sandwich_scale a b (adjointQuaternion a v) B).trans
      ((congrArg (Quaternion.scale B) (twoAxes_sandwich_left a b v)).trans
        ((Quaternion.scale_mul (v.pure.mul Z) B A).trans
          (congrArg (fun k : Int => Quaternion.scale k (v.pure.mul Z)) (Int.mul_comm B A))))
  have right : Eq ((a.conj.mul (Quaternion.scale A (adjointQuaternion b v))).mul b)
      (Quaternion.scale (A.mul B) (Z.mul v.pure)) :=
    (twoAxes_sandwich_scale a b (adjointQuaternion b v) A).trans
      ((congrArg (Quaternion.scale A) (twoAxes_sandwich_right a b v)).trans
        (Quaternion.scale_mul (Z.mul v.pure) A B))
  Quaternion.scale_cancel (Int.mul_ne_zero hA hB)
    (left.symm.trans ((congrArg (fun q : Quaternion => (a.conj.mul q).mul b)
      (twoAxes_clear a b ha hb v h)).trans right))

private theorem twoAxes_neg_eq_self_zero (t : Int) (h : Eq t.neg t) : Eq t Int.zero :=
  have one_add_one : Eq (Int.one.add Int.one) Int.two :=
    (Int.ofNat_add_ofNat Nat.one Nat.one).trans (congrArg Int.ofNat (Nat.add_one Nat.one))
  have twice : Eq (t.mul Int.two) (t.add t) :=
    (congrArg t.mul one_add_one.symm).trans
      ((Int.mul_add t Int.one Int.one).trans (Eq.map₂ Int.add (Int.mul_one t) (Int.mul_one t)))
  have sum : Eq (t.add t) Int.zero :=
    (congrArg t.add h.symm).trans (Int.add_right_neg t)
  Int.eq_of_mul_eq_mul_right (Int.ofNat_succ_ne_zero Nat.one)
    (twice.trans (sum.trans (Int.zero_mul Int.two).symm))

private theorem twoAxes_scalar_of_centralizes (q : Quaternion)
    (hi : Eq ((Vec3.mk Int.one Int.zero Int.zero).pure.mul q)
      (q.mul (Vec3.mk Int.one Int.zero Int.zero).pure))
    (hj : Eq ((Vec3.mk Int.zero Int.one Int.zero).pure.mul q)
      (q.mul (Vec3.mk Int.zero Int.one Int.zero).pure)) :
    Eq q (Quaternion.scalar q.w) :=
  have iyLeft : Eq (((Vec3.mk Int.one Int.zero Int.zero).pure.mul q).y) q.z.neg :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.add
        ((Eq.map₂ Int.sub (Int.zero_mul q.y) (Int.one_mul q.z)).trans (Int.zero_sub q.z))
        (Int.zero_mul q.w)).trans (Int.add_zero q.z.neg))
      (Int.zero_mul q.x)).trans (Int.add_zero q.z.neg)
  have iyRight : Eq ((q.mul (Vec3.mk Int.one Int.zero Int.zero).pure).y) q.z :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.add
        ((Eq.map₂ Int.sub (Int.mul_zero q.w) (Int.mul_zero q.x)).trans (Int.sub_zero Int.zero))
        (Int.mul_zero q.y)).trans (Int.add_zero Int.zero))
      (Int.mul_one q.z)).trans (Int.zero_add q.z)
  have izLeft : Eq (((Vec3.mk Int.one Int.zero Int.zero).pure.mul q).z) q.y :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.add (Int.zero_mul q.z) (Int.one_mul q.y)).trans (Int.zero_add q.y))
        (Int.zero_mul q.x)).trans (Int.sub_zero q.y))
      (Int.zero_mul q.w)).trans (Int.add_zero q.y)
  have izRight : Eq ((q.mul (Vec3.mk Int.one Int.zero Int.zero).pure).z) q.y.neg :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.add (Int.mul_zero q.w) (Int.mul_zero q.x)).trans (Int.add_zero Int.zero))
        (Int.mul_one q.y)).trans (Int.zero_sub q.y))
      (Int.mul_zero q.z)).trans (Int.add_zero q.y.neg)
  have jzLeft : Eq (((Vec3.mk Int.zero Int.one Int.zero).pure.mul q).z) q.x.neg :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.add (Int.zero_mul q.z) (Int.zero_mul q.y)).trans (Int.add_zero Int.zero))
        (Int.one_mul q.x)).trans (Int.zero_sub q.x))
      (Int.zero_mul q.w)).trans (Int.add_zero q.x.neg)
  have jzRight : Eq ((q.mul (Vec3.mk Int.zero Int.one Int.zero).pure).z) q.x :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.add (Int.mul_zero q.w) (Int.mul_one q.x)).trans (Int.zero_add q.x))
        (Int.mul_zero q.y)).trans (Int.sub_zero q.x))
      (Int.mul_zero q.z)).trans (Int.add_zero q.x)
  have hx := twoAxes_neg_eq_self_zero q.x (jzLeft.symm.trans ((congrArg Quaternion.z hj).trans jzRight))
  have hySign : Eq q.y.neg q.y :=
    (izLeft.symm.trans ((congrArg Quaternion.z hi).trans izRight)).symm
  have hy := twoAxes_neg_eq_self_zero q.y hySign
  have hz := twoAxes_neg_eq_self_zero q.z (iyLeft.symm.trans ((congrArg Quaternion.y hi).trans iyRight))
  Quaternion.ext rfl hx hy hz

private theorem twoAxes_ray_of_centralizes (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero)
    (hi : Eq ((Vec3.mk Int.one Int.zero Int.zero).pure.mul (a.conj.mul b))
      ((a.conj.mul b).mul (Vec3.mk Int.one Int.zero Int.zero).pure))
    (hj : Eq ((Vec3.mk Int.zero Int.one Int.zero).pure.mul (a.conj.mul b))
      ((a.conj.mul b).mul (Vec3.mk Int.zero Int.one Int.zero).pure)) : Ternion.RayEquiv a b :=
  let A := Int.ofNat a.normSq
  let Z := a.conj.mul b
  let t := Z.w
  have scalar : Eq Z (Quaternion.scalar t) := twoAxes_scalar_of_centralizes Z hi hj
  have hc : a.conj.Nonzero := Quaternion.nonzero_of_normSq_ne_zero
    (fun e => Quaternion.normSq_ne_zero ha ((Quaternion.normSq_conj a).symm.trans e))
  have hZ : Z.Nonzero := Quaternion.nonzero_mul hc hb
  have ht : Not (Eq t Int.zero) := fun e => (Quaternion.nonzero_iff_ne_zero Z).mp hZ
    (scalar.trans (congrArg Quaternion.scalar e))
  have hA : Not (Eq A Int.zero) := fun e => Quaternion.normSq_ne_zero ha (Int.ofNat_inj.mp e)
  have left : Eq (a.mul Z) (Quaternion.scale t a) :=
    (congrArg a.mul scalar).trans (Quaternion.mul_scalar t a)
  have right : Eq (a.mul Z) (Quaternion.scale A b) :=
    (Quaternion.mul_assoc a a.conj b).symm.trans
      ((congrArg (fun q : Quaternion => q.mul b) (Quaternion.mul_conj_eq_normSq a)).trans
        (Quaternion.scalar_mul A b))
  Ternion.RayEquiv.intro ha hb t A ht hA (left.symm.trans right)

private theorem twoAxes_cross_trans (R S T a b c : Int) (hS : Not (Eq S Int.zero))
    (h : Eq (S.mul a) (R.mul b)) (g : Eq (T.mul b) (S.mul c)) :
    Eq (T.mul a) (R.mul c) :=
  have commute (x y z : Int) : Eq (x.mul (y.mul z)) (y.mul (x.mul z)) :=
    (Int.mul_assoc x y z).symm.trans
      ((congrArg (fun k : Int => k.mul z) (Int.mul_comm x y)).trans (Int.mul_assoc y x z))
  Int.eq_of_mul_eq_mul_left hS
    ((commute S T a).trans
      ((congrArg T.mul h).trans
        ((commute T R b).trans
          ((congrArg R.mul g).trans (commute R S c)))))

private theorem twoAxes_equiv_trans {u v w : RatVec3}
    (h : RatVec3.Equiv u v) (g : RatVec3.Equiv v w) : RatVec3.Equiv u w :=
  let R := Int.ofNat u.den
  let S := Int.ofNat v.den
  let T := Int.ofNat w.den
  have hS : Not (Eq S Int.zero) := Int.ofNat_succ_ne_zero v.denPred
  Vec3.ext
    (twoAxes_cross_trans R S T u.num.x v.num.x w.num.x hS
      (congrArg Vec3.x h) (congrArg Vec3.x g))
    (twoAxes_cross_trans R S T u.num.y v.num.y w.num.y hS
      (congrArg Vec3.y h) (congrArg Vec3.y g))
    (twoAxes_cross_trans R S T u.num.z v.num.z w.num.z hS
      (congrArg Vec3.z h) (congrArg Vec3.z g))

private theorem twoAxes_ad_of_ray (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero)
    (h : Ternion.RayEquiv a b) (v : RatVec3) : RatVec3.Equiv (Ad a v) (Ad b v) :=
  h.right.right.elim (fun k witness => witness.elim (fun l e =>
    have same : RatVec3.Equiv (Ad (Quaternion.scale k a) v) (Ad (Quaternion.scale l b) v) :=
      RatVec3.equiv_of_eq (congrArg (fun p : Quaternion => Ad p v) e.right.right)
    twoAxes_equiv_trans (Eq.symm (ad_scale a ha k e.left v))
      (twoAxes_equiv_trans same (ad_scale b hb l e.right.left v))))

/-- Two labelled signed adjoint axes determine every nonzero integer rotor up to its rational ray. -/
theorem ad_two_axes_iff_ray_equiv (a b : Quaternion)
    (ha : a.Nonzero) (hb : b.Nonzero) :
    Iff
      (And
        (RatVec3.Equiv
          (Ad a (RatVec3.ofInt (Vec3.mk Int.one Int.zero Int.zero)))
          (Ad b (RatVec3.ofInt (Vec3.mk Int.one Int.zero Int.zero))))
        (RatVec3.Equiv
          (Ad a (RatVec3.ofInt (Vec3.mk Int.zero Int.one Int.zero)))
          (Ad b (RatVec3.ofInt (Vec3.mk Int.zero Int.one Int.zero)))))
      (Ternion.RayEquiv a b) :=
  Iff.intro
    (fun h => twoAxes_ray_of_centralizes a b ha hb
      (twoAxes_centralizes a b ha hb (Vec3.mk Int.one Int.zero Int.zero) h.left)
      (twoAxes_centralizes a b ha hb (Vec3.mk Int.zero Int.one Int.zero) h.right))
    (fun h => And.intro
      (twoAxes_ad_of_ray a b ha hb h (RatVec3.ofInt (Vec3.mk Int.one Int.zero Int.zero)))
      (twoAxes_ad_of_ray a b ha hb h (RatVec3.ofInt (Vec3.mk Int.zero Int.one Int.zero))))

private theorem oneAxis_i_mul (q : Quaternion) :
    Eq ((Vec3.mk Int.one Int.zero Int.zero).pure.mul q)
      (Quaternion.mk q.x.neg q.w q.z.neg q.y) :=
  have hw : Eq (((Vec3.mk Int.one Int.zero Int.zero).pure.mul q).w) q.x.neg :=
    (Eq.map₂ Int.sub
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.sub (Int.zero_mul q.w) (Int.one_mul q.x)).trans (Int.zero_sub q.x))
        (Int.zero_mul q.y)).trans (Int.sub_zero q.x.neg))
      (Int.zero_mul q.z)).trans (Int.sub_zero q.x.neg)
  have hx : Eq (((Vec3.mk Int.one Int.zero Int.zero).pure.mul q).x) q.w :=
    (Eq.map₂ Int.sub
      ((Eq.map₂ Int.add
        ((Eq.map₂ Int.add (Int.zero_mul q.x) (Int.one_mul q.w)).trans (Int.zero_add q.w))
        (Int.zero_mul q.z)).trans (Int.add_zero q.w))
      (Int.zero_mul q.y)).trans (Int.sub_zero q.w)
  have hy : Eq (((Vec3.mk Int.one Int.zero Int.zero).pure.mul q).y) q.z.neg :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.add
        ((Eq.map₂ Int.sub (Int.zero_mul q.y) (Int.one_mul q.z)).trans (Int.zero_sub q.z))
        (Int.zero_mul q.w)).trans (Int.add_zero q.z.neg))
      (Int.zero_mul q.x)).trans (Int.add_zero q.z.neg)
  have hz : Eq (((Vec3.mk Int.one Int.zero Int.zero).pure.mul q).z) q.y :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.add (Int.zero_mul q.z) (Int.one_mul q.y)).trans (Int.zero_add q.y))
        (Int.zero_mul q.x)).trans (Int.sub_zero q.y))
      (Int.zero_mul q.w)).trans (Int.add_zero q.y)
  Quaternion.ext hw hx hy hz

private theorem oneAxis_mul_i (q : Quaternion) :
    Eq (q.mul (Vec3.mk Int.one Int.zero Int.zero).pure)
      (Quaternion.mk q.x.neg q.w q.z q.y.neg) :=
  have hw : Eq ((q.mul (Vec3.mk Int.one Int.zero Int.zero).pure).w) q.x.neg :=
    (Eq.map₂ Int.sub
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.sub (Int.mul_zero q.w) (Int.mul_one q.x)).trans (Int.zero_sub q.x))
        (Int.mul_zero q.y)).trans (Int.sub_zero q.x.neg))
      (Int.mul_zero q.z)).trans (Int.sub_zero q.x.neg)
  have hx : Eq ((q.mul (Vec3.mk Int.one Int.zero Int.zero).pure).x) q.w :=
    (Eq.map₂ Int.sub
      ((Eq.map₂ Int.add
        ((Eq.map₂ Int.add (Int.mul_one q.w) (Int.mul_zero q.x)).trans (Int.add_zero q.w))
        (Int.mul_zero q.y)).trans (Int.add_zero q.w))
      (Int.mul_zero q.z)).trans (Int.sub_zero q.w)
  have hy : Eq ((q.mul (Vec3.mk Int.one Int.zero Int.zero).pure).y) q.z :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.add
        ((Eq.map₂ Int.sub (Int.mul_zero q.w) (Int.mul_zero q.x)).trans (Int.sub_zero Int.zero))
        (Int.mul_zero q.y)).trans (Int.add_zero Int.zero))
      (Int.mul_one q.z)).trans (Int.zero_add q.z)
  have hz : Eq ((q.mul (Vec3.mk Int.one Int.zero Int.zero).pure).z) q.y.neg :=
    (Eq.map₂ Int.add
      ((Eq.map₂ Int.sub
        ((Eq.map₂ Int.add (Int.mul_zero q.w) (Int.mul_zero q.x)).trans (Int.add_zero Int.zero))
        (Int.mul_one q.y)).trans (Int.zero_sub q.y))
      (Int.mul_zero q.z)).trans (Int.add_zero q.y.neg)
  Quaternion.ext hw hx hy hz

private theorem oneAxis_i_centralizes_iff (q : Quaternion) :
    Iff
      (Eq ((Vec3.mk Int.one Int.zero Int.zero).pure.mul q)
        (q.mul (Vec3.mk Int.one Int.zero Int.zero).pure))
      (And (Eq q.y Int.zero) (Eq q.z Int.zero)) :=
  Iff.intro
    (fun h =>
      have normal : Eq (Quaternion.mk q.x.neg q.w q.z.neg q.y)
          (Quaternion.mk q.x.neg q.w q.z q.y.neg) :=
        (oneAxis_i_mul q).symm.trans (h.trans (oneAxis_mul_i q))
      And.intro
        (twoAxes_neg_eq_self_zero q.y (congrArg Quaternion.z normal).symm)
        (twoAxes_neg_eq_self_zero q.z (congrArg Quaternion.y normal)))
    (fun h =>
      have normal : Eq (Quaternion.mk q.x.neg q.w q.z.neg q.y)
          (Quaternion.mk q.x.neg q.w q.z q.y.neg) :=
        Quaternion.ext rfl rfl
          ((congrArg Int.neg h.right).trans (Int.neg_zero.trans h.right.symm))
          (h.left.trans (Int.neg_zero.symm.trans (congrArg Int.neg h.left).symm))
      (oneAxis_i_mul q).trans (normal.trans (oneAxis_mul_i q).symm))

private theorem oneAxis_sandwich_recover (a b q : Quaternion) :
    Eq ((a.mul ((a.conj.mul q).mul b)).mul b.conj)
      (Quaternion.scale ((Int.ofNat a.normSq).mul (Int.ofNat b.normSq)) q) :=
  let A := Int.ofNat a.normSq
  let B := Int.ofNat b.normSq
  have head : Eq (a.mul ((a.conj.mul q).mul b)) (Quaternion.scale A (q.mul b)) :=
    (Quaternion.mul_assoc a (a.conj.mul q) b).symm.trans
      ((congrArg (fun t : Quaternion => t.mul b) (Quaternion.mul_assoc a a.conj q).symm).trans
        ((congrArg (fun t : Quaternion => (t.mul q).mul b) (Quaternion.mul_conj_eq_normSq a)).trans
          ((congrArg (fun t : Quaternion => t.mul b) (Quaternion.scalar_mul A q)).trans
            (Quaternion.scale_mul_left A q b))))
  have tail : Eq ((q.mul b).mul b.conj) (Quaternion.scale B q) :=
    (Quaternion.mul_assoc q b b.conj).trans
      ((congrArg q.mul (Quaternion.mul_conj_eq_normSq b)).trans (Quaternion.mul_scalar B q))
  (congrArg (fun t : Quaternion => t.mul b.conj) head).trans
    ((Quaternion.scale_mul_left A (q.mul b) b.conj).trans
      ((congrArg (Quaternion.scale A) tail).trans (Quaternion.scale_mul q A B)))

private theorem oneAxis_sandwich_injective
    (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero) (u v : Quaternion)
    (h : Eq ((a.conj.mul u).mul b) ((a.conj.mul v).mul b)) : Eq u v :=
  let A := Int.ofNat a.normSq
  let B := Int.ofNat b.normSq
  have hA : Not (Eq A Int.zero) := fun e => Quaternion.normSq_ne_zero ha (Int.ofNat_inj.mp e)
  have hB : Not (Eq B Int.zero) := fun e => Quaternion.normSq_ne_zero hb (Int.ofNat_inj.mp e)
  Quaternion.scale_cancel (Int.mul_ne_zero hA hB)
    ((oneAxis_sandwich_recover a b u).symm.trans
      ((congrArg (fun t : Quaternion => (a.mul t).mul b.conj) h).trans
        (oneAxis_sandwich_recover a b v)))

private theorem oneAxis_ad_of_centralizes
    (a b : Quaternion) (ha : a.Nonzero) (hb : b.Nonzero) (v : Vec3)
    (h : Eq (v.pure.mul (a.conj.mul b)) ((a.conj.mul b).mul v.pure)) :
    RatVec3.Equiv (Ad a (RatVec3.ofInt v)) (Ad b (RatVec3.ofInt v)) :=
  let A := Int.ofNat a.normSq
  let B := Int.ofNat b.normSq
  let Z := a.conj.mul b
  let L := Quaternion.scale B (adjointQuaternion a v)
  let R := Quaternion.scale A (adjointQuaternion b v)
  have left : Eq ((a.conj.mul L).mul b) (Quaternion.scale (A.mul B) (v.pure.mul Z)) :=
    (twoAxes_sandwich_scale a b (adjointQuaternion a v) B).trans
      ((congrArg (Quaternion.scale B) (twoAxes_sandwich_left a b v)).trans
        ((Quaternion.scale_mul (v.pure.mul Z) B A).trans
          (congrArg (fun k : Int => Quaternion.scale k (v.pure.mul Z)) (Int.mul_comm B A))))
  have right : Eq ((a.conj.mul R).mul b) (Quaternion.scale (A.mul B) (Z.mul v.pure)) :=
    (twoAxes_sandwich_scale a b (adjointQuaternion b v) A).trans
      ((congrArg (Quaternion.scale A) (twoAxes_sandwich_right a b v)).trans
        (Quaternion.scale_mul (Z.mul v.pure) A B))
  have cleared : Eq L R := oneAxis_sandwich_injective a b ha hb L R
    (left.trans ((congrArg (Quaternion.scale (A.mul B)) h).trans right.symm))
  have nums : Eq (Vec3.scale B (adjointNum a v)) (Vec3.scale A (adjointNum b v)) :=
    congrArg Vec3.imaginary cleared
  (congrArg (fun n : Nat => Vec3.scale (Int.ofNat n) (adjointNum a v))
    (twoAxes_ad_den b hb v)).trans
    (nums.trans (congrArg (fun n : Nat => Vec3.scale (Int.ofNat n) (adjointNum b v))
      (twoAxes_ad_den a ha v)).symm)

/-- One labelled signed adjoint axis has exactly the relative quaternion fibre with y and z zero. -/
theorem ad_i_axis_iff_relative_yz_zero (a b : Quaternion)
    (ha : a.Nonzero) (hb : b.Nonzero) :
    Iff
      (RatVec3.Equiv
        (Ad a (RatVec3.ofInt (Vec3.mk Int.one Int.zero Int.zero)))
        (Ad b (RatVec3.ofInt (Vec3.mk Int.one Int.zero Int.zero))))
      (And
        (Eq (a.conj.mul b).y Int.zero)
        (Eq (a.conj.mul b).z Int.zero)) :=
  Iff.intro
    (fun h => (oneAxis_i_centralizes_iff (a.conj.mul b)).mp
      (twoAxes_centralizes a b ha hb (Vec3.mk Int.one Int.zero Int.zero) h))
    (fun h => oneAxis_ad_of_centralizes a b ha hb (Vec3.mk Int.one Int.zero Int.zero)
      ((oneAxis_i_centralizes_iff (a.conj.mul b)).mpr h))

end Geometry.Cayley3D
end Omega
