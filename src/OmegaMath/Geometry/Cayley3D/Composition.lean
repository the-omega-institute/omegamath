/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.RotationRay

/-!
Omega original.

The inverse and the composition law of the rational Cayley transform. The transform is a
bijection from rational three-vectors to the rational special orthogonal matrices whose trace
is not minus one, and a half-turn is the product of two Cayley rotations.
-/

noncomputable section

@[expose] public section

namespace Omega

open Quaternion.Polynomial

namespace RatVec3

/-- The rational vector `v / t`, stored with a positive denominator. At `t = 0` it returns `v`. -/
def divide (v : Vec3) (t : Int) : RatVec3 :=
  Int.rec (motive := fun _ => RatVec3) (fun n => ⟨v, n.pred⟩)
    (fun n => ⟨Vec3.scale Int.one.neg v, n⟩) t

/-- Clearing denominators in `v / t` returns `v`. -/
theorem divide_spec (v : Vec3) (t : Int) (ht : Not (Eq t Int.zero)) :
    Eq (Vec3.scale t (divide v t).num) (Vec3.scale (Int.ofNat (divide v t).den) v) :=
  (Int.rec (motive := fun t => Not (Eq t Int.zero) →
      Eq (Vec3.scale t (divide v t).num) (Vec3.scale (Int.ofNat (divide v t).den) v))
    (fun n => Nat.rec (motive := fun n => Not (Eq (Int.ofNat n) Int.zero) →
        Eq (Vec3.scale (Int.ofNat n) v) (Vec3.scale (Int.ofNat n.pred.succ) v))
      (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) n)
    (fun n _ => (Vec3.scale_mul v (Int.negSucc n) Int.one.neg).trans
      (congrArg (fun k : Int => Vec3.scale k v)
        ((Int.mul_neg (Int.negSucc n) Int.one).trans
          (congrArg Int.neg (Int.mul_one (Int.negSucc n))))))
    t) ht

end RatVec3

namespace Geometry.Cayley3D

/-- Equal rational vectors are exactly those whose integer quaternions `(d, v)` lie on one ray. -/
theorem cayleyQuaternion_ray_iff (s t : RatVec3) :
    Iff (Ternion.RayEquiv (cayleyQuaternion s) (cayleyQuaternion t)) (RatVec3.Equiv s t) :=
  let d := Int.ofNat s.den
  let e := Int.ofNat t.den
  Iff.intro
    (fun h => h.right.right.elim (fun k u => u.elim (fun l w =>
      have hw : Eq (k.mul d) (l.mul e) := congrArg Quaternion.w w.right.right
      let entry := fun (a b : Int) (h : Eq (k.mul a) (l.mul b)) =>
        (Int.eq_of_mul_eq_mul_left w.left
          (((Int.mul_assoc k e a).symm.trans ((Int.mul_right_comm k e a).trans
            ((congrArg (fun n : Int => n.mul e) h).trans ((Int.mul_right_comm l b e).trans
              ((congrArg (fun n : Int => n.mul b) hw.symm).trans (Int.mul_assoc k d b))))))
            : Eq (k.mul (e.mul a)) (k.mul (d.mul b)))
          : Eq (e.mul a) (d.mul b))
      Vec3.ext (entry s.num.x t.num.x (congrArg Quaternion.x w.right.right))
        (entry s.num.y t.num.y (congrArg Quaternion.y w.right.right))
        (entry s.num.z t.num.z (congrArg Quaternion.z w.right.right)))))
    (fun h => Ternion.RayEquiv.intro (cayleyQuaternion_nonzero s) (cayleyQuaternion_nonzero t) e d
      (Int.ofNat_succ_ne_zero t.denPred) (Int.ofNat_succ_ne_zero s.denPred)
      (Quaternion.ext (Int.mul_comm e d) (congrArg Vec3.x h) (congrArg Vec3.y h)
        (congrArg Vec3.z h)))

/-- Two Cayley matrices are equal exactly when their rational parameters are equal. -/
theorem cayley_equiv_iff (s t : RatVec3) :
    Iff (RatMat3.Equiv (Cayley s) (Cayley t)) (RatVec3.Equiv s t) :=
  (adjointMatrix_equiv_iff_ray (cayleyQuaternion s) (cayleyQuaternion t)
    (cayleyQuaternion_nonzero s) (cayleyQuaternion_nonzero t)).trans (cayleyQuaternion_ray_iff s t)

private theorem divide_ray (v : Vec3) (t : Int) (ht : Not (Eq t Int.zero)) :
    Ternion.RayEquiv (cayleyQuaternion (RatVec3.divide v t)) ⟨t, v.x, v.y, v.z⟩ :=
  let c := RatVec3.divide v t
  have h := RatVec3.divide_spec v t ht
  Ternion.RayEquiv.intro (cayleyQuaternion_nonzero c) (fun e => ht e.left) t (Int.ofNat c.den) ht
    (Int.ofNat_succ_ne_zero c.denPred)
    (Quaternion.ext (Int.mul_comm t (Int.ofNat c.den)) (congrArg Vec3.x h) (congrArg Vec3.y h)
      (congrArg Vec3.z h))

/-- The Cayley matrix of `v / t` is the rotation of the integer quaternion `(t, v)`. -/
theorem cayley_divide (v : Vec3) (t : Int) (ht : Not (Eq t Int.zero)) :
    RatMat3.Equiv (Cayley (RatVec3.divide v t)) (adjointMatrix ⟨t, v.x, v.y, v.z⟩) :=
  adjointMatrix_of_ray (divide_ray v t ht)

/-- The vector `(a₃₂ - a₂₃, a₁₃ - a₃₁, a₂₁ - a₁₂)` read from the skew part of a matrix. -/
def axial (a : Mat3) : Vec3 :=
  ⟨a.row3.y.sub a.row2.z, a.row1.z.sub a.row3.x, a.row2.x.sub a.row1.y⟩

/-- The inverse Cayley transform `axial(R - Rᵀ) / (1 + tr R)`. The common denominator of `R`
cancels between the numerator and the denominator. -/
def cayleyInverse (r : RatMat3) : RatVec3 :=
  RatVec3.divide (axial r.num) ((Int.ofNat r.den).add r.num.trace)

/-- Every rational special orthogonal matrix with trace different from minus one is recovered
from its inverse Cayley parameter. -/
theorem cayley_cayleyInverse (r : RatMat3) (hr : r.SpecialOrthogonal)
    (ht : Not (Eq ((Int.ofNat r.den).add r.num.trace) Int.zero)) :
    RatMat3.Equiv (Cayley (cayleyInverse r)) r :=
  RatMat3.equiv_trans (cayley_divide (axial r.num) ((Int.ofNat r.den).add r.num.trace) ht)
    (adjointMatrix_entryQuaternion r hr ht)

theorem cayley_specialOrthogonal (s : RatVec3) : (Cayley s).SpecialOrthogonal :=
  adjointMatrix_specialOrthogonal (cayleyQuaternion s) (cayleyQuaternion_nonzero s)

/-- One plus the trace of a Cayley matrix never vanishes. -/
theorem cayley_trace_ne_neg_one (s : RatVec3) :
    Not (Eq ((Int.ofNat (Cayley s).den).add (Cayley s).num.trace) Int.zero) :=
  fun h => Int.ofNat_succ_ne_zero s.denPred
    ((trace_eq_neg_one_iff (Cayley s) (cayleyQuaternion s) (cayleyQuaternion_nonzero s)
      (RatMat3.equiv_refl (Cayley s))).mp h)

/-- The identity `1 + tr R = 4 / (1 + s·s)` for the Cayley matrix of `s = v / d`: over the common
denominator `d² + v·v`, one plus the trace is `4 d²`. -/
theorem cayley_one_add_trace (s : RatVec3) :
    let d := Int.ofNat s.den
    And (Eq (Int.ofNat (Cayley s).den) ((d.mul d).add (s.num.dot3 s.num)))
      (Eq ((Int.ofNat (Cayley s).den).add (Cayley s).num.trace)
        (((Int.one.add Int.one).add (Int.one.add Int.one)).mul (d.mul d))) :=
  let q := cayleyQuaternion s
  have den : Eq (Int.ofNat (Cayley s).den) (q.dot q) :=
    (congrArg Int.ofNat (adjointMatrix_den q (cayleyQuaternion_nonzero s))).trans q.normSq_cast
  And.intro (den.trans (Int.add_assoc (q.w.mul q.w) (q.x.mul q.x)
      ((q.y.mul q.y).add (q.z.mul q.z))))
    ((congrArg (fun n : Int => n.add (Cayley s).num.trace) den).trans
    (normSq_add_trace q))

/-- The inverse formula returns the parameter of every Cayley matrix. -/
theorem cayleyInverse_cayley (s : RatVec3) : RatVec3.Equiv (cayleyInverse (Cayley s)) s :=
  (cayley_equiv_iff (cayleyInverse (Cayley s)) s).mp
    (cayley_cayleyInverse (Cayley s) (cayley_specialOrthogonal s) (cayley_trace_ne_neg_one s))

/-- A rational matrix is a Cayley matrix exactly when it is special orthogonal and its trace is
not minus one. -/
theorem exists_cayley_iff (r : RatMat3) :
    Iff (Exists (fun s : RatVec3 => RatMat3.Equiv (Cayley s) r))
      (And r.SpecialOrthogonal (Not (Eq ((Int.ofNat r.den).add r.num.trace) Int.zero))) :=
  Iff.intro
    (fun h => h.elim (fun s e => And.intro
      (RatMat3.SpecialOrthogonal.congr (RatMat3.equiv_symm e) (cayley_specialOrthogonal s))
      (fun ht => Int.ofNat_succ_ne_zero s.denPred
        ((trace_eq_neg_one_iff r (cayleyQuaternion s) (cayleyQuaternion_nonzero s) e).mp ht))))
    (fun h => Exists.intro (cayleyInverse r) (cayley_cayleyInverse r h.left h.right))

/-- The denominator `1 - a·b` after clearing the two positive denominators. -/
def gibbsDenominator (a b : RatVec3) : Int :=
  ((Int.ofNat a.den).mul (Int.ofNat b.den)).sub (a.num.dot3 b.num)

/-- The numerator `a + b + a × b` after clearing the two positive denominators. -/
def gibbsNumerator (a b : RatVec3) : Vec3 :=
  let u := a.num
  let v := b.num
  let d := Int.ofNat a.den
  let e := Int.ofNat b.den
  ⟨((e.mul u.x).add (d.mul v.x)).add ((u.y.mul v.z).sub (u.z.mul v.y)),
   ((e.mul u.y).add (d.mul v.y)).add ((u.z.mul v.x).sub (u.x.mul v.z)),
   ((e.mul u.z).add (d.mul v.z)).add ((u.x.mul v.y).sub (u.y.mul v.x))⟩

/-- The composed rational parameter `(a + b + a × b) / (1 - a·b)`. -/
def gibbsCompose (a b : RatVec3) : RatVec3 :=
  RatVec3.divide (gibbsNumerator a b) (gibbsDenominator a b)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem quaternion_product (a b : RatVec3) :
    Eq ((cayleyQuaternion a).mul (cayleyQuaternion b))
      ⟨gibbsDenominator a b, (gibbsNumerator a b).x, (gibbsNumerator a b).y,
        (gibbsNumerator a b).z⟩ :=
  let P := Coordinates.variables Nat.zero
  let Q := Coordinates.variables Nat.zero.succ.succ.succ.succ
  let dot := (P.x.mul Q.x).add ((P.y.mul Q.y).add (P.z.mul Q.z))
  let R : Coordinates := ⟨(P.w.mul Q.w).sub dot,
    ((Q.w.mul P.x).add (P.w.mul Q.x)).add ((P.y.mul Q.z).sub (P.z.mul Q.y)),
    ((Q.w.mul P.y).add (P.w.mul Q.y)).add ((P.z.mul Q.x).sub (P.x.mul Q.z)),
    ((Q.w.mul P.z).add (P.w.mul Q.z)).add ((P.x.mul Q.y).sub (P.y.mul Q.x))⟩
  (P.mul Q).sound R (.quaternion (cayleyQuaternion a) (.quaternion (cayleyQuaternion b) .nil)) rfl

private theorem cayley_mul_eq (a b : RatVec3) :
    Eq ((Cayley a).mul (Cayley b))
      (adjointMatrix ((cayleyQuaternion a).mul (cayleyQuaternion b))) :=
  (adjointMatrix_mul (cayleyQuaternion a) (cayleyQuaternion b) (cayleyQuaternion_nonzero a)
    (cayleyQuaternion_nonzero b)).symm

/-- The cleared denominator vanishes exactly when the rational dot product is one. -/
theorem gibbsDenominator_eq_zero_iff (a b : RatVec3) :
    Iff (Eq (gibbsDenominator a b) Int.zero)
      (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Int.one)) :=
  let n := a.den.mul b.den
  let t := a.num.dot3 b.num
  have hn : Not (Eq n Nat.zero) := fun e => (Nat.mul_eq_zero.mp e).elim
    (Nat.succ_ne_zero a.denPred) (Nat.succ_ne_zero b.denPred)
  have cross := IntRatio.value_cross_iff t Int.one n Nat.one hn (Nat.succ_ne_zero Nat.zero)
  Iff.intro
    (fun h => cross.mpr ((Int.mul_one t).trans
      ((Int.sub_eq_zero.mp h).symm.trans (Int.one_mul (Int.ofNat n)).symm)))
    (fun h => Int.sub_eq_zero.mpr (((Int.mul_one t).symm.trans
      ((cross.mp h).trans (Int.one_mul (Int.ofNat n)))).symm))

/-- Rodrigues' composition law: when `a·b ≠ 1`, the product of two Cayley matrices is the Cayley
matrix of `(a + b + a × b) / (1 - a·b)`. -/
theorem cayley_mul (a b : RatVec3)
    (h : Not (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Int.one))) :
    RatMat3.Equiv ((Cayley a).mul (Cayley b)) (Cayley (gibbsCompose a b)) :=
  RatMat3.equiv_trans (RatMat3.equiv_of_eq ((cayley_mul_eq a b).trans
      (congrArg adjointMatrix (quaternion_product a b))))
    (RatMat3.equiv_symm (cayley_divide (gibbsNumerator a b) (gibbsDenominator a b)
      (fun e => h ((gibbsDenominator_eq_zero_iff a b).mp e))))

/-- A product of two Cayley matrices is again a Cayley matrix exactly when `a·b ≠ 1`. -/
theorem exists_cayley_mul_iff (a b : RatVec3) :
    Iff (Exists (fun c : RatVec3 => RatMat3.Equiv (Cayley c) ((Cayley a).mul (Cayley b))))
      (Not (IntRatio.Equivalent (a.dot3 b) (IntRatio.ofInt Int.one))) :=
  Iff.intro
    (fun h e => ((exists_cayley_iff ((Cayley a).mul (Cayley b))).mp h).right
      ((trace_eq_neg_one_iff ((Cayley a).mul (Cayley b))
        ((cayleyQuaternion a).mul (cayleyQuaternion b))
        (Quaternion.nonzero_mul (cayleyQuaternion_nonzero a) (cayleyQuaternion_nonzero b))
        (RatMat3.equiv_of_eq (cayley_mul_eq a b).symm)).mpr
          ((congrArg Quaternion.w (quaternion_product a b)).trans
            ((gibbsDenominator_eq_zero_iff a b).mpr e))))
    (fun h => Exists.intro (gibbsCompose a b) (RatMat3.equiv_symm (cayley_mul a b h)))

/-- The inversion `n / N(n)` of a rational vector in the unit sphere. -/
def sphereInverse (n : RatVec3) : RatVec3 :=
  RatVec3.divide (Vec3.scale (Int.ofNat n.den) n.num) (n.num.dot3 n.num)

private theorem pure_dot (v : Vec3) : Eq (v.dot3 v) (Int.ofNat v.pure.normSq) :=
  (Vec3.dot_pure v v).symm.trans v.pure.normSq_cast.symm

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem half_turn_product (d : Int) (v : Vec3) :
    Eq ((Quaternion.mk d v.x v.y v.z).mul
        ⟨v.dot3 v, d.mul v.x, d.mul v.y, d.mul v.z⟩)
      (Quaternion.scale ((d.mul d).add (v.dot3 v)) v.pure) :=
  let P := Coordinates.variables Nat.zero
  let s := (P.x.mul P.x).add ((P.y.mul P.y).add (P.z.mul P.z))
  (P.mul ⟨s, P.w.mul P.x, P.w.mul P.y, P.w.mul P.z⟩).sound
    (Coordinates.scale ((P.w.mul P.w).add s) ⟨.zero, P.x, P.y, P.z⟩)
    (.cons d (.vector v .nil)) rfl

/-- The half-turn about any nonzero rational axis `n` is the product of the Cayley matrices of
`n` and `n / N(n)`. -/
theorem cayley_mul_sphereInverse (n : RatVec3) (hn : n.num.pure.Nonzero) :
    RatMat3.Equiv ((Cayley n).mul (Cayley (sphereInverse n))) (halfTurn n.num) :=
  let d := Int.ofNat n.den
  let v := n.num
  let s := v.dot3 v
  let q := Quaternion.mk s (d.mul v.x) (d.mul v.y) (d.mul v.z)
  let m := (n.den.mul n.den).add v.pure.normSq
  have hs : Not (Eq s Int.zero) := fun e =>
    Quaternion.normSq_ne_zero hn (Int.ofNat_inj.mp ((pure_dot v).symm.trans e))
  have hq : q.Nonzero := fun e => hs e.left
  have cast : Eq ((d.mul d).add s) (Int.ofNat m) := congrArg (d.mul d).add (pure_dot v)
  have hm : Not (Eq (Int.ofNat m) Int.zero) := fun e =>
    Quaternion.normSq_ne_zero hn (Nat.eq_zero_of_add_eq_zero (Int.ofNat_inj.mp e)).right
  RatMat3.equiv_trans (RatMat3.mul_congr (RatMat3.equiv_refl (Cayley n))
      (cayley_divide (Vec3.scale d v) s hs))
    (RatMat3.equiv_trans (RatMat3.equiv_of_eq
        ((adjointMatrix_mul (cayleyQuaternion n) q (cayleyQuaternion_nonzero n) hq).symm.trans
          (congrArg adjointMatrix ((half_turn_product d v).trans
            (congrArg (fun k : Int => Quaternion.scale k v.pure) cast)))))
      (RatMat3.equiv_trans (adjointMatrix_scale (Int.ofNat m) hm v.pure hn)
        (RatMat3.equiv_of_eq (halfTurn_eq_adjointMatrix v).symm)))

end Geometry.Cayley3D
end Omega
