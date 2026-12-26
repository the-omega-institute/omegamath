/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.Matrix
public import OmegaMath.Arithmetic.Euclidean.GCD

/-!
Omega original.

The rational rotation matrix of an integer quaternion and its denominators. A
natural number that clears every entry of the matrix is a multiple of the
squared norm, up to a factor four and the square of any integer inner product
with the quaternion. For a primitive quaternion of odd squared norm the
clearing numbers are exactly the multiples of the squared norm.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace Mat3

/-- The sum of the products of corresponding entries. -/
def pairing (a b : Mat3) : Int :=
  (a.row1.dot3 b.row1).add ((a.row2.dot3 b.row2).add (a.row3.dot3 b.row3))

private theorem sum_scale (k a b c : Int) :
    Eq ((k.mul a).add ((k.mul b).add (k.mul c))) (k.mul (a.add (b.add c))) :=
  (congrArg (k.mul a).add (Int.mul_add k b c).symm).trans (Int.mul_add k a (b.add c)).symm

private theorem dot3_scale (k : Int) (a b : Vec3) :
    Eq ((Vec3.scale k a).dot3 b) (k.mul (a.dot3 b)) :=
  (Eq.map₂ Int.add (Int.mul_assoc k a.x b.x)
    (Eq.map₂ Int.add (Int.mul_assoc k a.y b.y) (Int.mul_assoc k a.z b.z))).trans
    (sum_scale k (a.x.mul b.x) (a.y.mul b.y) (a.z.mul b.z))

theorem pairing_scale (k : Int) (a b : Mat3) :
    Eq ((scale k a).pairing b) (k.mul (a.pairing b)) :=
  (Eq.map₂ Int.add (dot3_scale k a.row1 b.row1)
    (Eq.map₂ Int.add (dot3_scale k a.row2 b.row2) (dot3_scale k a.row3 b.row3))).trans
    (sum_scale k (a.row1.dot3 b.row1) (a.row2.dot3 b.row2) (a.row3.dot3 b.row3))

theorem scale_mul (a : Mat3) (k l : Int) : Eq (scale k (scale l a)) (scale (k.mul l) a) :=
  ext (Vec3.scale_mul a.row1 k l) (Vec3.scale_mul a.row2 k l) (Vec3.scale_mul a.row3 k l)

end Mat3

/-- Multiplying the rational matrix by the natural number gives an integer matrix. -/
def RatMat3.Clears (a : RatMat3) (d : Nat) : Prop :=
  Exists fun m : Mat3 => Eq (Mat3.scale (Int.ofNat d) a.num) (Mat3.scale (Int.ofNat a.den) m)

namespace Geometry.Cayley3D

open Quaternion.Polynomial

/-- The nine integer numerators of the rotation of an integer quaternion. -/
def rotationNum (q : Quaternion) : Mat3 := cayleyNum q.w ⟨q.x, q.y, q.z⟩

/-- The rational rotation matrix of an integer quaternion, over its squared norm. -/
def rotation (q : Quaternion) : RatMat3 := ⟨rotationNum q, q.normSq.pred⟩

theorem rotation_den (q : Quaternion) (hq : q.Nonzero) : Eq (rotation q).den q.normSq :=
  adjointDen_eq q hq

/-- The rotation matrix acts on rational vectors by the adjoint action. -/
theorem rotation_apply (q : Quaternion) (v : RatVec3) : Eq ((rotation q).apply v) (Ad q v) :=
  RatVec3.eq_of_num_den (cayleyNum_apply q.w ⟨q.x, q.y, q.z⟩ v.num) rfl

private structure Row where
  x : Expr
  y : Expr
  z : Expr

private def Row.dot (a b : Row) : Expr := (a.x.mul b.x).add ((a.y.mul b.y).add (a.z.mul b.z))

private structure Rows where
  row1 : Row
  row2 : Row
  row3 : Row

private def Rows.pairing (a b : Rows) : Expr :=
  (a.row1.dot b.row1).add ((a.row2.dot b.row2).add (a.row3.dot b.row3))

private def Rows.mul (a b : Rows) : Rows :=
  let c1 : Row := ⟨b.row1.x, b.row2.x, b.row3.x⟩
  let c2 : Row := ⟨b.row1.y, b.row2.y, b.row3.y⟩
  let c3 : Row := ⟨b.row1.z, b.row2.z, b.row3.z⟩
  let row := fun v : Row => ⟨v.dot c1, v.dot c2, v.dot c3⟩
  ⟨row a.row1, row a.row2, row a.row3⟩

private def numerators (q : Coordinates) : Rows :=
  let d := q.w
  let x := q.x
  let y := q.y
  let z := q.z
  let b := d.sq.sub (x.sq.add (y.sq.add z.sq))
  ⟨⟨b.add x.sq.double, ((x.mul y).sub (d.mul z)).double, ((x.mul z).add (d.mul y)).double⟩,
   ⟨((y.mul x).add (d.mul z)).double, b.add y.sq.double, ((y.mul z).sub (d.mul x)).double⟩,
   ⟨((z.mul x).sub (d.mul y)).double, ((z.mul y).add (d.mul x)).double, b.add z.sq.double⟩⟩

private def values (p q : Quaternion) : Values :=
  .cons p.w (.cons p.x (.cons p.y (.cons p.z
    (.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))))))

private def second : Coordinates := Coordinates.variables Nat.zero.succ.succ.succ.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The numerators of the rotation matrices multiply like the quaternions. -/
theorem rotationNum_mul (p q : Quaternion) :
    Eq (rotationNum (p.mul q)) ((rotationNum p).mul (rotationNum q)) :=
  let P := Coordinates.variables Nat.zero
  let Q := second
  let l := numerators (P.mul Q)
  let r := (numerators P).mul (numerators Q)
  let v := values p q
  Mat3.ext
    (Vec3.ext (l.row1.x.sound r.row1.x v rfl) (l.row1.y.sound r.row1.y v rfl)
      (l.row1.z.sound r.row1.z v rfl))
    (Vec3.ext (l.row2.x.sound r.row2.x v rfl) (l.row2.y.sound r.row2.y v rfl)
      (l.row2.z.sound r.row2.z v rfl))
    (Vec3.ext (l.row3.x.sound r.row3.x v rfl) (l.row3.y.sound r.row3.y v rfl)
      (l.row3.z.sound r.row3.z v rfl))

/-- The natural number four, as two times two. -/
def four : Nat := Nat.one.succ.mul Nat.one.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Four times the squared inner product of two quaternions is the product of the squared
norms plus the pairing of the two numerator matrices. -/
theorem rotationNum_pairing (q u : Quaternion) :
    Eq ((Int.ofNat four).mul ((q.dot u).mul (q.dot u)))
      (((q.dot q).mul (u.dot u)).add ((rotationNum q).pairing (rotationNum u))) :=
  let P := Coordinates.variables Nat.zero
  let Q := second
  let two := Expr.one.add .one
  ((two.mul two).mul ((P.dot Q).mul (P.dot Q))).sound
    (((P.dot P).mul (Q.dot Q)).add ((numerators P).pairing (numerators Q))) (values q u) rfl

private theorem swap (a b c : Int) : Eq (a.mul (b.mul c)) (b.mul (a.mul c)) :=
  (Int.mul_assoc a b c).symm.trans
    ((congrArg (fun t : Int => t.mul c) (Int.mul_comm a b)).trans (Int.mul_assoc b a c))

/-- If a natural number clears the rotation matrix of a nonzero integer quaternion, then the
squared norm divides four times that number times the square of the inner product of the
quaternion with any integer quaternion. -/
theorem normSq_dvd_of_rotation_clears (q : Quaternion) (hq : q.Nonzero) (d : Nat)
    (clears : (rotation q).Clears d) (u : Quaternion) :
    Arithmetic.Dvd q.normSq ((four.mul d).mul ((q.dot u).natAbs.mul (q.dot u).natAbs)) :=
  clears.elim fun m e =>
    let D := Int.ofNat d
    let n := Int.ofNat q.normSq
    let t := (q.dot u).mul (q.dot u)
    let N := rotationNum q
    let U := rotationNum u
    let s := u.dot u
    let k := (D.mul s).add (m.pairing U)
    have cleared : Eq (Mat3.scale D N) (Mat3.scale n m) :=
      e.trans (congrArg (fun c => Mat3.scale (Int.ofNat c) m) (rotation_den q hq))
    have pairings : Eq (D.mul (N.pairing U)) (n.mul (m.pairing U)) :=
      (Mat3.pairing_scale D N U).symm.trans
        ((congrArg (fun a : Mat3 => a.pairing U) cleared).trans (Mat3.pairing_scale n m U))
    have product : Eq (((Int.ofNat four).mul D).mul t) (n.mul k) :=
      (congrArg (fun c : Int => c.mul t) (Int.mul_comm (Int.ofNat four) D)).trans
        ((Int.mul_assoc D (Int.ofNat four) t).trans
          ((congrArg D.mul ((rotationNum_pairing q u).trans
            (congrArg (fun c : Int => (c.mul s).add (N.pairing U)) q.normSq_cast.symm))).trans
            ((Int.mul_add D (n.mul s) (N.pairing U)).trans
              ((Eq.map₂ Int.add (swap D n s) pairings).trans
                (Int.mul_add n (D.mul s) (m.pairing U)).symm))))
    have cast : Eq (Int.ofNat ((four.mul d).mul ((q.dot u).natAbs.mul (q.dot u).natAbs)))
        (n.mul k) :=
      (congrArg ((Int.ofNat four).mul D).mul Int.natAbs_mul_self).trans product
    Exists.intro k.natAbs ((congrArg Int.natAbs cast).trans (Int.natAbs_mul n k))

/-- Every multiple of the squared norm clears the rotation matrix. -/
theorem rotation_clears_of_dvd (q : Quaternion) (hq : q.Nonzero) (d : Nat)
    (h : Arithmetic.Dvd q.normSq d) : (rotation q).Clears d :=
  h.elim fun k e =>
    Exists.intro (Mat3.scale (Int.ofNat k) (rotationNum q))
      ((congrArg (fun c => Mat3.scale (Int.ofNat c) (rotationNum q))
        (e.trans (congrArg (fun c : Nat => c.mul k) (rotation_den q hq).symm))).trans
        (Mat3.scale_mul (rotationNum q) (Int.ofNat (rotation q).den) (Int.ofNat k)).symm)

private theorem gcd_two (n : Nat) (odd : Not (Arithmetic.Dvd Nat.one.succ n)) :
    Eq (Arithmetic.gcd n Nat.one.succ) Nat.one :=
  let two := Nat.one.succ
  let g := Arithmetic.gcd n two
  let claim := fun g : Nat => Arithmetic.Dvd g n → Arithmetic.Dvd g two → Eq g Nat.one
  (Nat.rec (motive := claim)
    (fun _ h => h.elim fun k e =>
      False.elim (Nat.succ_ne_zero Nat.one (e.trans (Nat.zero_mul k))))
    (fun a _ => Nat.rec (motive := fun a => claim a.succ) (fun _ _ => rfl)
      (fun b _ => Nat.rec (motive := fun b => claim b.succ.succ)
        (fun h _ => False.elim (odd h))
        (fun c _ _ h => False.elim (Nat.not_succ_le_zero c (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ
            (Arithmetic.le_of_dvd_of_pos h (Nat.succ_le_succ (Nat.zero_le Nat.one))))))) b) a) g)
    (Arithmetic.gcd_dvd_left n two) (Arithmetic.gcd_dvd_right n two)

/-- For a primitive integer quaternion of odd squared norm, the natural numbers that clear
its rotation matrix are exactly the multiples of the squared norm. Primitivity is witnessed
by an integer quaternion with inner product one. -/
theorem rotation_clears_iff (q v : Quaternion) (primitive : Eq (q.dot v) Int.one)
    (odd : Not (Arithmetic.Dvd Nat.one.succ q.normSq)) (d : Nat) :
    Iff ((rotation q).Clears d) (Arithmetic.Dvd q.normSq d) :=
  let two := Nat.one.succ
  have hq : q.Nonzero := Quaternion.nonzero_of_normSq_ne_zero fun e =>
    odd (Eq.subst (motive := Arithmetic.Dvd two) e.symm (Arithmetic.dvd_zero two))
  have cancel := fun (a : Nat) (h : Arithmetic.Dvd q.normSq (two.mul a)) =>
    Arithmetic.dvd_of_dvd_mul_of_gcd_eq_one (gcd_two q.normSq odd) h
  Iff.intro
    (fun clears =>
      have h := normSq_dvd_of_rotation_clears q hq d clears v
      have unit : Eq ((four.mul d).mul ((q.dot v).natAbs.mul (q.dot v).natAbs))
          (two.mul (two.mul d)) :=
        (congrArg (fun t : Int => (four.mul d).mul (t.natAbs.mul t.natAbs)) primitive).trans
          ((congrArg (four.mul d).mul (Nat.mul_one Nat.one)).trans
            ((Nat.mul_one (four.mul d)).trans (Nat.mul_assoc two two d)))
      cancel d (cancel (two.mul d) (Eq.subst (motive := Arithmetic.Dvd q.normSq) unit h)))
    (rotation_clears_of_dvd q hq d)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Oddness cannot be dropped. The primitive quaternion 1 + i has squared norm two and an
integer rotation matrix. -/
theorem rotation_clears_needs_odd :
    let q : Quaternion := ⟨Int.one, Int.one, Int.zero, Int.zero⟩
    And (Eq (q.dot Quaternion.one) Int.one)
      (And ((rotation q).Clears Nat.one) (Not (Arithmetic.Dvd q.normSq Nat.one))) :=
  let o := Int.zero
  let p := Int.one
  And.intro rfl (And.intro
    (Exists.intro ⟨⟨p, o, o⟩, ⟨o, o, p.neg⟩, ⟨o, p, o⟩⟩ rfl)
    (fun h => Nat.succ_ne_zero Nat.zero (Nat.succ.inj (Arithmetic.dvd_one h))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Primitivity cannot be dropped. The quaternion 3 has odd squared norm nine and an
integer rotation matrix. -/
theorem rotation_clears_needs_primitive :
    let q := Quaternion.scalar (Int.ofNat Nat.one.succ.succ)
    And (Not (Arithmetic.Dvd Nat.one.succ q.normSq))
      (And ((rotation q).Clears Nat.one) (Not (Arithmetic.Dvd q.normSq Nat.one))) :=
  let q := Quaternion.scalar (Int.ofNat Nat.one.succ.succ)
  And.intro
    (fun h => Nat.succ_ne_zero Nat.zero ((Arithmetic.dvd_iff_remainder_zero q.normSq Nat.one.succ
      (Nat.succ_le_succ (Nat.zero_le Nat.one))).mp h))
    (And.intro (Exists.intro Mat3.one rfl)
      (fun h => Nat.succ_ne_zero _ (Nat.succ.inj (Arithmetic.dvd_one h))))

end Geometry.Cayley3D
end Omega
