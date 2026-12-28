/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorGram
public import OmegaMath.Geometry.Cayley3D.Adjoint

/-!
Omega original.

Eleven ordinary rational coordinates for the projective cutoff-two reading.
The all-nonzero-quaternion adjoint supplies nine rotation entries, divided by
the squared spinor radius. Finite energies consume the existing moment certificate.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalProjectiveSpinorFeatureEleven

open Polynomial
open Geometry.Cayley3D

/-- Eleven scalar coordinates, stored as a head and five coordinate pairs. -/
structure Feature11 where
  head : FiniteRatio
  pair12 : CoordinatePair FiniteRatio
  pair34 : CoordinatePair FiniteRatio
  pair56 : CoordinatePair FiniteRatio
  pair78 : CoordinatePair FiniteRatio
  pair910 : CoordinatePair FiniteRatio

/-- The rational projective feature, in affine-tail, first-block, second-block order. -/
def feature11 (p : PythSpinor) : Feature11 :=
  let c1 := Ad p.num (RatVec3.ofInt ⟨Int.one, Int.zero, Int.zero⟩)
  let c2 := Ad p.num (RatVec3.ofInt ⟨Int.zero, Int.one, Int.zero⟩)
  let c3 := Ad p.num (RatVec3.ofInt ⟨Int.zero, Int.zero, Int.one⟩)
  let d := c1.denPred
  let D := Int.ofNat c1.den
  let a : Quaternion := ⟨Int.ofNat 6, Int.ofNat 3, Int.one, Int.zero⟩
  let X : Quaternion := ⟨c1.num.x, c1.num.y, c1.num.z, c2.num.x⟩
  let Y : Quaternion := ⟨c2.num.y, c2.num.z, c3.num.x, c3.num.y⟩
  let t := c3.num.z
  let ax := a.mul X
  let ay := a.mul Y
  let e := IntRatio.mulDenPred 45 d
  ⟨⟨(D.mul (Int.ofNat 4)).add (t.mul (Int.ofNat 6)), e⟩,
   CoordinatePair.of
     ⟨(D.mul ((Int.ofNat 21).neg)).add (t.mul (Int.ofNat 3)), e⟩
     ⟨(D.mul (Int.ofNat 39)).add (t.mul Int.one), e⟩,
   CoordinatePair.of ⟨ax.w, e⟩ ⟨ax.x, e⟩,
   CoordinatePair.of ⟨ax.y, e⟩ ⟨ax.z, e⟩,
   CoordinatePair.of ⟨ay.w, e⟩ ⟨ay.x, e⟩,
   CoordinatePair.of ⟨ay.y, e⟩ ⟨ay.z, e⟩⟩

/-- The unweighted standard dot of exactly the eleven stored scalar coordinates. -/
def dot11 (u v : Feature11) : FiniteRatio :=
  (Sequence.cons (CoordinatePair.of u.head v.head)
    (Sequence.cons (CoordinatePair.of u.pair12.u v.pair12.u)
      (Sequence.cons (CoordinatePair.of u.pair12.v v.pair12.v)
        (Sequence.cons (CoordinatePair.of u.pair34.u v.pair34.u)
          (Sequence.cons (CoordinatePair.of u.pair34.v v.pair34.v)
            (Sequence.cons (CoordinatePair.of u.pair56.u v.pair56.u)
              (Sequence.cons (CoordinatePair.of u.pair56.v v.pair56.v)
                (Sequence.cons (CoordinatePair.of u.pair78.u v.pair78.u)
                  (Sequence.cons (CoordinatePair.of u.pair78.v v.pair78.v)
                    (Sequence.cons (CoordinatePair.of u.pair910.u v.pair910.u)
                      (Sequence.cons (CoordinatePair.of u.pair910.v v.pair910.v)
                        Sequence.nil))))))))))).sum
    FiniteRatio.zero FiniteRatio.add (fun pair => pair.u.mul pair.v)

/-- Coordinatewise equality of represented rational feature values. -/
def Feature11.Equivalent (u v : Feature11) : Prop :=
  And (u.head.Equivalent v.head)
    (And (u.pair12.u.Equivalent v.pair12.u)
      (And (u.pair12.v.Equivalent v.pair12.v)
        (And (u.pair34.u.Equivalent v.pair34.u)
          (And (u.pair34.v.Equivalent v.pair34.v)
            (And (u.pair56.u.Equivalent v.pair56.u)
              (And (u.pair56.v.Equivalent v.pair56.v)
                (And (u.pair78.u.Equivalent v.pair78.u)
                  (And (u.pair78.v.Equivalent v.pair78.v)
                    (And (u.pair910.u.Equivalent v.pair910.u)
                      (u.pair910.v.Equivalent v.pair910.v))))))))))

private abbrev basis1 : Vec3 := ⟨Int.one, Int.zero, Int.zero⟩
private abbrev basis2 : Vec3 := ⟨Int.zero, Int.one, Int.zero⟩
private abbrev basis3 : Vec3 := ⟨Int.zero, Int.zero, Int.one⟩
private abbrev column1 (p : PythSpinor) := Ad p.num (RatVec3.ofInt basis1)
private abbrev column2 (p : PythSpinor) := Ad p.num (RatVec3.ofInt basis2)
private abbrev column3 (p : PythSpinor) := Ad p.num (RatVec3.ofInt basis3)
private abbrev rotationDen (p : PythSpinor) := (column1 p).den
private abbrev featureDenPred (p : PythSpinor) := IntRatio.mulDenPred 45 (column1 p).denPred
private abbrev multiplier : Quaternion := ⟨Int.ofNat 6, Int.ofNat 3, Int.one, Int.zero⟩
private abbrev blockX (p : PythSpinor) : Quaternion :=
  ⟨(column1 p).num.x, (column1 p).num.y, (column1 p).num.z, (column2 p).num.x⟩
private abbrev blockY (p : PythSpinor) : Quaternion :=
  ⟨(column2 p).num.y, (column2 p).num.z, (column3 p).num.x, (column3 p).num.y⟩
private abbrev tail (p : PythSpinor) := (column3 p).num.z
private abbrev affineTail (p : PythSpinor) : Vec3 :=
  let D := Int.ofNat (rotationDen p)
  let t := tail p
  ⟨(D.mul (Int.ofNat 4)).add (t.mul (Int.ofNat 6)),
   (D.mul ((Int.ofNat 21).neg)).add (t.mul (Int.ofNat 3)),
   (D.mul (Int.ofNat 39)).add (t.mul Int.one)⟩
private abbrev crossTrace (a b : Quaternion) : Int :=
  ((adjointNum a basis1).dot3 (adjointNum b basis1)).add
    (((adjointNum a basis2).dot3 (adjointNum b basis2)).add
      ((adjointNum a basis3).dot3 (adjointNum b basis3)))

private theorem equivalent_of_eq {a b : IntRatio} (h : Eq a b) :
    IntRatio.Equivalent a b :=
  Eq.subst (motive := fun x => IntRatio.Equivalent x b) h.symm
    (IntRatio.equivalent_refl b)

private theorem rotation_den (p : PythSpinor) : Eq (rotationDen p) p.num.normSq :=
  (ad_den p.num (RatVec3.ofInt basis1) p.nonzero).trans (Nat.mul_one p.num.normSq)

private theorem feature_den (p : PythSpinor) :
    Eq (featureDenPred p).succ ((46 : Nat).mul (rotationDen p)) :=
  (IntRatio.nat_denominator_mul 45 (column1 p).denPred).symm

private theorem rotation_self_dot (p : PythSpinor) :
    Eq (p.num.dot p.num) (Int.ofNat (rotationDen p)) :=
  p.num.normSq_cast.symm.trans (congrArg Int.ofNat (rotation_den p).symm)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem multiplier_dot : Eq (multiplier.dot multiplier) (Int.ofNat 46) := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem affine_constants :
    And (Eq ((⟨Int.ofNat 4, (Int.ofNat 21).neg, Int.ofNat 39⟩ : Vec3).dot3
      ⟨Int.ofNat 4, (Int.ofNat 21).neg, Int.ofNat 39⟩) (Int.ofNat 1978))
      (And (Eq ((⟨Int.ofNat 6, Int.ofNat 3, Int.one⟩ : Vec3).dot3
        ⟨Int.ofNat 6, Int.ofNat 3, Int.one⟩) (Int.ofNat 46))
        (Eq ((⟨Int.ofNat 4, (Int.ofNat 21).neg, Int.ofNat 39⟩ : Vec3).dot3
          ⟨Int.ofNat 6, Int.ofNat 3, Int.one⟩) Int.zero)) :=
  And.intro rfl (And.intro rfl rfl)

-- This identity is universal in all eight integer coordinates, including zero.
set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cleared_cross_trace (a b : Quaternion) :
    Eq (crossTrace a b)
      (((Int.ofNat 4).mul (Int.square (a.dot b))).sub ((a.dot a).mul (b.dot b))) :=
  let A := Quaternion.Polynomial.Coordinates.variables Nat.zero
  let B := Quaternion.Polynomial.Coordinates.variables 4
  let E1 : Quaternion.Polynomial.Coordinates := ⟨.zero, .one, .zero, .zero⟩
  let E2 : Quaternion.Polynomial.Coordinates := ⟨.zero, .zero, .one, .zero⟩
  let E3 : Quaternion.Polynomial.Coordinates := ⟨.zero, .zero, .zero, .one⟩
  let dot3 := fun (u v : Quaternion.Polynomial.Coordinates) =>
    (u.x.mul v.x).add ((u.y.mul v.y).add (u.z.mul v.z))
  let trace := (dot3 ((A.mul E1).mul A.conj) ((B.mul E1).mul B.conj)).add
    ((dot3 ((A.mul E2).mul A.conj) ((B.mul E2).mul B.conj)).add
      (dot3 ((A.mul E3).mul A.conj) ((B.mul E3).mul B.conj)))
  let rhs := ((Quaternion.Polynomial.Expr.one.double.double).mul (A.dot B).sq).sub
    ((A.dot A).mul (B.dot B))
  let values := Quaternion.Polynomial.Values.cons a.w (.cons a.x (.cons a.y (.cons a.z
    (.cons b.w (.cons b.x (.cons b.y (.cons b.z .nil)))))))
  trace.sound rhs values rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem affine_tail_dot (D E t s : Int) :
    Eq ((⟨(D.mul (Int.ofNat 4)).add (t.mul (Int.ofNat 6)),
      (D.mul ((Int.ofNat 21).neg)).add (t.mul (Int.ofNat 3)),
      (D.mul (Int.ofNat 39)).add (t.mul Int.one)⟩ : Vec3).dot3
      ⟨(E.mul (Int.ofNat 4)).add (s.mul (Int.ofNat 6)),
       (E.mul ((Int.ofNat 21).neg)).add (s.mul (Int.ofNat 3)),
       (E.mul (Int.ofNat 39)).add (s.mul Int.one)⟩)
      (((Int.ofNat 1978).mul (D.mul E)).add ((Int.ofNat 46).mul (t.mul s))) :=
  let d := Quaternion.Polynomial.Expr.var 0
  let e := Quaternion.Polynomial.Expr.var 1
  let x := Quaternion.Polynomial.Expr.var 2
  let y := Quaternion.Polynomial.Expr.var 3
  let unitExpr := Quaternion.Polynomial.Expr.one
  let three := unitExpr.double.add unitExpr
  let four := unitExpr.double.double
  let six := three.double
  let twentyOne := (four.double.double.add four).add unitExpr
  let thirtyNine := ((four.double.double.double.add four).add three)
  let first := ((d.mul four).add (x.mul six)).mul ((e.mul four).add (y.mul six))
  let second := ((d.mul twentyOne.neg).add (x.mul three)).mul
    ((e.mul twentyOne.neg).add (y.mul three))
  let third := ((d.mul thirtyNine).add (x.mul unitExpr)).mul
    ((e.mul thirtyNine).add (y.mul unitExpr))
  let uu := four.sq.add (twentyOne.neg.sq.add thirtyNine.sq)
  let vv := six.sq.add (three.sq.add unitExpr.sq)
  let uv := (four.mul six).add ((twentyOne.neg.mul three).add (thirtyNine.mul unitExpr))
  have expand := (first.add (second.add third)).sound
    ((uu.mul (d.mul e)).add
      ((uv.mul ((d.mul y).add (x.mul e))).add (vv.mul (x.mul y))))
    (.cons D (.cons E (.cons t (.cons s .nil)))) rfl
  have constants := Eq.map₂ Int.add
    (congrArg (fun a : Int => a.mul (D.mul E)) affine_constants.left)
    (Eq.map₂ Int.add
      (congrArg (fun a : Int => a.mul ((D.mul s).add (t.mul E))) affine_constants.right.right)
      (congrArg (fun a : Int => a.mul (t.mul s)) affine_constants.right.left))
  expand.trans (constants.trans
    (congrArg (fun a : Int => ((Int.ofNat 1978).mul (D.mul E)).add a)
      ((congrArg (fun a : Int => a.add ((Int.ofNat 46).mul (t.mul s)))
        (Int.zero_mul ((D.mul s).add (t.mul E)))).trans (Int.zero_add _))))

private theorem fraction_product (a b : Int) (d e : Nat) :
    Eq (((⟨a, d⟩ : FiniteRatio).mul ⟨b, e⟩).toRatio)
      (IntRatio.value (a.mul b) (d.succ.mul e.succ)) :=
  IntRatio.value_mul a b d.succ e.succ

private def raw3 (u v : Vec3) (d e : Nat) : FiniteRatio :=
  ((⟨u.x, d⟩ : FiniteRatio).mul ⟨v.x, e⟩).add
    (((⟨u.y, d⟩ : FiniteRatio).mul ⟨v.y, e⟩).add
      ((⟨u.z, d⟩ : FiniteRatio).mul ⟨v.z, e⟩))

private theorem raw3_toRatio (u v : Vec3) (d e : Nat) :
    IntRatio.Equivalent (raw3 u v d e).toRatio
      (IntRatio.value (u.dot3 v) (d.succ.mul e.succ)) :=
  let r := d.succ.mul e.succ
  (IntRatio.add_congr (equivalent_of_eq (fraction_product u.x v.x d e))
    ((IntRatio.add_congr (equivalent_of_eq (fraction_product u.y v.y d e))
      (equivalent_of_eq (fraction_product u.z v.z d e))).trans
      (IntRatio.value_add_same (u.y.mul v.y) (u.z.mul v.z) r))).trans
    (IntRatio.value_add_same (u.x.mul v.x) ((u.y.mul v.y).add (u.z.mul v.z)) r)

private def raw4 (u v : Quaternion) (d e : Nat) : FiniteRatio :=
  (((⟨u.w, d⟩ : FiniteRatio).mul ⟨v.w, e⟩).add
    ((⟨u.x, d⟩ : FiniteRatio).mul ⟨v.x, e⟩)).add
  (((⟨u.y, d⟩ : FiniteRatio).mul ⟨v.y, e⟩).add
    ((⟨u.z, d⟩ : FiniteRatio).mul ⟨v.z, e⟩))

private theorem raw4_toRatio (u v : Quaternion) (d e : Nat) :
    IntRatio.Equivalent (raw4 u v d e).toRatio
      (IntRatio.value (u.dot v) (d.succ.mul e.succ)) :=
  let r := d.succ.mul e.succ
  have first := (IntRatio.add_congr
    (equivalent_of_eq (fraction_product u.w v.w d e))
    (equivalent_of_eq (fraction_product u.x v.x d e))).trans
    (IntRatio.value_add_same (u.w.mul v.w) (u.x.mul v.x) r)
  have second := (IntRatio.add_congr
    (equivalent_of_eq (fraction_product u.y v.y d e))
    (equivalent_of_eq (fraction_product u.z v.z d e))).trans
    (IntRatio.value_add_same (u.y.mul v.y) (u.z.mul v.z) r)
  (IntRatio.add_congr first second).trans
    (IntRatio.value_add_same ((u.w.mul v.w).add (u.x.mul v.x))
      ((u.y.mul v.y).add (u.z.mul v.z)) r)

private theorem fold_eleven (a b c d e f g h i j k : FiniteRatio) :
    (a.add (b.add (c.add (d.add (e.add (f.add (g.add (h.add (i.add
      (j.add (k.add FiniteRatio.zero))))))))))).Equivalent
      ((a.add (b.add c)).add
        ((((d.add e).add (f.add g))).add ((h.add i).add (j.add k)))) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons d (.cons e (.cons f
    (.cons g (.cons h (.cons i (.cons j (.cons k (Variables.nil rationalRing)))))))))))
  prove rationalRing rationalRingLaws vars
    (.add e0 (.add e1 (.add e2 (.add e3 (.add e4 (.add e5 (.add e6
      (.add e7 (.add (.var 8) (.add (.var 9) (.add (.var 10) .zero)))))))))))
    (.add (.add e0 (.add e1 e2))
      (.add (.add (.add e3 e4) (.add e5 e6)) (.add (.add e7 (.var 8)) (.add (.var 9) (.var 10))))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem regroup_nine (a b c d e f g h i : Int) :
    Eq (((((a.add b).add (c.add d)).add ((e.add f).add (g.add h))).add i))
      ((a.add (b.add c)).add ((d.add (e.add f)).add (g.add (h.add i)))) :=
  let A := Quaternion.Polynomial.Expr.var 0
  let B := Quaternion.Polynomial.Expr.var 1
  let C := Quaternion.Polynomial.Expr.var 2
  let D := Quaternion.Polynomial.Expr.var 3
  let E := Quaternion.Polynomial.Expr.var 4
  let F := Quaternion.Polynomial.Expr.var 5
  let G := Quaternion.Polynomial.Expr.var 6
  let H := Quaternion.Polynomial.Expr.var 7
  let I := Quaternion.Polynomial.Expr.var 8
  ((((A.add B).add (C.add D)).add ((E.add F).add (G.add H))).add I).sound
    ((A.add (B.add C)).add ((D.add (E.add F)).add (G.add (H.add I))))
    (.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g
      (.cons h (.cons i .nil))))))))) rfl

private theorem blocks_trace (p q : PythSpinor) :
    Eq ((((blockX p).dot (blockX q)).add ((blockY p).dot (blockY q))).add
      ((tail p).mul (tail q))) (crossTrace p.num q.num) :=
  regroup_nine
    ((column1 p).num.x.mul (column1 q).num.x)
    ((column1 p).num.y.mul (column1 q).num.y)
    ((column1 p).num.z.mul (column1 q).num.z)
    ((column2 p).num.x.mul (column2 q).num.x)
    ((column2 p).num.y.mul (column2 q).num.y)
    ((column2 p).num.z.mul (column2 q).num.z)
    ((column3 p).num.x.mul (column3 q).num.x)
    ((column3 p).num.y.mul (column3 q).num.y)
    ((column3 p).num.z.mul (column3 q).num.z)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem assemble_blocks (h k r t x y : Int) :
    Eq (((h.mul r).add (k.mul t)).add ((k.mul x).add (k.mul y)))
      ((h.mul r).add (k.mul ((x.add y).add t))) :=
  let H := Quaternion.Polynomial.Expr.var 0
  let K := Quaternion.Polynomial.Expr.var 1
  let R := Quaternion.Polynomial.Expr.var 2
  let T := Quaternion.Polynomial.Expr.var 3
  let X := Quaternion.Polynomial.Expr.var 4
  let Y := Quaternion.Polynomial.Expr.var 5
  (((H.mul R).add (K.mul T)).add ((K.mul X).add (K.mul Y))).sound
    ((H.mul R).add (K.mul ((X.add Y).add T)))
    (.cons h (.cons k (.cons r (.cons t (.cons x (.cons y .nil)))))) rfl

private theorem raw_numerator (p q : PythSpinor) :
    Eq (((affineTail p).dot3 (affineTail q)).add
      (((multiplier.mul (blockX p)).dot (multiplier.mul (blockX q))).add
        ((multiplier.mul (blockY p)).dot (multiplier.mul (blockY q)))))
      (((Int.ofNat 1978).mul (Int.ofNat ((rotationDen p).mul (rotationDen q)))).add
        ((Int.ofNat 46).mul (crossTrace p.num q.num))) :=
  -- The multiplier is a raw integer quaternion; dot_mul_left needs no unit certificate.
  have x := (Quaternion.dot_mul_left multiplier (blockX p) (blockX q)).trans
    (congrArg (fun a : Int => a.mul ((blockX p).dot (blockX q))) multiplier_dot)
  have y := (Quaternion.dot_mul_left multiplier (blockY p) (blockY q)).trans
    (congrArg (fun a : Int => a.mul ((blockY p).dot (blockY q))) multiplier_dot)
  (Eq.map₂ Int.add
    (affine_tail_dot (Int.ofNat (rotationDen p)) (Int.ofNat (rotationDen q))
      (tail p) (tail q)) (Eq.map₂ Int.add x y)).trans
    ((assemble_blocks (Int.ofNat 1978) (Int.ofNat 46)
      (Int.ofNat ((rotationDen p).mul (rotationDen q))) ((tail p).mul (tail q))
      ((blockX p).dot (blockX q)) ((blockY p).dot (blockY q))).trans
      (congrArg (fun t : Int =>
        ((Int.ofNat 1978).mul (Int.ofNat ((rotationDen p).mul (rotationDen q)))).add
          ((Int.ofNat 46).mul t)) (blocks_trace p q)))

private theorem feature_product_den (p q : PythSpinor) :
    Eq ((featureDenPred p).succ.mul (featureDenPred q).succ)
      (((46 : Nat).mul ((rotationDen p).mul (rotationDen q))).mul 46) :=
  (Eq.map₂ Nat.mul (feature_den p) (feature_den q)).trans
    ((Nat.mul_mul_mul_comm 46 (rotationDen p) 46 (rotationDen q)).trans
      (Nat.mul_right_comm 46 46 ((rotationDen p).mul (rotationDen q))))

private theorem dot11_raw (p q : PythSpinor) :
    IntRatio.Equivalent (dot11 (feature11 p) (feature11 q)).toRatio
      (IntRatio.value
        (((Int.ofNat 1978).mul (Int.ofNat ((rotationDen p).mul (rotationDen q)))).add
          ((Int.ofNat 46).mul (crossTrace p.num q.num)))
        (((46 : Nat).mul ((rotationDen p).mul (rotationDen q))).mul 46)) :=
  let u := feature11 p
  let v := feature11 q
  let d := featureDenPred p
  let e := featureDenPred q
  let r := d.succ.mul e.succ
  let xp := multiplier.mul (blockX p)
  let xq := multiplier.mul (blockX q)
  let yp := multiplier.mul (blockY p)
  let yq := multiplier.mul (blockY q)
  have fold := fold_eleven (u.head.mul v.head)
    (u.pair12.u.mul v.pair12.u) (u.pair12.v.mul v.pair12.v)
    (u.pair34.u.mul v.pair34.u) (u.pair34.v.mul v.pair34.v)
    (u.pair56.u.mul v.pair56.u) (u.pair56.v.mul v.pair56.v)
    (u.pair78.u.mul v.pair78.u) (u.pair78.v.mul v.pair78.v)
    (u.pair910.u.mul v.pair910.u) (u.pair910.v.mul v.pair910.v)
  have blocks := (IntRatio.add_congr (raw4_toRatio xp xq d e)
    (raw4_toRatio yp yq d e)).trans
    (IntRatio.value_add_same (xp.dot xq) (yp.dot yq) r)
  have values := (IntRatio.add_congr (raw3_toRatio (affineTail p) (affineTail q) d e)
    blocks).trans
    (IntRatio.value_add_same ((affineTail p).dot3 (affineTail q))
      ((xp.dot xq).add (yp.dot yq)) r)
  fold.trans (values.trans
    (equivalent_of_eq (Eq.map₂ IntRatio.value (raw_numerator p q) (feature_product_den p q))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem nineteen_seventy_eight :
    Eq (Int.ofNat 1978) ((Int.ofNat 43).mul (Int.ofNat 46)) := rfl

private theorem cancel46_numerator (r t : Int) :
    Eq (((Int.ofNat 1978).mul r).add ((Int.ofNat 46).mul t))
      ((((Int.ofNat 43).mul r).add t).mul (Int.ofNat 46)) :=
  (Eq.map₂ Int.add
    ((congrArg (fun a : Int => a.mul r) nineteen_seventy_eight).trans
      (Int.mul_right_comm (Int.ofNat 43) (Int.ofNat 46) r))
    (Int.mul_comm (Int.ofNat 46) t)).trans
    (Int.add_mul ((Int.ofNat 43).mul r) t (Int.ofNat 46)).symm

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_numerator (r z : Int) :
    Eq (((Int.ofNat 43).mul r).add
      (((Int.ofNat 4).mul (Int.square z)).sub r))
      ((((Int.ofNat 21).mul r).add (Int.two.mul (Int.square z))).mul Int.two) :=
  let R := Quaternion.Polynomial.Expr.var 0
  let Z := Quaternion.Polynomial.Expr.var 1
  let unitExpr := Quaternion.Polynomial.Expr.one
  let two := unitExpr.double
  let four := two.double
  let twentyOne := (four.double.double.add four).add unitExpr
  let fortyThree := twentyOne.double.add unitExpr
  ((fortyThree.mul R).add ((four.mul Z.sq).sub R)).sound
    (((twentyOne.mul R).add (two.mul Z.sq)).mul two) (.cons r (.cons z .nil)) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem forty_six : Eq (46 : Nat) ((23 : Nat).mul 2) := rfl

private theorem denominator46 (r : Nat) : Eq ((46 : Nat).mul r) (((23 : Nat).mul r).mul 2) :=
  (congrArg (fun a : Nat => a.mul r) forty_six).trans (Nat.mul_right_comm 23 2 r)

private theorem dot11_value (p q : PythSpinor) :
    IntRatio.Equivalent (dot11 (feature11 p) (feature11 q)).toRatio
      (IntRatio.value
        (((Int.ofNat 21).mul (Int.ofNat ((rotationDen p).mul (rotationDen q)))).add
          (Int.two.mul (Int.square (p.num.dot q.num))))
        ((23 : Nat).mul ((rotationDen p).mul (rotationDen q)))) :=
  let r := (rotationDen p).mul (rotationDen q)
  let R := Int.ofNat r
  let z := p.num.dot q.num
  let t := crossTrace p.num q.num
  have first := (dot11_raw p q).trans
    ((equivalent_of_eq (congrArg
      (fun a : Int => IntRatio.value a (((46 : Nat).mul r).mul 46))
      (cancel46_numerator R t))).trans
      (IntRatio.value_scale_of_ne_zero (((Int.ofNat 43).mul R).add t)
        ((46 : Nat).mul r) 46 (Nat.succ_ne_zero 45)))
  have trace : Eq t (((Int.ofNat 4).mul (Int.square z)).sub R) :=
    (cleared_cross_trace p.num q.num).trans
      (congrArg (fun a : Int => ((Int.ofNat 4).mul (Int.square z)).sub a)
        (Eq.map₂ Int.mul (rotation_self_dot p) (rotation_self_dot q)))
  have numerator := (congrArg (fun a : Int => ((Int.ofNat 43).mul R).add a) trace).trans
    (projective_numerator R z)
  first.trans ((equivalent_of_eq (Eq.map₂ IntRatio.value numerator (denominator46 r))).trans
    (IntRatio.value_scale_of_ne_zero
      (((Int.ofNat 21).mul R).add (Int.two.mul (Int.square z)))
      ((23 : Nat).mul r) 2 (Nat.succ_ne_zero 1)))

private theorem integer_over (a : Int) (d : Nat) (hd : Not (Eq d Nat.zero)) :
    IntRatio.Equivalent (IntRatio.value (a.mul (Int.ofNat d)) d) (IntRatio.ofInt a) :=
  (equivalent_of_eq (congrArg (IntRatio.value (a.mul (Int.ofNat d)))
    (Nat.one_mul d).symm)).trans (IntRatio.value_scale_of_ne_zero a 1 d hd)

private theorem projective_affine_value (z : Int) (d : Nat) (hd : Not (Eq d Nat.zero)) :
    IntRatio.Equivalent
      ((IntRatio.fraction Int.one 22).mul
        ((IntRatio.ofInt (Int.ofNat 21)).add
          ((IntRatio.ofInt Int.two).mul (IntRatio.value z d))))
      (IntRatio.value (((Int.ofNat 21).mul (Int.ofNat d)).add (Int.two.mul z))
        ((23 : Nat).mul d)) :=
  have twice : Eq ((IntRatio.ofInt Int.two).mul (IntRatio.value z d))
      (IntRatio.value (Int.two.mul z) d) :=
    (IntRatio.value_mul Int.two z 1 d).trans
      (congrArg (IntRatio.value (Int.two.mul z)) (Nat.one_mul d))
  have sum := (IntRatio.add_congr ((integer_over (Int.ofNat 21) d hd).symm)
    (equivalent_of_eq twice)).trans
    (IntRatio.value_add_same ((Int.ofNat 21).mul (Int.ofNat d)) (Int.two.mul z) d)
  (IntRatio.mul_congr (IntRatio.equivalent_refl (IntRatio.fraction Int.one 22)) sum).trans
    (equivalent_of_eq ((IntRatio.value_mul Int.one
      (((Int.ofNat 21).mul (Int.ofNat d)).add (Int.two.mul z)) 23 d).trans
        (congrArg (fun a : Int => IntRatio.value a ((23 : Nat).mul d))
          (Int.one_mul _))))

/-- Exact correspondence with the existing projective spinor reading. -/
theorem dot11_feature_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (dot11 (feature11 p) (feature11 q)).toRatio
      ((IntRatio.fraction Int.one 22).mul
        ((IntRatio.ofInt (Int.ofNat 21)).add
          ((IntRatio.ofInt Int.two).mul (PythSpinor.kappa_proj p q)))) :=
  have den : Eq ((rotationDen p).mul (rotationDen q)) (p.num.normSq.mul q.num.normSq) :=
    Eq.map₂ Nat.mul (rotation_den p) (rotation_den q)
  (dot11_value p q).trans
    ((equivalent_of_eq (congrArg (fun d : Nat =>
      IntRatio.value (((Int.ofNat 21).mul (Int.ofNat d)).add
        (Int.two.mul (Int.square (p.num.dot q.num)))) ((23 : Nat).mul d)) den)).trans
      (projective_affine_value (Int.square (p.num.dot q.num))
        (p.num.normSq.mul q.num.normSq)
        (Ternion.nat_mul_ne_zero (Quaternion.normSq_ne_zero p.nonzero)
          (Quaternion.normSq_ne_zero q.nonzero))).symm)

/-- The ordinary eleven-coordinate dot realizes the established projective kernel. -/
theorem dot11_feature_projectiveCutoffTwoKernel (p q : PythSpinor) :
    (dot11 (feature11 p) (feature11 q)).Equivalent
      (RationalSpinorGram.projectiveCutoffTwoKernel p q) :=
  (dot11_feature_toRatio p q).trans (RationalSpinorGram.projectiveCutoffTwoKernel_toRatio p q).symm

/-- Every represented rational unit spinor has ordinary self-dot one. -/
theorem feature11_self (p : PythSpinor) :
    (dot11 (feature11 p) (feature11 p)).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans (dot11_feature_projectiveCutoffTwoKernel p p)
    (RationalSpinorGram.projectiveCutoffTwo_kernel_refl p)

private theorem scalar_ratio (a b : Int) (d e : Nat)
    (h : Eq ((Int.ofNat e.succ).mul a) ((Int.ofNat d.succ).mul b)) :
    (⟨a, d⟩ : FiniteRatio).Equivalent ⟨b, e⟩ :=
  (Int.mul_comm a (Int.ofNat e.succ)).trans
    (h.trans (Int.mul_comm (Int.ofNat d.succ) b))

private theorem vector_x {u v : RatVec3} (h : RatVec3.Equiv u v) :
    (⟨u.num.x, u.denPred⟩ : FiniteRatio).Equivalent ⟨v.num.x, v.denPred⟩ :=
  scalar_ratio _ _ _ _ (congrArg Vec3.x h)

private theorem vector_y {u v : RatVec3} (h : RatVec3.Equiv u v) :
    (⟨u.num.y, u.denPred⟩ : FiniteRatio).Equivalent ⟨v.num.y, v.denPred⟩ :=
  scalar_ratio _ _ _ _ (congrArg Vec3.y h)

private theorem vector_z {u v : RatVec3} (h : RatVec3.Equiv u v) :
    (⟨u.num.z, u.denPred⟩ : FiniteRatio).Equivalent ⟨v.num.z, v.denPred⟩ :=
  scalar_ratio _ _ _ _ (congrArg Vec3.z h)

private theorem ad_ray_coordinates {a b : Quaternion} (h : Ternion.RayEquiv a b)
    (v : RatVec3) :
    And ((⟨(Ad a v).num.x, (Ad a v).denPred⟩ : FiniteRatio).Equivalent
      ⟨(Ad b v).num.x, (Ad b v).denPred⟩)
      (And ((⟨(Ad a v).num.y, (Ad a v).denPred⟩ : FiniteRatio).Equivalent
        ⟨(Ad b v).num.y, (Ad b v).denPred⟩)
        ((⟨(Ad a v).num.z, (Ad a v).denPred⟩ : FiniteRatio).Equivalent
          ⟨(Ad b v).num.z, (Ad b v).denPred⟩)) :=
  h.right.right.elim (fun k witness => witness.elim (fun l scales =>
    have first := ad_scale a h.left k scales.left v
    have last := ad_scale b h.right.left l scales.right.left v
    have middle := congrArg (fun q : Quaternion => Ad q v) scales.right.right
    And.intro
      ((vector_x first).symm.trans
        ((equivalent_of_eq (congrArg (fun q : RatVec3 =>
          (⟨q.num.x, q.denPred⟩ : FiniteRatio).toRatio) middle)).trans (vector_x last)))
      (And.intro
        ((vector_y first).symm.trans
          ((equivalent_of_eq (congrArg (fun q : RatVec3 =>
            (⟨q.num.y, q.denPred⟩ : FiniteRatio).toRatio) middle)).trans (vector_y last)))
        ((vector_z first).symm.trans
          ((equivalent_of_eq (congrArg (fun q : RatVec3 =>
            (⟨q.num.z, q.denPred⟩ : FiniteRatio).toRatio) middle)).trans (vector_z last))))))

private theorem entry_scaled {a b : Int} {d e : Nat}
    (h : (⟨a, d⟩ : FiniteRatio).Equivalent ⟨b, e⟩) :
    Eq ((Int.ofNat e.succ).mul a) ((Int.ofNat d.succ).mul b) :=
  have cross : Eq (a.mul (Int.ofNat e.succ)) (b.mul (Int.ofNat d.succ)) := h
  (Int.mul_comm (Int.ofNat e.succ) a).trans
    (cross.trans (Int.mul_comm b (Int.ofNat d.succ)))

private theorem feature_coordinate (a b : Int) (d e : Nat)
    (h : Eq ((Int.ofNat e.succ).mul a) ((Int.ofNat d.succ).mul b)) :
    (⟨a, IntRatio.mulDenPred 45 d⟩ : FiniteRatio).Equivalent
      ⟨b, IntRatio.mulDenPred 45 e⟩ :=
  have cross : Eq (a.mul (Int.ofNat e.succ)) (b.mul (Int.ofNat d.succ)) :=
    (Int.mul_comm a (Int.ofNat e.succ)).trans
      (h.trans (Int.mul_comm (Int.ofNat d.succ) b))
  (congrArg a.mul (IntRatio.denominator_mul 45 e)).trans
    ((Int.mul_left_comm a (Int.ofNat 46) (Int.ofNat e.succ)).trans
      ((congrArg (Int.ofNat 46).mul cross).trans
        ((Int.mul_left_comm b (Int.ofNat 46) (Int.ofNat d.succ)).symm.trans
          (congrArg b.mul (IntRatio.denominator_mul 45 d)).symm)))

private theorem affine_scaled (D E t s c v : Int) (h : Eq (E.mul t) (D.mul s)) :
    Eq (E.mul ((D.mul c).add (t.mul v))) (D.mul ((E.mul c).add (s.mul v))) :=
  (Int.mul_add E (D.mul c) (t.mul v)).trans
    ((Eq.map₂ Int.add (Int.mul_left_comm E D c)
      ((Int.mul_assoc E t v).symm.trans
        ((congrArg (fun a : Int => a.mul v) h).trans (Int.mul_assoc D s v)))).trans
      (Int.mul_add D (E.mul c) (s.mul v)).symm)

/-- Actual projective rays, with either sign of their nonzero scales, preserve every coordinate. -/
theorem feature11_respects_ray {p q : PythSpinor} (h : Ternion.RayEquiv p.num q.num) :
    (feature11 p).Equivalent (feature11 q) :=
  let D := Int.ofNat (rotationDen p)
  let E := Int.ofNat (rotationDen q)
  let d := (column1 p).denPred
  let e := (column1 q).denPred
  have c1 := ad_ray_coordinates h (RatVec3.ofInt basis1)
  have c2 := ad_ray_coordinates h (RatVec3.ofInt basis2)
  have c3 := ad_ray_coordinates h (RatVec3.ofInt basis3)
  have sx : Eq (Quaternion.scale E (blockX p)) (Quaternion.scale D (blockX q)) :=
    Quaternion.ext (entry_scaled c1.left) (entry_scaled c1.right.left)
      (entry_scaled c1.right.right) (entry_scaled c2.left)
  have sy : Eq (Quaternion.scale E (blockY p)) (Quaternion.scale D (blockY q)) :=
    Quaternion.ext (entry_scaled c2.right.left) (entry_scaled c2.right.right)
      (entry_scaled c3.left) (entry_scaled c3.right.left)
  have ax : Eq (Quaternion.scale E (multiplier.mul (blockX p)))
      (Quaternion.scale D (multiplier.mul (blockX q))) :=
    (Quaternion.scale_mul_right E multiplier (blockX p)).symm.trans
      ((congrArg multiplier.mul sx).trans (Quaternion.scale_mul_right D multiplier (blockX q)))
  have ay : Eq (Quaternion.scale E (multiplier.mul (blockY p)))
      (Quaternion.scale D (multiplier.mul (blockY q))) :=
    (Quaternion.scale_mul_right E multiplier (blockY p)).symm.trans
      ((congrArg multiplier.mul sy).trans (Quaternion.scale_mul_right D multiplier (blockY q)))
  have st : Eq (E.mul (tail p)) (D.mul (tail q)) := entry_scaled c3.right.right
  And.intro
    (feature_coordinate _ _ d e (affine_scaled D E (tail p) (tail q) (Int.ofNat 4) (Int.ofNat 6) st))
    (And.intro
      (feature_coordinate _ _ d e
        (affine_scaled D E (tail p) (tail q) (Int.ofNat 21).neg (Int.ofNat 3) st))
      (And.intro
        (feature_coordinate _ _ d e (affine_scaled D E (tail p) (tail q) (Int.ofNat 39) Int.one st))
        (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.w ax))
          (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.x ax))
            (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.y ax))
              (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.z ax))
                (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.w ay))
                  (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.x ay))
                    (And.intro (feature_coordinate _ _ d e (congrArg Quaternion.y ay))
                      (feature_coordinate _ _ d e (congrArg Quaternion.z ay)))))))))))

/-- Signed homogeneous equality gives the concrete ray witnesses radius(q), radius(p). -/
theorem feature11_respects_equivalent {p q : PythSpinor} (h : p.Equivalent q) :
    (feature11 p).Equivalent (feature11 q) :=
  feature11_respects_ray
    (Ternion.RayEquiv.intro p.nonzero q.nonzero (Int.ofNat q.radius) (Int.ofNat p.radius)
      (Int.ofNat_succ_ne_zero q.radiusPred) (Int.ofNat_succ_ne_zero p.radiusPred) h)

/-- The actual antipodal spinor action preserves every projective feature coordinate. -/
theorem feature11_antipode (p : PythSpinor) :
    (feature11 (PythSpinor.antipode.mul p)).Equivalent (feature11 p) :=
  feature11_respects_ray
    (Ternion.RayEquiv.intro (PythSpinor.antipode.mul p).nonzero p.nonzero
      Int.one Int.one.neg (Int.ofNat_succ_ne_zero Nat.zero) (Int.negSucc_ne_zero Nat.zero)
      ((Quaternion.scale_one (PythSpinor.antipode.mul p).num).trans
        (Quaternion.scalar_mul Int.one.neg p.num)))

/-- All finite signed weights consume the established projective moment certificate. -/
theorem feature_energy_moments (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => dot11 (feature11 (p i)) (feature11 (p j))) n).Equivalent
        (RationalSpinorGram.projectiveCutoffTwoMomentCertificate p w n) :=
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w _ _
      (fun i j => dot11_feature_projectiveCutoffTwoKernel (p i) (p j)) n)
    (RationalSpinorGram.projectiveCutoffTwo_energy_moments p w n)

/-- Nonnegative ordinary Gram energy, including empty families and repeated samples. -/
theorem feature_energy_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le
      (RationalFiniteGramEnergy.energy w
        (fun i j => dot11 (feature11 (p i)) (feature11 (p j))) n) :=
  have total := RationalFiniteGramEnergy.energy_congr w _ _
    (fun i j => dot11_feature_projectiveCutoffTwoKernel (p i) (p j)) n
  (IntRatio.le_congr (IntRatio.equivalent_refl FiniteRatio.zero.toRatio) total).mpr
    (RationalSpinorGram.projectiveCutoffTwo_energy_nonnegative p w n)

end Omega.LagrangeSchur.RationalProjectiveSpinorFeatureEleven
