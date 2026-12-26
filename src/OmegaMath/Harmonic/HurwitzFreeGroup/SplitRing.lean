/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Harmonic.HurwitzFreeGroup

/-!
Omega original.

Reduction modulo five identifies integer quaternions, up to multiples of five,
with two by two matrices over the five residues. Sums, products, one, norm,
trace and conjugation correspond on the two sides, and an explicit preimage
inverts the map.
-/

noncomputable section

@[expose] public section

namespace Omega.Hurwitz

namespace Residue

/-- The representative of a residue among 0, 1, 2, 3 and 4. -/
def toInt (r : Residue) : Int := Int.ofNat r.toNat

theorem ofInt_toInt (r : Residue) : Eq (ofInt r.toInt) r :=
  Residue.rec rfl rfl rfl rfl rfl r

theorem add_neg_self (r : Residue) : Eq (r.add r.neg) .zero :=
  Residue.rec rfl rfl rfl rfl rfl r

end Residue

namespace Matrix5

def zero : Matrix5 := ⟨.zero, .zero, .zero, .zero⟩

def add (A B : Matrix5) : Matrix5 :=
  ⟨A.a.add B.a, A.b.add B.b, A.c.add B.c, A.d.add B.d⟩

def neg (A : Matrix5) : Matrix5 := ⟨A.a.neg, A.b.neg, A.c.neg, A.d.neg⟩

def trace (A : Matrix5) : Residue := A.a.add A.d

def det (A : Matrix5) : Residue := (A.a.mul A.d).add (A.b.mul A.c).neg

/-- The adjugate exchanges the diagonal entries and negates the other two. -/
def adj (A : Matrix5) : Matrix5 := ⟨A.d, A.b.neg, A.c.neg, A.a⟩

theorem ext {A B : Matrix5} (ha : Eq A.a B.a) (hb : Eq A.b B.b)
    (hc : Eq A.c B.c) (hd : Eq A.d B.d) : Eq A B :=
  (Eq.map₂ (fun a b => Matrix5.mk a b A.c A.d) ha hb).trans
    (Eq.map₂ (Matrix5.mk B.a B.b) hc hd)

end Matrix5

namespace FreeGroup

open Quaternion.Polynomial (Expr Values)

/-- Two integer quaternions that differ by five times an integer quaternion. -/
def CongruentModFive (p q : Quaternion) : Prop :=
  Exists fun k : Quaternion => Eq p (q.add (Quaternion.scale (Int.ofNat five) k))

/-- The integer quaternion with a prescribed split matrix modulo five, using that
three inverts two and that four is minus one. -/
def splitPreimage (A : Matrix5) : Quaternion :=
  let three := Int.two.add Int.one
  let a := A.a.toInt
  let b := A.b.toInt
  let c := A.c.toInt
  let d := A.d.toInt
  ⟨three.mul (a.add d), d.sub a, three.mul (b.sub c), (b.add c).neg⟩

/-- Reduction modulo five sends one to the identity matrix. -/
theorem quaternionSplit5_one : Eq (quaternionSplit5 Quaternion.one) matrixOne := rfl

/-- Reduction modulo five sends zero to the zero matrix. -/
theorem quaternionSplit5_zero : Eq (quaternionSplit5 Quaternion.zero) Matrix5.zero := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem split_add_entries (a b c d : Int) :
    And (Eq ((a.add c).add (Int.two.mul (b.add d)))
        ((a.add (Int.two.mul b)).add (c.add (Int.two.mul d))))
      (Eq ((a.add c).sub (Int.two.mul (b.add d)))
        ((a.sub (Int.two.mul b)).add (c.sub (Int.two.mul d)))) :=
  let values := Values.cons a (.cons b (.cons c (.cons d .nil)))
  let A := Expr.var Nat.zero
  let B := Expr.var Nat.zero.succ
  let C := Expr.var Nat.zero.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ
  let two := Expr.one.add .one
  And.intro
    (((A.add C).add (two.mul (B.add D))).sound
      ((A.add (two.mul B)).add (C.add (two.mul D))) values rfl)
    (((A.add C).sub (two.mul (B.add D))).sound
      ((A.sub (two.mul B)).add (C.sub (two.mul D))) values rfl)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem split_add_lower (a b c d : Int) :
    Eq ((Int.two.mul (a.add c)).sub (b.add d))
      (((Int.two.mul a).sub b).add ((Int.two.mul c).sub d)) :=
  let values := Values.cons a (.cons b (.cons c (.cons d .nil)))
  let A := Expr.var Nat.zero
  let B := Expr.var Nat.zero.succ
  let C := Expr.var Nat.zero.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ
  let two := Expr.one.add .one
  ((two.mul (A.add C)).sub (B.add D)).sound
    (((two.mul A).sub B).add ((two.mul C).sub D)) values rfl

/-- Reduction modulo five is additive. -/
theorem quaternionSplit5_add (p q : Quaternion) :
    Eq (quaternionSplit5 (p.add q)) ((quaternionSplit5 p).add (quaternionSplit5 q)) :=
  let entry := fun {s a b : Int} (h : Eq s (a.add b)) =>
    (congrArg Residue.ofInt h).trans (Residue.ofInt_add a b)
  Matrix5.ext (entry (split_add_entries p.w p.x q.w q.x).left)
    (entry (split_add_entries p.y p.z q.y q.z).left)
    (entry (split_add_lower p.z p.y q.z q.y))
    (entry (split_add_entries p.w p.x q.w q.x).right)

/-- The trace of the split matrix is twice the scalar coordinate. -/
theorem quaternionSplit5_trace (q : Quaternion) :
    Eq (quaternionSplit5 q).trace (Residue.ofInt (Int.two.mul q.w)) :=
  let t := Int.two.mul q.x
  have twice : Eq (q.w.add q.w) (Int.two.mul q.w) :=
    ((Int.mul_comm Int.two q.w).trans
      ((congrArg q.w.mul (rfl : Eq Int.two (Int.one.add Int.one))).trans
        ((Int.mul_add q.w Int.one Int.one).trans
          (Eq.map₂ Int.add (Int.mul_one q.w) (Int.mul_one q.w))))).symm
  (Residue.ofInt_add (q.w.add t) (q.w.sub t)).symm.trans
    (congrArg Residue.ofInt ((Int.add_add_add_comm q.w t q.w t.neg).trans
      ((congrArg (q.w.add q.w).add (Int.add_right_neg t)).trans
        ((Int.add_zero (q.w.add q.w)).trans twice))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem split_det_defect (q : Quaternion) :
    let x := Int.two.mul q.x
    let z := Int.two.mul q.z
    Eq (((q.w.add x).mul (q.w.sub x)).add ((q.y.add z).mul (z.sub q.y)).neg)
      ((q.dot q).add ((Int.ofNat five).mul ((q.x.mul q.x).add (q.z.mul q.z)).neg)) :=
  let values := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  let Q := Quaternion.Polynomial.Coordinates.variables Nat.zero
  let two := Expr.one.add .one
  let fiveExpr := (two.mul two).add .one
  let x := two.mul Q.x
  let z := two.mul Q.z
  (((Q.w.add x).mul (Q.w.sub x)).add ((Q.y.add z).mul (z.sub Q.y)).neg).sound
    ((Q.dot Q).add (fiveExpr.mul ((Q.x.mul Q.x).add (Q.z.mul Q.z)).neg)) values rfl

private theorem ofInt_add_five (a k : Int) :
    Eq (Residue.ofInt (a.add ((Int.ofNat five).mul k))) (Residue.ofInt a) :=
  (Residue.ofInt_add a ((Int.ofNat five).mul k)).trans
    (congrArg (Residue.ofInt a).add (residue_five_mul k))

/-- The determinant of the split matrix is the squared norm. -/
theorem quaternionSplit5_det (q : Quaternion) :
    Eq (quaternionSplit5 q).det (Residue.ofInt (Int.ofNat q.normSq)) :=
  let A := split (coordinates q)
  let ad := A.a.mul A.d
  let bc := A.b.mul A.c
  have residues : Eq (Residue.ofInt (ad.add bc.neg)) (quaternionSplit5 q).det :=
    (Residue.ofInt_add ad bc.neg).trans
      (Eq.map₂ Residue.add (Residue.ofInt_mul A.a A.d)
        ((Residue.ofInt_neg bc).trans (congrArg Residue.neg (Residue.ofInt_mul A.b A.c))))
  residues.symm.trans ((congrArg Residue.ofInt (split_det_defect q)).trans
    ((ofInt_add_five (q.dot q) ((q.x.mul q.x).add (q.z.mul q.z)).neg).trans
      (congrArg Residue.ofInt q.normSq_cast.symm)))

/-- Quaternion conjugation becomes the adjugate. -/
theorem quaternionSplit5_conj (q : Quaternion) :
    Eq (quaternionSplit5 q.conj) (quaternionSplit5 q).adj :=
  let x := Int.two.mul q.x
  let z := Int.two.mul q.z
  have hx : Eq (Int.two.mul q.x.neg) x.neg := Int.mul_neg Int.two q.x
  have hz : Eq (Int.two.mul q.z.neg) z.neg := Int.mul_neg Int.two q.z
  Matrix5.ext (congrArg (fun t => Residue.ofInt (q.w.add t)) hx)
    ((congrArg Residue.ofInt ((congrArg q.y.neg.add hz).trans Int.neg_add.symm)).trans
      (Residue.ofInt_neg (q.y.add z)))
    ((congrArg Residue.ofInt ((congrArg (fun t : Int => t.add q.y.neg.neg) hz).trans
      Int.neg_add.symm)).trans (Residue.ofInt_neg (z.sub q.y)))
    (congrArg Residue.ofInt ((congrArg (fun t : Int => q.w.add t.neg) hx).trans
      (congrArg q.w.add (Int.neg_neg x))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Every matrix over the residues is the split matrix of its explicit preimage. -/
theorem quaternionSplit5_preimage (A : Matrix5) : Eq (quaternionSplit5 (splitPreimage A)) A :=
  let values := Values.cons A.a.toInt (.cons A.b.toInt (.cons A.c.toInt (.cons A.d.toInt .nil)))
  let a := Expr.var Nat.zero
  let b := Expr.var Nat.zero.succ
  let c := Expr.var Nat.zero.succ.succ
  let d := Expr.var Nat.zero.succ.succ.succ
  let two := Expr.one.add .one
  let three := two.add .one
  let fiveExpr := (two.mul two).add .one
  let w := three.mul (a.add d)
  let x := two.mul (d.sub a)
  let y := three.mul (b.sub c)
  let z := two.mul (b.add c).neg
  let entry := fun {s : Int} (r : Residue) (k : Int)
      (h : Eq s (r.toInt.add ((Int.ofNat five).mul k))) =>
    (congrArg Residue.ofInt h).trans ((ofInt_add_five r.toInt k).trans (Residue.ofInt_toInt r))
  Matrix5.ext
    (entry A.a A.d.toInt ((w.add x).sound (a.add (fiveExpr.mul d)) values rfl))
    (entry A.b A.c.toInt.neg ((y.add z).sound (b.add (fiveExpr.mul c.neg)) values rfl))
    (entry A.c A.b.toInt.neg ((z.sub y).sound (c.add (fiveExpr.mul b.neg)) values rfl))
    (entry A.d A.a.toInt ((w.sub x).sound (d.add (fiveExpr.mul a)) values rfl))

private theorem residue_representative (z : Int) :
    Exists fun k : Int => Eq z (((Int.ofNat five).mul k).add (Residue.ofInt z).toInt) :=
  let f := Int.ofNat five
  let P := fun (z : Int) (r : Residue) => Exists fun k : Int => Eq z ((f.mul k).add r.toInt)
  let up := fun {z : Int} (r : Residue) (h : P z r) =>
    (h.elim fun k e =>
      let step := (congrArg (fun s : Int => s.add Int.one) e).trans
        (Int.add_assoc (f.mul k) r.toInt Int.one)
      (Residue.rec
        (motive := fun r => Eq (z.add Int.one) ((f.mul k).add (r.toInt.add Int.one)) →
          P (z.add Int.one) r.next)
        (fun h => Exists.intro k h) (fun h => Exists.intro k h) (fun h => Exists.intro k h)
        (fun h => Exists.intro k h)
        (fun h => Exists.intro (k.add Int.one) (h.trans
          (((Int.mul_add f k Int.one).trans
            (congrArg (f.mul k).add (Int.mul_one f))).symm.trans (Int.add_zero _).symm))) r) step :
      P (z.add Int.one) r.next)
  let down := fun {z : Int} (r : Residue) (h : P z r) =>
    (h.elim fun k e =>
      let step := (congrArg (fun s : Int => s.add Int.one.neg) e).trans
        (Int.add_assoc (f.mul k) r.toInt Int.one.neg)
      (Residue.rec
        (motive := fun r => Eq (z.add Int.one.neg) ((f.mul k).add (r.toInt.add Int.one.neg)) →
          P (z.add Int.one.neg) r.prev)
        (fun h =>
          let four := Residue.four.toInt
          let l := k.add Int.one.neg
          have back : Eq ((f.mul l).add four) ((f.mul k).add Int.one.neg) :=
            (congrArg (fun s : Int => s.add four) ((Int.mul_add f k Int.one.neg).trans
              (congrArg (f.mul k).add (Int.mul_neg f Int.one)))).trans
              ((Int.add_assoc (f.mul k) (f.mul Int.one).neg four).trans
                (congrArg (f.mul k).add rfl))
          Exists.intro l (h.trans back.symm))
        (fun h => Exists.intro k h) (fun h => Exists.intro k h) (fun h => Exists.intro k h)
        (fun h => Exists.intro k h) r) step :
      P (z.add Int.one.neg) r.prev)
  Int.rec (motive := fun z => P z (Residue.ofInt z))
    (Nat.rec (motive := fun n => P (Int.ofNat n) (Residue.ofInt (Int.ofNat n)))
      (Exists.intro Int.zero (((congrArg (fun s : Int => s.add Int.zero)
        (Int.mul_zero f)).trans (Int.add_zero Int.zero)).symm))
      (fun _ ih => up _ ih))
    (Nat.rec (motive := fun n => P (Int.negSucc n) (Residue.ofInt (Int.negSucc n)))
      (Exists.intro Int.one.neg rfl)
      (fun _ ih => down _ ih)) z

/-- Two integers with the same residue differ by a multiple of five. -/
theorem sub_eq_five_mul_of_ofInt_eq {a b : Int} (h : Eq (Residue.ofInt a) (Residue.ofInt b)) :
    Exists fun k : Int => Eq (a.sub b) ((Int.ofNat five).mul k) :=
  have zero : Eq (Residue.ofInt (a.sub b)) .zero :=
    (Residue.ofInt_add a b.neg).trans
      ((Eq.map₂ Residue.add h (Residue.ofInt_neg b)).trans (Residue.add_neg_self _))
  (residue_representative (a.sub b)).elim fun k e =>
    Exists.intro k (e.trans ((congrArg (fun r : Residue =>
      ((Int.ofNat five).mul k).add r.toInt) zero).trans (Int.add_zero _)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem solve_pair (s t s' t' a d : Int)
    (hs : Eq ((s.add (Int.two.mul t)).sub (s'.add (Int.two.mul t'))) ((Int.ofNat five).mul a))
    (hd : Eq ((s.sub (Int.two.mul t)).sub (s'.sub (Int.two.mul t'))) ((Int.ofNat five).mul d)) :
    And (Exists fun k : Int => Eq s (s'.add ((Int.ofNat five).mul k)))
      (Exists fun k : Int => Eq t (t'.add ((Int.ofNat five).mul k))) :=
  let f := Int.ofNat five
  let three := Int.two.add Int.one
  let values := Values.cons s (.cons t (.cons s' (.cons t' (.cons a (.cons d .nil)))))
  let S := Expr.var Nat.zero
  let T := Expr.var Nat.zero.succ
  let S' := Expr.var Nat.zero.succ.succ
  let T' := Expr.var Nat.zero.succ.succ.succ
  let A := Expr.var Nat.zero.succ.succ.succ.succ
  let D := Expr.var Nat.zero.succ.succ.succ.succ.succ
  let two := Expr.one.add .one
  let threeE := two.add .one
  let fiveE := (two.mul two).add .one
  let E := (S.add (two.mul T)).sub (S'.add (two.mul T'))
  let F := (S.sub (two.mul T)).sub (S'.sub (two.mul T'))
  And.intro
    (Exists.intro ((three.mul (a.add d)).sub (s.sub s'))
      ((S.sound (S'.add ((threeE.mul (E.add F)).sub (fiveE.mul (S.sub S')))) values rfl).trans
        ((Eq.map₂ (fun e g : Int =>
            s'.add ((three.mul (e.add g)).sub (f.mul (s.sub s')))) hs hd).trans
          ((S'.add ((threeE.mul ((fiveE.mul A).add (fiveE.mul D))).sub
            (fiveE.mul (S.sub S')))).sound
            (S'.add (fiveE.mul ((threeE.mul (A.add D)).sub (S.sub S')))) values rfl))))
    (Exists.intro ((t.sub t').sub (a.sub d))
      ((T.sound (T'.add ((fiveE.mul (T.sub T')).sub (E.sub F))) values rfl).trans
        ((Eq.map₂ (fun e g : Int =>
            t'.add ((f.mul (t.sub t')).sub (e.sub g))) hs hd).trans
          ((T'.add ((fiveE.mul (T.sub T')).sub ((fiveE.mul A).sub (fiveE.mul D)))).sound
            (T'.add (fiveE.mul ((T.sub T').sub (A.sub D)))) values rfl))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem lower_neg (y z y' z' : Int) :
    Eq ((y.sub (Int.two.mul z)).sub (y'.sub (Int.two.mul z')))
      (((Int.two.mul z).sub y).sub ((Int.two.mul z').sub y')).neg :=
  let values := Values.cons y (.cons z (.cons y' (.cons z' .nil)))
  let Y := Expr.var Nat.zero
  let Z := Expr.var Nat.zero.succ
  let Y' := Expr.var Nat.zero.succ.succ
  let Z' := Expr.var Nat.zero.succ.succ.succ
  let two := Expr.one.add .one
  ((Y.sub (two.mul Z)).sub (Y'.sub (two.mul Z'))).sound
    (((two.mul Z).sub Y).sub ((two.mul Z').sub Y')).neg values rfl

/-- Two integer quaternions have the same split matrix exactly when they are
congruent modulo five. -/
theorem quaternionSplit5_eq_iff (p q : Quaternion) :
    Iff (Eq (quaternionSplit5 p) (quaternionSplit5 q)) (CongruentModFive p q) :=
  let f := Int.ofNat five
  Iff.intro
    (fun h =>
      (sub_eq_five_mul_of_ofInt_eq (congrArg Matrix5.a h)).elim fun a ha =>
      (sub_eq_five_mul_of_ofInt_eq (congrArg Matrix5.b h)).elim fun b hb =>
      (sub_eq_five_mul_of_ofInt_eq (congrArg Matrix5.c h)).elim fun c hc =>
      (sub_eq_five_mul_of_ofInt_eq (congrArg Matrix5.d h)).elim fun d hd =>
        have wx := solve_pair p.w p.x q.w q.x a d ha hd
        have yz := solve_pair p.y p.z q.y q.z b c.neg hb
          ((lower_neg p.y p.z q.y q.z).trans
            ((congrArg Int.neg hc).trans (Int.mul_neg f c).symm))
        wx.left.elim fun k hk => wx.right.elim fun l hl =>
          yz.left.elim fun m hm => yz.right.elim fun n hn =>
            Exists.intro ⟨k, l, m, n⟩ (Quaternion.ext hk hl hm hn))
    (fun h => h.elim fun k e =>
      have scaled : Eq (quaternionSplit5 (Quaternion.scale f k)) Matrix5.zero :=
        (congrArg quaternionSplit5 (Quaternion.scalar_mul f k)).symm.trans
          ((quaternionSplit5_mul (Quaternion.scalar f) k).trans
            (let sum := fun a b : Residue =>
              Eq.map₂ Residue.add (Residue.zero_mul a) (Residue.zero_mul b)
            let K := quaternionSplit5 k
            (congrArg (fun A : Matrix5 => A.mul K)
              (rfl : Eq (quaternionSplit5 (Quaternion.scalar f)) Matrix5.zero)).trans
              (Matrix5.ext (sum K.a K.c) (sum K.b K.d) (sum K.a K.c) (sum K.b K.d))))
      (congrArg quaternionSplit5 e).trans ((quaternionSplit5_add q (Quaternion.scale f k)).trans
        (congrArg (quaternionSplit5 q).add scaled)))

/-- The kernel consists of the quaternions whose four coordinates are multiples of five. -/
theorem quaternionSplit5_eq_zero_iff (q : Quaternion) :
    Iff (Eq (quaternionSplit5 q) Matrix5.zero) (AllDivisibleByFive q) :=
  let f := Int.ofNat five
  have fibre := quaternionSplit5_eq_iff q Quaternion.zero
  Iff.intro
    (fun h => (fibre.mp h).elim fun k e =>
      let coordinate := fun {a : Int} (b : Int) (h : Eq a (Int.zero.add (f.mul b))) =>
        h.trans (Int.zero_add (f.mul b))
      Exists.intro k.w (Exists.intro k.x (Exists.intro k.y (Exists.intro k.z
        (And.intro (coordinate k.w (congrArg Quaternion.w e))
          (And.intro (coordinate k.x (congrArg Quaternion.x e))
            (And.intro (coordinate k.y (congrArg Quaternion.y e))
              (coordinate k.z (congrArg Quaternion.z e)))))))))
    (fun h => h.elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h =>
      let coordinate := fun {a : Int} (b : Int) (h : Eq a (f.mul b)) =>
        h.trans (Int.zero_add (f.mul b)).symm
      fibre.mpr (Exists.intro ⟨a, b, c, d⟩ (Quaternion.ext (coordinate a h.left)
        (coordinate b h.right.left) (coordinate c h.right.right.left)
        (coordinate d h.right.right.right))))

/-- The explicit preimage of the split matrix recovers a quaternion modulo five. -/
theorem splitPreimage_quaternionSplit5 (q : Quaternion) :
    CongruentModFive (splitPreimage (quaternionSplit5 q)) q :=
  (quaternionSplit5_eq_iff (splitPreimage (quaternionSplit5 q)) q).mp
    (quaternionSplit5_preimage (quaternionSplit5 q))

end FreeGroup
end Omega.Hurwitz
