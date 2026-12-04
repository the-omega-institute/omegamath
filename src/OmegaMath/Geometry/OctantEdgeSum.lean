/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
public import OmegaMath.Geometry.Cayley3D.Matrix
public import OmegaMath.Data.SnocList

/-!
Omega original.

Mirror symmetry of ordered edge-sum subdivisions of a three-column integer frame.
An address is read from the root outwards, multiplying the successive child
matrices on the right.
-/

noncomputable section

@[expose] public section

namespace Omega.Geometry.OctantEdgeSum

/-- Each digit gives the row and column bits of one subdivision level. -/
abbrev Digit := Prod Bool Bool

def swapDigit (d : Digit) : Digit := ⟨d.2, d.1⟩

/-- Four-way selection in binary order, shared by the matrices and their determinant factors. -/
def select {α : Sort u} (d : Digit) (v00 v01 v10 v11 : α) : α :=
  Bool.rec (motive := fun _ => α) (Bool.rec (motive := fun _ => α) v00 v01 d.2)
    (Bool.rec (motive := fun _ => α) v10 v11 d.2) d.1

private theorem digitCases {P : Digit → Prop}
    (h00 : P ⟨Bool.false, Bool.false⟩) (h01 : P ⟨Bool.false, Bool.true⟩)
    (h10 : P ⟨Bool.true, Bool.false⟩) (h11 : P ⟨Bool.true, Bool.true⟩) (d : Digit) : P d :=
  Bool.rec (motive := fun a => (b : Bool) → P ⟨a,b⟩)
    (Bool.rec (motive := fun b => P ⟨Bool.false,b⟩) h00 h01)
    (Bool.rec (motive := fun b => P ⟨Bool.true,b⟩) h10 h11) d.1 d.2

/-- For parent columns (a,b,c), write u=a+b, v=b+c, w=c+a.
The children in binary order have columns (v,w,u), (a,u,w), (u,b,v), (w,v,c). -/
def child (d : Digit) : Mat3 :=
  let z := Int.zero
  let e := Int.one
  select d ⟨⟨z,e,e⟩, ⟨e,z,e⟩, ⟨e,e,z⟩⟩ ⟨⟨e,e,e⟩, ⟨z,e,z⟩, ⟨z,z,e⟩⟩
    ⟨⟨e,z,z⟩, ⟨e,e,e⟩, ⟨z,z,e⟩⟩ ⟨⟨e,z,z⟩, ⟨z,e,z⟩, ⟨e,e,e⟩⟩

/-- The four child determinants in binary order are two, one, one and one. -/
theorem child_det (d : Digit) : Eq (child d).det (select d Int.two Int.one Int.one Int.one) :=
  digitCases (P := fun k => Eq (child k).det (select k Int.two Int.one Int.one Int.one))
    rfl rfl rfl rfl d

def swapXY (v : Vec3) : Vec3 := ⟨v.y, v.x, v.z⟩

/-- Simultaneously permute the first two coordinates and the first two column labels. -/
def mirror (a : Mat3) : Mat3 := ⟨swapXY a.row2, swapXY a.row1, swapXY a.row3⟩

def axisSwap : Mat3 := ⟨⟨Int.zero,Int.one,Int.zero⟩,
  ⟨Int.one,Int.zero,Int.zero⟩, ⟨Int.zero,Int.zero,Int.one⟩⟩

private theorem dot_x (v : Vec3) :
    Eq (Vec3.dot3 ⟨Int.one,Int.zero,Int.zero⟩ v) v.x :=
  (Eq.map₂ Int.add (Int.one_mul _) ((Eq.map₂ Int.add (Int.zero_mul _) (Int.zero_mul _)).trans
    (Int.add_zero _))).trans (Int.add_zero _)

private theorem dot_y (v : Vec3) :
    Eq (Vec3.dot3 ⟨Int.zero,Int.one,Int.zero⟩ v) v.y :=
  (Eq.map₂ Int.add (Int.zero_mul _) ((Eq.map₂ Int.add (Int.one_mul _) (Int.zero_mul _)).trans
    (Int.add_zero _))).trans (Int.zero_add _)

private theorem dot_z (v : Vec3) :
    Eq (Vec3.dot3 ⟨Int.zero,Int.zero,Int.one⟩ v) v.z :=
  (Eq.map₂ Int.add (Int.zero_mul _) ((Eq.map₂ Int.add (Int.zero_mul _) (Int.one_mul _)).trans
    (Int.zero_add _))).trans (Int.zero_add _)

private theorem dot_comm (v w : Vec3) : Eq (v.dot3 w) (w.dot3 v) :=
  Eq.map₂ Int.add (Int.mul_comm _ _) (Eq.map₂ Int.add (Int.mul_comm _ _) (Int.mul_comm _ _))

theorem mirror_eq_conjugate (a : Mat3) : Eq (mirror a) ((axisSwap.mul a).mul axisSwap) :=
  let t := a.transpose
  have left : Eq (axisSwap.mul a) (Mat3.mk a.row2 a.row1 a.row3) :=
    Mat3.ext (Vec3.ext (dot_y t.row1) (dot_y t.row2) (dot_y t.row3))
      (Vec3.ext (dot_x t.row1) (dot_x t.row2) (dot_x t.row3))
      (Vec3.ext (dot_z t.row1) (dot_z t.row2) (dot_z t.row3))
  let row (v : Vec3) : Eq (Vec3.mk (v.dot3 axisSwap.transpose.row1)
      (v.dot3 axisSwap.transpose.row2) (v.dot3 axisSwap.transpose.row3)) (swapXY v) := Vec3.ext
    ((dot_comm v _).trans (dot_y v)) ((dot_comm v _).trans (dot_x v))
    ((dot_comm v _).trans (dot_z v))
  ((congrArg (fun m : Mat3 => m.mul axisSwap) left).trans
    (Mat3.ext (b := mirror a) (row a.row2) (row a.row1) (row a.row3))).symm

private theorem dot_swap (v w : Vec3) : Eq ((swapXY v).dot3 (swapXY w)) (v.dot3 w) :=
  (Int.add_assoc _ _ _).symm.trans
    ((congrArg (fun t : Int => t.add (v.z.mul w.z))
      (Int.add_comm (v.y.mul w.y) (v.x.mul w.x))).trans (Int.add_assoc _ _ _))

theorem mirror_mul (a b : Mat3) : Eq (mirror (a.mul b)) ((mirror a).mul (mirror b)) :=
  let t := b.transpose
  let row (v : Vec3) : Eq (Vec3.mk (v.dot3 t.row2) (v.dot3 t.row1) (v.dot3 t.row3))
      (Vec3.mk ((swapXY v).dot3 (swapXY t.row2)) ((swapXY v).dot3 (swapXY t.row1))
        ((swapXY v).dot3 (swapXY t.row3))) := Vec3.ext (dot_swap v t.row2).symm (dot_swap v t.row1).symm
    (dot_swap v t.row3).symm
  Mat3.ext (row a.row2) (row a.row1) (row a.row3)

theorem mirror_child (d : Digit) : Eq (mirror (child d)) (child (swapDigit d)) :=
  digitCases (P := fun k => Eq (mirror (child k)) (child (swapDigit k))) rfl rfl rfl rfl d

/-- Starting from the three unit axes, append each child on the right. -/
def frame : SnocList Digit → Mat3 :=
  SnocList.rec (motive := fun _ => Mat3) Mat3.one
    (fun _ last prior => prior.mul (child (last True.intro)))

theorem mirror_frame (word : SnocList Digit) :
    Eq (mirror (frame word)) (frame (word.map swapDigit)) :=
  SnocList.rec (motive := fun w => Eq (mirror (frame w)) (frame (w.map swapDigit))) rfl
    (fun _ last ih => (mirror_mul _ _).trans
      (Eq.map₂ Mat3.mul ih (mirror_child (last True.intro)))) word

theorem conjugate_frame (word : SnocList Digit) :
    Eq ((axisSwap.mul (frame word)).mul axisSwap) (frame (word.map swapDigit)) :=
  (mirror_eq_conjugate _).symm.trans (mirror_frame word)

/-- Sum over all four address digits, in binary order. -/
def sumDigits (f : Digit → Nat) : Nat :=
  ((f ⟨Bool.false, Bool.false⟩).add (f ⟨Bool.false, Bool.true⟩)).add
    ((f ⟨Bool.true, Bool.false⟩).add (f ⟨Bool.true, Bool.true⟩))

/-- A digit passes the mirror test exactly when its two bits agree. -/
def fixedDigit (d : Digit) : Bool :=
  select d Bool.true Bool.false Bool.false Bool.true

theorem fixedDigit_iff (d : Digit) : Iff (Eq (fixedDigit d) Bool.true) (Eq d (swapDigit d)) :=
  let same := Iff.intro (fun _ => rfl) (fun _ => rfl)
  let different := fun (h : Eq Bool.false Bool.true) => Eq.subst (motive := fun b => Bool.rec True False b) h True.intro
  digitCases (P := fun k => Iff (Eq (fixedDigit k) Bool.true) (Eq k (swapDigit k)))
    same
    (Iff.intro (fun h => (different h).elim) (fun h => (different (congrArg Prod.fst h)).elim))
    (Iff.intro (fun h => (different h).elim) (fun h => (different (congrArg Prod.snd h)).elim))
    (Iff.intro (fun _ => rfl) (fun _ => rfl)) d

/-- Among all 64 depth-three addresses, exactly eight equal their mirror. -/
theorem fixed_addresses_three :
    Eq (sumDigits (fun a => sumDigits (fun b => sumDigits (fun c =>
      Bool.rec Nat.zero Nat.one (((fixedDigit a).and (fixedDigit b)).and (fixedDigit c))))))
      ((Nat.one.add Nat.one).mul ((Nat.one.add Nat.one).mul (Nat.one.add Nat.one))) := rfl

end Omega.Geometry.OctantEdgeSum
