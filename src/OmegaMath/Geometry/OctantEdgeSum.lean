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

/-- For parent columns (a,b,c), write u=a+b, v=b+c, w=c+a.
The children in binary order have columns (v,w,u), (a,u,w), (u,b,v), (w,v,c). -/
def child (d : Digit) : Mat3 :=
  let z := Int.zero
  let e := Int.one
  match d.1, d.2 with
  | false, false => ⟨⟨z,e,e⟩, ⟨e,z,e⟩, ⟨e,e,z⟩⟩
  | false, true  => ⟨⟨e,e,e⟩, ⟨z,e,z⟩, ⟨z,z,e⟩⟩
  | true, false  => ⟨⟨e,z,z⟩, ⟨e,e,e⟩, ⟨z,z,e⟩⟩
  | true, true   => ⟨⟨e,z,z⟩, ⟨z,e,z⟩, ⟨e,e,e⟩⟩

/-- The central child doubles the determinant; the three corners have unit determinant. -/
theorem child_det (d : Digit) : (child d).det =
    (match d.1, d.2 with
     | false, false => Int.one.add Int.one
     | _, _ => Int.one) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> rfl

def swapXY (v : Vec3) : Vec3 := ⟨v.y, v.x, v.z⟩

/-- Simultaneously permute the first two coordinates and the first two column labels. -/
def mirror (a : Mat3) : Mat3 := ⟨swapXY a.row2, swapXY a.row1, swapXY a.row3⟩

def axisSwap : Mat3 := ⟨⟨Int.zero,Int.one,Int.zero⟩,
  ⟨Int.one,Int.zero,Int.zero⟩, ⟨Int.zero,Int.zero,Int.one⟩⟩

theorem mirror_eq_conjugate (a : Mat3) : mirror a = (axisSwap.mul a).mul axisSwap := by
  have om (x : Int) : Int.one.mul x = x := Int.one_mul x
  have mo (x : Int) : x.mul Int.one = x := Int.mul_one x
  have zm (x : Int) : Int.zero.mul x = Int.zero := Int.zero_mul x
  have mz (x : Int) : x.mul Int.zero = Int.zero := Int.mul_zero x
  have za (x : Int) : Int.zero.add x = x := Int.zero_add x
  have az (x : Int) : x.add Int.zero = x := Int.add_zero x
  simp only [mirror, swapXY, axisSwap, Mat3.mul, Mat3.transpose, Vec3.dot3,
    om, mo, zm, mz, za, az]

private theorem dot_swap (v w : Vec3) : (swapXY v).dot3 (swapXY w) = v.dot3 w :=
  (Int.add_assoc _ _ _).symm.trans
    ((congrArg (fun t : Int => t.add (v.z.mul w.z))
      (Int.add_comm (v.y.mul w.y) (v.x.mul w.x))).trans (Int.add_assoc _ _ _))

theorem mirror_mul (a b : Mat3) : mirror (a.mul b) = (mirror a).mul (mirror b) := by
  apply Mat3.ext <;> apply Vec3.ext <;> exact (dot_swap _ _).symm

theorem mirror_child (d : Digit) : mirror (child d) = child (swapDigit d) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> rfl

/-- Starting from the three unit axes, append each child on the right. -/
def frame : SnocList Digit → Mat3 :=
  SnocList.rec (motive := fun _ => Mat3) Mat3.one
    (fun _ last prior => prior.mul (child (last True.intro)))

theorem mirror_frame (word : SnocList Digit) :
    mirror (frame word) = frame (word.map swapDigit) :=
  SnocList.rec (motive := fun w => mirror (frame w) = frame (w.map swapDigit)) rfl
    (fun _ last ih => (mirror_mul _ _).trans
      (Eq.map₂ Mat3.mul ih (mirror_child (last True.intro)))) word

theorem conjugate_frame (word : SnocList Digit) :
    (axisSwap.mul (frame word)).mul axisSwap = frame (word.map swapDigit) :=
  (mirror_eq_conjugate _).symm.trans (mirror_frame word)

/-- Sum over all four address digits, in binary order. -/
def sumDigits (f : Digit → Nat) : Nat :=
  ((f ⟨false, false⟩).add (f ⟨false, true⟩)).add
    ((f ⟨true, false⟩).add (f ⟨true, true⟩))

/-- Among all 64 depth-three addresses, exactly eight equal their mirror. -/
theorem fixed_addresses_three :
    sumDigits (fun a => sumDigits (fun b => sumDigits (fun c =>
      if (a,b,c) = (swapDigit a,swapDigit b,swapDigit c) then 1 else 0))) = 8 := rfl

end Omega.Geometry.OctantEdgeSum
