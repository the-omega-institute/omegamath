/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.Matrix

/-!
Omega original.

Checked normalization of polynomial identities between integer three-by-three matrices and
between integer quaternions. Each matrix operation mirrors the operation on integer matrices,
so one comparison of normal forms proves all nine coordinates at once.
-/

noncomputable section

@[expose] public section

namespace Omega.Quaternion.Polynomial

/-- Three reified integer polynomials. -/
structure ExprVec where
  x : Expr
  y : Expr
  z : Expr

namespace ExprVec

def dot (a b : ExprVec) : Expr := (a.x.mul b.x).add ((a.y.mul b.y).add (a.z.mul b.z))

def scale (k : Expr) (a : ExprVec) : ExprVec := ⟨k.mul a.x, k.mul a.y, k.mul a.z⟩

def eval (a : ExprVec) (v : Values) : Vec3 := ⟨a.x.eval v, a.y.eval v, a.z.eval v⟩

/-- The three normal forms of a reified vector. -/
structure Normals where
  x : Normal
  y : Normal
  z : Normal

def normalize (a : ExprVec) : Normals := ⟨a.x.normalize, a.y.normalize, a.z.normalize⟩

/-- Equal normal forms give equal integer vectors at every input. -/
theorem sound (a b : ExprVec) (v : Values) (h : Eq a.normalize b.normalize) :
    Eq (a.eval v) (b.eval v) :=
  Vec3.ext (a.x.sound b.x v (congrArg Normals.x h)) (a.y.sound b.y v (congrArg Normals.y h))
    (a.z.sound b.z v (congrArg Normals.z h))

end ExprVec

/-- A three-by-three matrix of reified integer polynomials, stored by rows. -/
structure ExprMat where
  row1 : ExprVec
  row2 : ExprVec
  row3 : ExprVec

namespace ExprMat

def diagonal (k : Expr) : ExprMat :=
  ⟨⟨k, .zero, .zero⟩, ⟨.zero, k, .zero⟩, ⟨.zero, .zero, k⟩⟩

def transpose (a : ExprMat) : ExprMat :=
  ⟨⟨a.row1.x, a.row2.x, a.row3.x⟩, ⟨a.row1.y, a.row2.y, a.row3.y⟩,
   ⟨a.row1.z, a.row2.z, a.row3.z⟩⟩

def mul (a b : ExprMat) : ExprMat :=
  let t := b.transpose
  let row := fun v : ExprVec => ⟨v.dot t.row1, v.dot t.row2, v.dot t.row3⟩
  ⟨row a.row1, row a.row2, row a.row3⟩

def scale (k : Expr) (a : ExprMat) : ExprMat := ⟨a.row1.scale k, a.row2.scale k, a.row3.scale k⟩

def det (a : ExprMat) : Expr :=
  let b := a.row2
  let c := a.row3
  a.row1.dot ⟨(b.y.mul c.z).sub (b.z.mul c.y),
    (b.z.mul c.x).sub (b.x.mul c.z), (b.x.mul c.y).sub (b.y.mul c.x)⟩

/-- Nine successive variables read as the entries of a matrix, row by row. -/
def variables (n : Nat) : ExprMat :=
  let m := n.succ.succ.succ
  let k := m.succ.succ.succ
  ⟨⟨.var n, .var n.succ, .var n.succ.succ⟩, ⟨.var m, .var m.succ, .var m.succ.succ⟩,
   ⟨.var k, .var k.succ, .var k.succ.succ⟩⟩

def eval (a : ExprMat) (v : Values) : Mat3 := ⟨a.row1.eval v, a.row2.eval v, a.row3.eval v⟩

/-- The nine normal forms of a reified matrix. -/
structure Normals where
  row1 : ExprVec.Normals
  row2 : ExprVec.Normals
  row3 : ExprVec.Normals

def normalize (a : ExprMat) : Normals := ⟨a.row1.normalize, a.row2.normalize, a.row3.normalize⟩

/-- Equal normal forms give equal integer matrices at every input. -/
theorem sound (a b : ExprMat) (v : Values) (h : Eq a.normalize b.normalize) :
    Eq (a.eval v) (b.eval v) :=
  Mat3.ext (a.row1.sound b.row1 v (congrArg Normals.row1 h))
    (a.row2.sound b.row2 v (congrArg Normals.row2 h))
    (a.row3.sound b.row3 v (congrArg Normals.row3 h))

/-- The integer numerator of the adjoint matrix of a reified quaternion. -/
def adjoint (q : Coordinates) : ExprMat :=
  let d := q.w
  let x := q.x
  let y := q.y
  let z := q.z
  let b := d.sq.sub (x.sq.add (y.sq.add z.sq))
  ⟨⟨b.add x.sq.double, ((x.mul y).sub (d.mul z)).double, ((x.mul z).add (d.mul y)).double⟩,
   ⟨((y.mul x).add (d.mul z)).double, b.add y.sq.double, ((y.mul z).sub (d.mul x)).double⟩,
   ⟨((z.mul x).sub (d.mul y)).double, ((z.mul y).add (d.mul x)).double, b.add z.sq.double⟩⟩

end ExprMat

namespace Values

/-- Prepend the four coordinates of a quaternion. -/
def quaternion (a : Quaternion) (rest : Values) : Values :=
  .cons a.w (.cons a.x (.cons a.y (.cons a.z rest)))

/-- Prepend the three coordinates of a vector. -/
def vector (a : Vec3) (rest : Values) : Values := .cons a.x (.cons a.y (.cons a.z rest))

/-- Prepend the nine entries of a matrix, row by row. -/
def matrix (a : Mat3) (rest : Values) : Values :=
  vector a.row1 (vector a.row2 (vector a.row3 rest))

end Values

namespace Coordinates

def eval (a : Coordinates) (v : Values) : Quaternion :=
  ⟨a.w.eval v, a.x.eval v, a.y.eval v, a.z.eval v⟩

/-- The four normal forms of a reified quaternion. -/
structure Normals where
  w : Normal
  x : Normal
  y : Normal
  z : Normal

def normalize (a : Coordinates) : Normals :=
  ⟨a.w.normalize, a.x.normalize, a.y.normalize, a.z.normalize⟩

/-- Equal normal forms give equal integer quaternions at every input. -/
theorem sound (a b : Coordinates) (v : Values) (h : Eq a.normalize b.normalize) :
    Eq (a.eval v) (b.eval v) :=
  Quaternion.ext (a.w.sound b.w v (congrArg Normals.w h)) (a.x.sound b.x v (congrArg Normals.x h))
    (a.y.sound b.y v (congrArg Normals.y h)) (a.z.sound b.z v (congrArg Normals.z h))

end Coordinates

end Omega.Quaternion.Polynomial
