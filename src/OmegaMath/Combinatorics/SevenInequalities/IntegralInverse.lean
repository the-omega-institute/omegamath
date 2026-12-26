/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.SevenInequalities.Basic

/-!
Omega original.

Five of the seventeen readings determine an integer vector, by an explicit integer inverse and
without any compatibility condition on the five values.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)

/-- The five chosen readings: `a`, `e`, `a+d`, `b+c` and `b+d+e`. -/
def fiveReadings (v : Vec5) : Vec5 :=
  ⟨(row .i17).dot v, (row .i16).dot v, (row .i15).dot v, (row .i14).dot v, (row .i7).dot v⟩

/-- The vector recovered from five integer values `A`, `H`, `P`, `J`, `R`: its coordinates are
`A`, `R-P+A-H`, `J-R+P-A+H`, `P-A` and `H`. -/
def recover (w : Vec5) : Vec5 :=
  ⟨w.a, ((w.e.sub w.c).add w.a).sub w.b, (((w.d.sub w.e).add w.c).sub w.a).add w.b,
    w.c.sub w.a, w.b⟩

private def readingForm (x : Form) : Form :=
  ⟨(Form.constant (row .i17)).dot x, (Form.constant (row .i16)).dot x,
    (Form.constant (row .i15)).dot x, (Form.constant (row .i14)).dot x,
    (Form.constant (row .i7)).dot x⟩

private def recoverForm (x : Form) : Form :=
  ⟨x.a, ((x.e.sub x.c).add x.a).sub x.b, (((x.d.sub x.e).add x.c).sub x.a).add x.b,
    x.c.sub x.a, x.b⟩

/-- The integer formulas recover every integer vector from its five readings. -/
theorem recover_fiveReadings (v : Vec5) : Eq (recover (fiveReadings v)) v :=
  let x := Form.variables
  let y := recoverForm (readingForm x)
  Vec5.ext (Expr.certify v.values y.a x.a rfl) (Expr.certify v.values y.b x.b rfl)
    (Expr.certify v.values y.c x.c rfl) (Expr.certify v.values y.d x.d rfl)
    (Expr.certify v.values y.e x.e rfl)

/-- Any five integers are the five readings of the vector given by the integer formulas. -/
theorem fiveReadings_recover (w : Vec5) : Eq (fiveReadings (recover w)) w :=
  let x := Form.variables
  let y := readingForm (recoverForm x)
  Vec5.ext (Expr.certify w.values y.a x.a rfl) (Expr.certify w.values y.b x.b rfl)
    (Expr.certify w.values y.c x.c rfl) (Expr.certify w.values y.d x.d rfl)
    (Expr.certify w.values y.e x.e rfl)

/-- Every choice of five integer values has exactly one integer vector with these readings. -/
theorem fiveReadings_bijective (w : Vec5) :
    And (Eq (fiveReadings (recover w)) w)
      (∀ v : Vec5, Eq (fiveReadings v) w → Eq v (recover w)) :=
  And.intro (fiveReadings_recover w)
    (fun v h => (recover_fiveReadings v).symm.trans (congrArg recover h))

end Omega.SevenInequalities
