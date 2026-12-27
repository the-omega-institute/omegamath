/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Integer vectors with five coordinates, a table of seventeen linear readings, and the seven
inequalities that decide when all seventeen readings are nonnegative. The table lists the
one-dimensional multiplicities in the restrictions of a five-term virtual character of the
alternating group on five letters. That origin is background: every statement here concerns
integers only.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-- An integer vector with five coordinates. -/
structure Vec5 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

namespace Vec5

/-- Vectors with equal coordinates are equal. -/
theorem ext {v w : Vec5} (a : Eq v.a w.a) (b : Eq v.b w.b) (c : Eq v.c w.c)
    (d : Eq v.d w.d) (e : Eq v.e w.e) : Eq v w :=
  (Eq.map₂ (fun x y => mk x y v.c v.d v.e) a b).trans
    ((Eq.map₂ (fun x y => mk w.a w.b x y v.e) c d).trans
      (congrArg (mk w.a w.b w.c w.d) e))

def zero : Vec5 := ⟨Int.zero, Int.zero, Int.zero, Int.zero, Int.zero⟩

def add (v w : Vec5) : Vec5 :=
  ⟨v.a.add w.a, v.b.add w.b, v.c.add w.c, v.d.add w.d, v.e.add w.e⟩

/-- The linear reading of a vector with the given row of coefficients. -/
def dot (r v : Vec5) : Int :=
  (r.a.mul v.a).add ((r.b.mul v.b).add ((r.c.mul v.c).add ((r.d.mul v.d).add (r.e.mul v.e))))

/-- The integer vector with natural coordinates. -/
def ofNat (a b c d e : Nat) : Vec5 :=
  ⟨Int.ofNat a, Int.ofNat b, Int.ofNat c, Int.ofNat d, Int.ofNat e⟩

end Vec5

/-- The seven basic readings of a vector are nonnegative. -/
def Admissible (v : Vec5) : Prop :=
  And (Int.NonNeg v.a) (And (Int.NonNeg v.e) (And (Int.NonNeg (v.a.add v.d))
    (And (Int.NonNeg (v.b.add v.c)) (And (Int.NonNeg ((v.b.add v.c).add v.d))
      (And (Int.NonNeg ((v.b.add v.d).add v.e)) (Int.NonNeg ((v.c.add v.d).add v.e)))))))

/-- The positions of the seventeen rows of the table. The first eight are the cyclic rows. -/
inductive Index where
  | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | i10 | i11 | i12 | i13 | i14 | i15 | i16 | i17

/-- The seventeen rows of coefficients, in table order. -/
def row (i : Index) : Vec5 :=
  Index.rec (.ofNat 1 3 3 4 5) (.ofNat 1 1 1 2 3) (.ofNat 0 2 2 2 2) (.ofNat 1 1 1 2 1)
    (.ofNat 0 1 1 1 2) (.ofNat 1 1 1 0 1) (.ofNat 0 1 0 1 1) (.ofNat 0 0 1 1 1)
    (.ofNat 1 0 0 1 2) (.ofNat 0 1 1 1 1) (.ofNat 1 0 0 1 1) (.ofNat 0 1 1 1 0)
    (.ofNat 1 0 0 0 1) (.ofNat 0 1 1 0 0) (.ofNat 1 0 0 1 0) (.ofNat 0 0 0 0 1)
    (.ofNat 1 0 0 0 0) i

/-- Five expressions that stand for the coordinates of a vector. -/
structure Form where
  a : Expr
  b : Expr
  c : Expr
  d : Expr
  e : Expr

namespace Form

/-- The vector with the values of the five expressions as coordinates. -/
def eval (x : Form) (v : Nat → Int) : Vec5 :=
  ⟨x.a.eval v, x.b.eval v, x.c.eval v, x.d.eval v, x.e.eval v⟩

/-- The constant expressions of a fixed vector. -/
def constant (v : Vec5) : Form :=
  ⟨.const v.a, .const v.b, .const v.c, .const v.d, .const v.e⟩

/-- The first five variables. -/
def variables : Form := ⟨.var 0, .var 1, .var 2, .var 3, .var 4⟩

/-- The expression of a linear reading. -/
def dot (r x : Form) : Expr :=
  (r.a.mul x.a).add ((r.b.mul x.b).add ((r.c.mul x.c).add ((r.d.mul x.d).add (r.e.mul x.e))))

/-- The expressions of the seven basic readings. -/
def conditions (x : Form) : List Expr :=
  .cons x.a (.cons x.e (.cons (x.a.add x.d) (.cons (x.b.add x.c)
    (.cons ((x.b.add x.c).add x.d) (.cons ((x.b.add x.d).add x.e)
      (.cons ((x.c.add x.d).add x.e) .nil))))))

/-- The seven listed conditions express admissibility. -/
theorem conditions_iff (x : Form) (v : Nat → Int) :
    Iff (AllNonneg v x.conditions) (Admissible (x.eval v)) :=
  Iff.intro
    (fun ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ => ⟨h0, h1, h2, h3, h4, h5, h6⟩)
    (fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, True.intro⟩)

end Form

/-- The assignment of the coordinates of a vector to the first five variables. -/
def Vec5.values (v : Vec5) : Nat → Int :=
  Expr.bind v.a (Expr.bind v.b (Expr.bind v.c (Expr.bind v.d
    (Expr.bind v.e (fun _ => Int.zero)))))

/-- Two vectors, the first on the variables 0 to 4 and the second on the variables 5 to 9. -/
def Vec5.pairValues (v w : Vec5) : Nat → Int :=
  Expr.bind v.a (Expr.bind v.b (Expr.bind v.c (Expr.bind v.d (Expr.bind v.e w.values))))

/-- The variables 5 to 9. -/
def Form.secondVariables : Form := ⟨.var 5, .var 6, .var 7, .var 8, .var 9⟩

/-- The coordinatewise sum of two forms. -/
def Form.add (x y : Form) : Form :=
  ⟨x.a.add y.a, x.b.add y.b, x.c.add y.c, x.d.add y.d, x.e.add y.e⟩

/-- The differences of the coordinates of two forms, in both orders. -/
def Form.differences (x y : Form) : List Expr :=
  .cons (y.a.sub x.a) (.cons (x.a.sub y.a) (.cons (y.b.sub x.b) (.cons (x.b.sub y.b)
    (.cons (y.c.sub x.c) (.cons (x.c.sub y.c) (.cons (y.d.sub x.d) (.cons (x.d.sub y.d)
      (.cons (y.e.sub x.e) (.cons (x.e.sub y.e) .nil)))))))))

/-- Two forms have equal values when all differences of coordinates are nonnegative. -/
theorem Form.eval_eq (x y : Form) (v : Nat → Int) (h : AllNonneg v (x.differences y)) :
    Eq (x.eval v) (y.eval v) :=
  match h with
  | ⟨a, a', b, b', c, c', d, d', e, e', _⟩ =>
    Vec5.ext (Int.le_antisymm a a') (Int.le_antisymm b b') (Int.le_antisymm c c')
      (Int.le_antisymm d d') (Int.le_antisymm e e')

/-- Checked certificates prove that two forms have equal values. -/
theorem Form.certified_eq (x y : Form) (v : Nat → Int) (hs : List Expr) (all : AllNonneg v hs)
    (certificates : List Certificate)
    (ok : Eq (checkAll (x.differences y) certificates hs) Bool.true) :
    Eq (x.eval v) (y.eval v) :=
  x.eval_eq y v (all_nonneg v hs all (x.differences y) certificates ok)

/-- The reading of a sum of two vectors is the sum of the two readings. -/
theorem dot_add (r v w : Vec5) : Eq (r.dot (v.add w)) ((r.dot v).add (r.dot w)) :=
  let x := Form.variables
  let y := Form.secondVariables
  let r' : Form := ⟨.var 10, .var 11, .var 12, .var 13, .var 14⟩
  Expr.certify (values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e (.cons w.a
      (.cons w.b (.cons w.c (.cons w.d (.cons w.e (.cons r.a (.cons r.b (.cons r.c (.cons r.d
        (.cons r.e .nil))))))))))))))))
    (r'.dot (x.add y)) ((r'.dot x).add (r'.dot y)) rfl

/-- An integer multiple of a vector. -/
def Vec5.scale (k : Int) (v : Vec5) : Vec5 :=
  ⟨k.mul v.a, k.mul v.b, k.mul v.c, k.mul v.d, k.mul v.e⟩

/-- The reading of an integer multiple of a vector is the multiple of the reading. -/
theorem dot_scale (r : Vec5) (k : Int) (v : Vec5) :
    Eq (r.dot (v.scale k)) (k.mul (r.dot v)) :=
  let x := Form.variables
  let k' : Expr := .var 10
  let y : Form := ⟨k'.mul x.a, k'.mul x.b, k'.mul x.c, k'.mul x.d, k'.mul x.e⟩
  let r' := Form.secondVariables
  Expr.certify (values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e (.cons r.a
      (.cons r.b (.cons r.c (.cons r.d (.cons r.e (.cons k .nil))))))))))))
    (r'.dot y) (k'.mul (r'.dot x)) rfl

/-- Nonnegativity of one table row follows from the seven inequalities by a certificate. -/
private theorem row_nonneg (v : Vec5) (h : Admissible v) (i : Index)
    (weights : List Nat)
    (ok : Eq ((Certificate.close 0 0 weights).check
      ((Form.constant (row i)).dot Form.variables) Form.variables.conditions) Bool.true) :
    Int.NonNeg ((row i).dot v) :=
  nonneg v.values ((Form.constant (row i)).dot Form.variables) (.close 0 0 weights)
    Form.variables.conditions ok ((Form.conditions_iff Form.variables v.values).mpr h)

/-- The seven listed weights. -/
private def weights (r0 r1 r2 r3 r4 r5 r6 : Nat) : List Nat :=
  .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons r5 (.cons r6 .nil))))))

/-- All seventeen tabulated readings of an integer vector are nonnegative exactly when the seven
basic readings `a`, `e`, `a+d`, `b+c`, `b+c+d`, `b+d+e` and `c+d+e` are. -/
theorem readings_nonneg_iff (v : Vec5) :
    Iff (∀ i : Index, Int.NonNeg ((row i).dot v)) (Admissible v) :=
  Iff.intro
    (fun h =>
      let hs : List Expr := .cons ((Form.constant (row .i17)).dot Form.variables)
        (.cons ((Form.constant (row .i16)).dot Form.variables)
          (.cons ((Form.constant (row .i15)).dot Form.variables)
            (.cons ((Form.constant (row .i14)).dot Form.variables)
              (.cons ((Form.constant (row .i12)).dot Form.variables)
                (.cons ((Form.constant (row .i7)).dot Form.variables)
                  (.cons ((Form.constant (row .i8)).dot Form.variables) .nil))))))
      (Form.conditions_iff Form.variables v.values).mp
        (all_nonneg v.values hs
          ⟨h .i17, h .i16, h .i15, h .i14, h .i12, h .i7, h .i8, True.intro⟩
          Form.variables.conditions
          (.cons (.close 0 0 (weights 1 0 0 0 0 0 0)) (.cons (.close 0 0 (weights 0 1 0 0 0 0 0))
            (.cons (.close 0 0 (weights 0 0 1 0 0 0 0)) (.cons (.close 0 0 (weights 0 0 0 1 0 0 0))
              (.cons (.close 0 0 (weights 0 0 0 0 1 0 0))
                (.cons (.close 0 0 (weights 0 0 0 0 0 1 0))
                  (.cons (.close 0 0 (weights 0 0 0 0 0 0 1)) .nil))))))) rfl))
    (fun h => Index.rec
      (row_nonneg v h .i1 (weights 0 5 1 0 3 0 0) rfl)
      (row_nonneg v h .i2 (weights 0 3 1 0 1 0 0) rfl)
      (row_nonneg v h .i3 (weights 0 2 0 0 2 0 0) rfl)
      (row_nonneg v h .i4 (weights 0 1 1 0 1 0 0) rfl)
      (row_nonneg v h .i5 (weights 0 2 0 0 1 0 0) rfl)
      (row_nonneg v h .i6 (weights 1 1 0 1 0 0 0) rfl)
      (row_nonneg v h .i7 (weights 0 0 0 0 0 1 0) rfl)
      (row_nonneg v h .i8 (weights 0 0 0 0 0 0 1) rfl)
      (row_nonneg v h .i9 (weights 0 2 1 0 0 0 0) rfl)
      (row_nonneg v h .i10 (weights 0 1 0 0 1 0 0) rfl)
      (row_nonneg v h .i11 (weights 0 1 1 0 0 0 0) rfl)
      (row_nonneg v h .i12 (weights 0 0 0 0 1 0 0) rfl)
      (row_nonneg v h .i13 (weights 1 1 0 0 0 0 0) rfl)
      (row_nonneg v h .i14 (weights 0 0 0 1 0 0 0) rfl)
      (row_nonneg v h .i15 (weights 0 0 1 0 0 0 0) rfl)
      (row_nonneg v h .i16 (weights 0 1 0 0 0 0 0) rfl)
      (row_nonneg v h .i17 (weights 1 0 0 0 0 0 0) rfl))

/-- The seven basic readings. -/
inductive Basic where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6

/-- The value of a basic reading. -/
def Basic.reading (j : Basic) (v : Vec5) : Int :=
  Basic.rec v.a v.e (v.a.add v.d) (v.b.add v.c) ((v.b.add v.c).add v.d)
    ((v.b.add v.d).add v.e) ((v.c.add v.d).add v.e) j

/-- None of the seven inequalities follows from the other six: for each of them some integer
vector has that reading equal to minus one and the six others nonnegative. -/
theorem basic_irredundant (j : Basic) :
    Exists (fun v : Vec5 => And (Eq (j.reading v) (Int.negSucc 0))
      (∀ k : Basic, Not (Eq k j) → Int.NonNeg (k.reading v))) :=
  Basic.rec (motive := fun j => Exists (fun v : Vec5 => And (Eq (j.reading v) (Int.negSucc 0))
      (∀ k : Basic, Not (Eq k j) → Int.NonNeg (k.reading v))))
    (⟨⟨.negSucc 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0⟩, rfl, fun k => Basic.rec
      (fun h => False.elim (h rfl)) (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun _ =>
        .mk 1) (fun _ => .mk 1) (fun _ => .mk 1) k⟩)
    (⟨⟨.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0⟩, rfl, fun k => Basic.rec
      (fun _ => .mk 0) (fun h => False.elim (h rfl)) (fun _ => .mk 1) (fun _ => .mk 0) (fun _ =>
        .mk 1) (fun _ => .mk 0) (fun _ => .mk 0) k⟩)
    (⟨⟨.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0⟩, rfl, fun k => Basic.rec
      (fun _ => .mk 0) (fun _ => .mk 0) (fun h => False.elim (h rfl)) (fun _ => .mk 2) (fun _ =>
        .mk 1) (fun _ => .mk 0) (fun _ => .mk 0) k⟩)
    (⟨⟨.ofNat 0, .negSucc 0, .ofNat 0, .ofNat 1, .ofNat 0⟩, rfl, fun k => Basic.rec
      (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 1) (fun h => False.elim (h rfl)) (fun _ =>
        .mk 0) (fun _ => .mk 0) (fun _ => .mk 1) k⟩)
    (⟨⟨.ofNat 1, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 1⟩, rfl, fun k => Basic.rec
      (fun _ => .mk 1) (fun _ => .mk 1) (fun _ => .mk 0) (fun _ => .mk 0) (fun h => False.elim (h
        rfl)) (fun _ => .mk 0) (fun _ => .mk 0) k⟩)
    (⟨⟨.ofNat 0, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 0⟩, rfl, fun k => Basic.rec
      (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun h
        => False.elim (h rfl)) (fun _ => .mk 1) k⟩)
    (⟨⟨.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0⟩, rfl, fun k => Basic.rec
      (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun _ => .mk 0) (fun _
        => .mk 1) (fun h => False.elim (h rfl)) k⟩) j

end Omega.SevenInequalities
