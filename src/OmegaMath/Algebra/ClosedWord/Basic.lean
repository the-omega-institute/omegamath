/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Axis

/-!
Omega original.

Words `(a, b)` of two vectors over the field with four elements. A word acts on the three
axes separately by `x ↦ a * x + b`. The laws hold on each axis and pass to the three axes.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

/-- The three axes. -/
inductive Axis : Type where
  | first | second | third

/-- A vector with one value of the field with four elements on each axis. -/
structure Point : Type where
  first : F4
  second : F4
  third : F4

namespace Point

/-- The value on an axis. -/
def get (x : Point) : Axis → F4 := Axis.rec x.first x.second x.third

/-- Vectors with the same value on every axis are equal. -/
theorem ext {x y : Point} (h : ∀ i, Eq (x.get i) (y.get i)) : Eq x y :=
  (Eq.map₂ (fun a b => mk a b x.third) (h .first) (h .second)).trans
    (congrArg (mk y.first y.second) (h .third))

/-- The vector with the same value on every axis. -/
def const (a : F4) : Point := ⟨a, a, a⟩

/-- The value of a constant vector on an axis. -/
theorem get_const (a : F4) (i : Axis) : Eq ((const a).get i) a := Axis.rec rfl rfl rfl i

/-- Apply a unary operation on every axis. -/
def map (f : F4 → F4) (x : Point) : Point := ⟨f x.first, f x.second, f x.third⟩

/-- Apply a binary operation on every axis. -/
def map₂ (f : F4 → F4 → F4) (x y : Point) : Point :=
  ⟨f x.first y.first, f x.second y.second, f x.third y.third⟩

/-- A unary operation is computed on each axis separately. -/
theorem get_map (f : F4 → F4) (x : Point) (i : Axis) : Eq ((map f x).get i) (f (x.get i)) :=
  Axis.rec rfl rfl rfl i

/-- A binary operation is computed on each axis separately. -/
theorem get_map₂ (f : F4 → F4 → F4) (x y : Point) (i : Axis) :
    Eq ((map₂ f x y).get i) (f (x.get i) (y.get i)) :=
  Axis.rec rfl rfl rfl i

/-- The sum of two vectors. -/
def add : Point → Point → Point := map₂ F4.add

/-- The product of two vectors, axis by axis. -/
def mul : Point → Point → Point := map₂ F4.mul

/-- The zero vector. -/
def zero : Point := const .zero

/-- The vector with every coordinate one. -/
def one : Point := const .one

end Point

/-- A word is a multiplier vector and a shift vector. -/
structure Word : Type where
  mult : Point
  shift : Point

namespace Word

/-- The action `x ↦ mult * x + shift` on vectors. -/
def act (P : Word) (x : Point) : Point := (P.mult.mul x).add P.shift

/-- The product `(a, b) ⋆ (c, d) = (a * c, a * d + b)`. -/
def comp (P Q : Word) : Word := ⟨P.mult.mul Q.mult, (P.mult.mul Q.shift).add P.shift⟩

/-- The identity word, with every multiplier one and every shift zero. -/
def unit : Word := ⟨.one, .zero⟩

/-- The affine map of a word on one axis. -/
def axis (P : Word) (i : Axis) : AxisMap := ⟨P.mult.get i, P.shift.get i⟩

/-- Words with the same affine map on every axis are equal. -/
theorem ext {P Q : Word} (h : ∀ i, Eq (P.axis i) (Q.axis i)) : Eq P Q :=
  Eq.map₂ mk (Point.ext (fun i => congrArg AxisMap.mult (h i)))
    (Point.ext (fun i => congrArg AxisMap.shift (h i)))

/-- The action is computed on each axis separately. -/
theorem get_act (P : Word) (x : Point) (i : Axis) :
    Eq ((P.act x).get i) ((P.axis i).act (x.get i)) :=
  Axis.rec rfl rfl rfl i

/-- The product is computed on each axis separately. -/
theorem axis_comp (P Q : Word) (i : Axis) :
    Eq ((P.comp Q).axis i) ((P.axis i).comp (Q.axis i)) :=
  Axis.rec rfl rfl rfl i

/-- The identity word is the identity map on every axis. -/
theorem axis_unit (i : Axis) : Eq (unit.axis i) AxisMap.unit :=
  Axis.rec rfl rfl rfl i

/-- The product of two words acts as the composite of the two actions. -/
theorem act_comp (P Q : Word) (x : Point) : Eq ((P.comp Q).act x) (P.act (Q.act x)) :=
  Point.ext (Axis.rec (AxisMap.act_comp (P.axis .first) (Q.axis .first) x.first)
    (AxisMap.act_comp (P.axis .second) (Q.axis .second) x.second)
    (AxisMap.act_comp (P.axis .third) (Q.axis .third) x.third))

/-- The identity word fixes every vector. -/
theorem act_unit (x : Point) : Eq (unit.act x) x :=
  Point.ext (Axis.rec (AxisMap.act_unit x.first) (AxisMap.act_unit x.second)
    (AxisMap.act_unit x.third))

/-- The product of words is associative. -/
theorem comp_assoc (P Q R : Word) : Eq ((P.comp Q).comp R) (P.comp (Q.comp R)) :=
  ext (Axis.rec (AxisMap.comp_assoc (P.axis .first) (Q.axis .first) (R.axis .first))
    (AxisMap.comp_assoc (P.axis .second) (Q.axis .second) (R.axis .second))
    (AxisMap.comp_assoc (P.axis .third) (Q.axis .third) (R.axis .third)))

/-- The identity word is a left unit. -/
theorem unit_comp (P : Word) : Eq (unit.comp P) P :=
  ext (Axis.rec (AxisMap.unit_comp (P.axis .first)) (AxisMap.unit_comp (P.axis .second))
    (AxisMap.unit_comp (P.axis .third)))

/-- The identity word is a right unit. -/
theorem comp_unit (P : Word) : Eq (P.comp unit) P :=
  ext (Axis.rec (AxisMap.comp_unit (P.axis .first)) (AxisMap.comp_unit (P.axis .second))
    (AxisMap.comp_unit (P.axis .third)))

/-- The value at the zero vector is the shift. -/
theorem act_zero (P : Word) : Eq (P.act .zero) P.shift :=
  Point.ext (Axis.rec (AxisMap.act_zero (P.axis .first)) (AxisMap.act_zero (P.axis .second))
    (AxisMap.act_zero (P.axis .third)))

/-- The sum of the values at the all-one vector and at the zero vector is the multiplier. -/
theorem act_one_add_act_zero (P : Word) : Eq ((P.act .one).add (P.act .zero)) P.mult :=
  Point.ext (Axis.rec (AxisMap.act_one_add_act_zero (P.axis .first))
    (AxisMap.act_one_add_act_zero (P.axis .second))
    (AxisMap.act_one_add_act_zero (P.axis .third)))

/-- Two words are equal exactly when their actions agree at the zero vector and at the
all-one vector. -/
theorem eq_iff_act_zero_one (P Q : Word) :
    Iff (Eq P Q) (And (Eq (P.act .zero) (Q.act .zero)) (Eq (P.act .one) (Q.act .one))) :=
  Iff.intro
    (fun h => And.intro (congrArg (fun R => act R .zero) h) (congrArg (fun R => act R .one) h))
    (fun h => Eq.map₂ mk
      ((act_one_add_act_zero P).symm.trans
        ((Eq.map₂ Point.add h.right h.left).trans (act_one_add_act_zero Q)))
      ((act_zero P).symm.trans (h.left.trans (act_zero Q))))

/-- Two words are equal exactly when they act in the same way on every vector. -/
theorem eq_iff_act (P Q : Word) : Iff (Eq P Q) (∀ x, Eq (P.act x) (Q.act x)) :=
  Iff.intro (fun h x => congrArg (fun R => act R x) h)
    (fun h => (eq_iff_act_zero_one P Q).mpr (And.intro (h .zero) (h .one)))

/-- The constant word sending every vector to `x`. -/
def constant (x : Point) : Word := ⟨.zero, x⟩

/-- Multiplying by a constant word on the right applies the left word to the constant. -/
theorem comp_constant (P : Word) (x : Point) :
    Eq (P.comp (constant x)) (constant (P.act x)) :=
  congrArg (fun a => mk a (P.act x))
    (Point.ext (Axis.rec (F4.mul_zero P.mult.first) (F4.mul_zero P.mult.second)
      (F4.mul_zero P.mult.third)))

end Word
end Omega.ClosedWord
