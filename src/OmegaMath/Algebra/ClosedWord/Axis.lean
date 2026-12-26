/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.SmallField.F4

/-!
Omega original.

Affine maps `x ↦ a * x + b` on one axis with values in the field with four elements.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord

/-- An affine map of one four-valued axis, given by its multiplier and its shift. -/
structure AxisMap : Type where
  mult : F4
  shift : F4

namespace AxisMap

/-- The action `x ↦ mult * x + shift`. -/
def act (f : AxisMap) (x : F4) : F4 := (f.mult.mul x).add f.shift

/-- The composition law `(a, b) ⋆ (c, d) = (a * c, a * d + b)`. -/
def comp (f g : AxisMap) : AxisMap := ⟨f.mult.mul g.mult, f.act g.shift⟩

/-- The identity map. -/
def unit : AxisMap := ⟨.one, .zero⟩

/-- Maps with equal multipliers and equal shifts are equal. -/
theorem ext {f g : AxisMap} (hm : Eq f.mult g.mult) (hs : Eq f.shift g.shift) : Eq f g :=
  Eq.map₂ mk hm hs

/-- The product acts by applying the right factor first and the left factor second. -/
theorem act_comp (f g : AxisMap) (x : F4) : Eq ((f.comp g).act x) (f.act (g.act x)) :=
  (congrArg (fun t => F4.add t (f.act g.shift)) (F4.mul_assoc f.mult g.mult x)).trans
    ((F4.add_assoc (f.mult.mul (g.mult.mul x)) (f.mult.mul g.shift) f.shift).symm.trans
      (congrArg (fun t => F4.add t f.shift)
        (F4.mul_add f.mult (g.mult.mul x) g.shift).symm))

/-- The identity map fixes every value. -/
theorem act_unit (x : F4) : Eq (unit.act x) x := F4.add_zero x

/-- The product is associative. -/
theorem comp_assoc (f g h : AxisMap) : Eq ((f.comp g).comp h) (f.comp (g.comp h)) :=
  ext (F4.mul_assoc f.mult g.mult h.mult) (act_comp f g h.shift)

/-- The identity map is a left unit. -/
theorem unit_comp (f : AxisMap) : Eq (unit.comp f) f := ext rfl (act_unit f.shift)

/-- The identity map is a right unit. -/
theorem comp_unit (f : AxisMap) : Eq (f.comp unit) f :=
  ext (F4.mul_one f.mult) (congrArg (fun t => F4.add t f.shift) (F4.mul_zero f.mult))

/-- The value at zero is the shift. -/
theorem act_zero (f : AxisMap) : Eq (f.act .zero) f.shift :=
  congrArg (fun t => F4.add t f.shift) (F4.mul_zero f.mult)

/-- The sum of the values at one and at zero is the multiplier. -/
theorem act_one_add_act_zero (f : AxisMap) : Eq ((f.act .one).add (f.act .zero)) f.mult :=
  (Eq.map₂ F4.add (congrArg (fun t => F4.add t f.shift) (F4.mul_one f.mult)) (act_zero f)).trans
    (F4.add_add_self f.mult f.shift)

/-- Maps that agree at zero and at one are equal. -/
theorem eq_of_act {f g : AxisMap} (h₀ : Eq (f.act .zero) (g.act .zero))
    (h₁ : Eq (f.act .one) (g.act .one)) : Eq f g :=
  ext ((act_one_add_act_zero f).symm.trans ((Eq.map₂ F4.add h₁ h₀).trans
      (act_one_add_act_zero g)))
    ((act_zero f).symm.trans (h₀.trans (act_zero g)))

private theorem shift_of_fixed {a b : F4} (h : Eq (a.add b) b) : Eq a .zero :=
  (F4.add_add_self a b).symm.trans ((congrArg (fun t => F4.add t b) h).trans (F4.add_self b))

/-- A map is idempotent exactly when it is the identity or its multiplier is zero. -/
theorem comp_self_iff (f : AxisMap) :
    Iff (Eq (f.comp f) f) (Or (Eq f unit) (Eq f.mult .zero)) :=
  Iff.intro
    (fun h =>
      have small := (F4.mul_self_eq_self_iff f.mult).mp (congrArg mult h)
      have product : Eq (f.mult.mul f.shift) .zero := shift_of_fixed (congrArg shift h)
      Or.elim small Or.inr (fun one =>
        Or.inl (ext one ((congrArg (fun t => F4.mul t f.shift) one).symm.trans product))))
    (Or.rec
      (fun h => Eq.subst (motive := fun t => Eq (comp t t) t) h.symm (unit_comp unit))
      (fun h => ext
        ((congrArg (fun t => F4.mul t f.mult) h).trans h.symm)
        (congrArg (fun t => F4.add (F4.mul t f.shift) f.shift) h)))

/-- A left factor absorbs a right factor exactly when it is constant or the right factor is
the identity. -/
theorem comp_eq_left_iff (f g : AxisMap) :
    Iff (Eq (f.comp g) f) (Or (Eq f.mult .zero) (Eq g unit)) :=
  Iff.intro
    (fun h =>
      have zero_or_shift :=
        (F4.mul_eq_zero_iff f.mult g.shift).mp (shift_of_fixed (congrArg shift h))
      have difference : Eq (f.mult.mul (g.mult.add .one)) .zero :=
        (F4.mul_add f.mult g.mult .one).trans
          ((Eq.map₂ F4.add (congrArg mult h) (F4.mul_one f.mult)).trans (F4.add_self f.mult))
      have zero_or_mult := (F4.mul_eq_zero_iff f.mult (g.mult.add .one)).mp difference
      Or.elim zero_or_shift Or.inl (fun hs =>
        Or.elim zero_or_mult Or.inl (fun hm =>
          Or.inr (ext ((F4.add_add_self g.mult .one).symm.trans
            (congrArg (fun t => F4.add t .one) hm)) hs))))
    (Or.rec
      (fun h => ext
        ((congrArg (fun t => F4.mul t g.mult) h).trans h.symm)
        (congrArg (fun t => F4.add (F4.mul t g.shift) f.shift) h))
      (fun h => (congrArg f.comp h).trans (comp_unit f)))

/-- A map with multiplier zero sends every value to its shift. -/
theorem act_of_mult_zero {f : AxisMap} (h : Eq f.mult .zero) (x : F4) :
    Eq (f.act x) f.shift :=
  congrArg (fun t => F4.add (F4.mul t x) f.shift) h

/-- An idempotent left factor absorbs its own second occurrence in any product. -/
theorem comp_comp_self {f : AxisMap} (hf : Eq (f.comp f) f) (g : AxisMap) :
    Eq ((f.comp g).comp f) (f.comp g) :=
  Or.elim ((comp_self_iff f).mp hf)
    (fun h => Eq.subst (motive := fun t => Eq ((comp t g).comp t) (comp t g)) h.symm
      (comp_unit (unit.comp g)))
    (fun h => (comp_eq_left_iff (f.comp g) f).mpr
      (Or.inl (congrArg (fun t => F4.mul t g.mult) h)))

end AxisMap
end Omega.ClosedWord
