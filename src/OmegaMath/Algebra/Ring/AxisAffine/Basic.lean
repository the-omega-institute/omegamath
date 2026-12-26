/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.Basic

/-!
Omega original.

Affine maps `x ↦ a * x + b` acting independently on each axis, over any ring with one and
any family of axes. Maps and points are compared axis by axis.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- An axiswise affine map: a multiplier and a shift on every axis. -/
structure AxisAffine (ι : Type v) (A : Type u) where
  mult : ι → A
  shift : ι → A

namespace AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The action `x ↦ a * x + b` on every axis. -/
def act (P : AxisAffine ι A) (x : ι → A) : ι → A :=
  fun i => R.add (R.mul (P.mult i) (x i)) (P.shift i)

/-- The composition `(a, b) ⋆ (c, d) = (a * c, a * d + b)`. -/
def comp (P Q : AxisAffine ι A) : AxisAffine ι A :=
  ⟨fun i => R.mul (P.mult i) (Q.mult i), act R P Q.shift⟩

/-- Two points are compared on every axis. -/
def SamePoint (x y : ι → A) : Prop := ∀ i, R.eqv (x i) (y i)

/-- Two maps are compared by their multipliers and their shifts on every axis. -/
def Same (P Q : AxisAffine ι A) : Prop :=
  ∀ i, And (R.eqv (P.mult i) (Q.mult i)) (R.eqv (P.shift i) (Q.shift i))

/-- A map is idempotent when doing it twice is doing it once: `P ⋆ P = P`. -/
def Idempotent (P : AxisAffine ι A) : Prop := Same R (comp R P P) P

variable {R} (law : R.Laws)
include law

/-- Acting by a composite is acting twice, the right factor first. -/
theorem act_comp (P Q : AxisAffine ι A) (x : ι → A) :
    SamePoint R (act R (comp R P Q) x) (act R P (act R Q x)) := fun i =>
  law.trans (law.add_right (law.mul_assoc (P.mult i) (Q.mult i) (x i)) _)
    (law.trans (law.symm (law.add_assoc _ _ (P.shift i)))
      (law.add_right (law.symm (law.mul_add (P.mult i) _ (Q.shift i))) (P.shift i)))

/-- A map is idempotent exactly when, on every axis, the multiplier `a` is idempotent and
annihilates the shift `b`: `a * a = a` and `a * b = 0`. -/
theorem idempotent_iff (P : AxisAffine ι A) :
    Iff (Idempotent R P) (∀ i, And (R.eqv (R.mul (P.mult i) (P.mult i)) (P.mult i))
      (R.eqv (R.mul (P.mult i) (P.shift i)) R.zero)) :=
  Iff.intro
    (fun h i => And.intro (h i).left ((law.add_eq_right_iff _ (P.shift i)).mp (h i).right))
    (fun h i => And.intro (h i).left ((law.add_eq_right_iff _ (P.shift i)).mpr (h i).right))

end AxisAffine
end Omega
