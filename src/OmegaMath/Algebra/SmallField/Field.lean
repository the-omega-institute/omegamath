/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Field.Basic
public import OmegaMath.Algebra.SmallField.F4

/-!
Omega original.

The rings with two and four elements as fields in the sense of `FieldOps`, with a decidable zero.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- The field with two elements as field operations. -/
def F2.field : FieldOps F2 Eq := ⟨F2.ring, F2.inv⟩

/-- The field with two elements satisfies the field laws. -/
theorem F2.fieldLaws : F2.field.Laws :=
  ⟨F2.ringLaws, congrArg F2.inv, fun h => F2.zero_ne_one h.symm,
    fun h => (F2.mul_inv_iff _).mpr h⟩

/-- Every element of the field with two elements is either zero or nonzero. -/
theorem F2.decidableZero : F2.ring.DecidableZero := fun a => @Decidable.em _ (F2.decEq a .zero)

/-- The field with four elements as field operations. -/
def F4.field : FieldOps F4 Eq := ⟨F4.ring, F4.inv⟩

/-- The field with four elements satisfies the field laws. -/
theorem F4.fieldLaws : F4.field.Laws :=
  ⟨F4.ringLaws, congrArg F4.inv, fun h => F4.zero_ne_one h.symm,
    fun h => (F4.mul_inv_iff _).mpr h⟩

/-- Every element of the field with four elements is either zero or nonzero. -/
theorem F4.decidableZero : F4.ring.DecidableZero := fun a => @Decidable.em _ (F4.decEq a .zero)

end Omega
