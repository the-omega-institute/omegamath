/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Lemmas
import OmegaInit.SimpLemmas

port_definition Subtype.instLE with_native_code
port_definition Subtype.instLT with_native_code
port_proof Subtype.instLawfulOrderLT by_constructive_casts
port_proof Subtype.instMin._proof_1
port_definition Subtype.instMin with_native_code
port_proof Subtype.instMax._proof_1
port_definition Subtype.instMax with_native_code
port_proof Subtype.instReflLE
port_proof Subtype.instAntisymmLE
port_proof Subtype.instTotalLE
port_proof Subtype.instTransLE._proof_1
port_definition Subtype.instTransLE
port_proof Subtype.instMinEqOr
port_proof Subtype.instLawfulOrderMin
port_proof Subtype.instMaxEqOr
port_proof Subtype.instLawfulOrderMax

attribute [instance] Omega.Subtype.instLE Omega.Subtype.instLT Omega.Subtype.instLawfulOrderLT
  Omega.Subtype.instMin Omega.Subtype.instMax Omega.Subtype.instReflLE Omega.Subtype.instAntisymmLE
  Omega.Subtype.instTotalLE Omega.Subtype.instTransLE Omega.Subtype.instMinEqOr
  Omega.Subtype.instLawfulOrderMin Omega.Subtype.instMaxEqOr Omega.Subtype.instLawfulOrderMax

namespace Omega.Subtype

variable {α : Type u} [LE α]

public instance instIsPreorder [Std.IsPreorder α] {P : α → Prop} : Std.IsPreorder (Subtype P) where
  le_refl a := Std.IsPreorder.le_refl a.val
  le_trans a b c := Std.IsPreorder.le_trans a.val b.val c.val

public instance instIsLinearPreorder [Std.IsLinearPreorder α] {P : α → Prop} : Std.IsLinearPreorder (Subtype P) where
  toIsPreorder := instIsPreorder
  le_total a b := Std.IsLinearPreorder.le_total a.val b.val

public instance instIsPartialOrder [Std.IsPartialOrder α] {P : α → Prop} : Std.IsPartialOrder (Subtype P) where
  toIsPreorder := instIsPreorder
  le_antisymm a b hab hba := Subtype.ext (Std.IsPartialOrder.le_antisymm a.val b.val hab hba)

public instance instIsLinearOrder [Std.IsLinearOrder α] {P : α → Prop} : Std.IsLinearOrder (Subtype P) where
  toIsPartialOrder := instIsPartialOrder
  le_total a b := Std.IsLinearPreorder.le_total a.val b.val

end Omega.Subtype
