/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.Order.Classes
import OmegaInit.Omega

namespace Omega.String.Slice.Pos

private theorem instTransLe._proof_1 {s : Omega.String.Slice}
    {a b c : Omega.String.Slice.Pos s} (hab : Omega.Nat.le a.offset.byteIdx b.offset.byteIdx)
    (hbc : Omega.Nat.le b.offset.byteIdx c.offset.byteIdx)
    (hn : Omega.Not (Omega.Nat.le a.offset.byteIdx c.offset.byteIdx)) : Omega.False :=
  hn (Omega.Nat.le_trans hab hbc)

port_proof String.Slice.Pos.instTransLe._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.instTransLe with_native_code keeping_private_names with_pinned_visibility

public theorem instLawfulOrderLT {s : Omega.String.Slice} :
    Omega.Std.LawfulOrderLT (Omega.String.Slice.Pos s) :=
  ⟨fun _ _ => ⟨fun h => ⟨Omega.Nat.le_of_lt h, Omega.Nat.not_le_of_lt h⟩,
    fun h => Omega.Nat.lt_of_not_le h.right⟩⟩

end Omega.String.Slice.Pos

namespace Omega.String.Pos

public theorem instLawfulOrderLT {s : Omega.String} :
    Omega.Std.LawfulOrderLT (Omega.String.Pos s) :=
  ⟨fun _ _ => ⟨fun h => ⟨Omega.Nat.le_of_lt h, Omega.Nat.not_le_of_lt h⟩,
    fun h => Omega.Nat.lt_of_not_le h.right⟩⟩

private theorem instTransLe._proof_1 {s : Omega.String}
    {a b c : Omega.String.Pos s} (hab : Omega.Nat.le a.offset.byteIdx b.offset.byteIdx)
    (hbc : Omega.Nat.le b.offset.byteIdx c.offset.byteIdx)
    (hn : Omega.Not (Omega.Nat.le a.offset.byteIdx c.offset.byteIdx)) : Omega.False :=
  hn (Omega.Nat.le_trans hab hbc)

port_proof String.Pos.instTransLe._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Pos.instTransLe with_native_code keeping_private_names with_pinned_visibility

end Omega.String.Pos

namespace Omega.String.Slice.Pos

public theorem instAntisymmLe {s : Omega.String.Slice} :
    @Omega.Std.Antisymm (Omega.String.Slice.Pos s) Omega.LE.le :=
  ⟨fun _ _ hab hba => Omega.String.Slice.Pos.ext
    (Omega.String.Pos.Raw.ext (Omega.Nat.le_antisymm hab hba))⟩

end Omega.String.Slice.Pos

attribute [instance] Omega.String.Pos.instTransLe
attribute [instance] Omega.String.Pos.instLawfulOrderLT
attribute [instance] Omega.String.Slice.Pos.instTransLe
attribute [instance] Omega.String.Slice.Pos.instAntisymmLe
attribute [instance] Omega.String.Slice.Pos.instLawfulOrderLT
