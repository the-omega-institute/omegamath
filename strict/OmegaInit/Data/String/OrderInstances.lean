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

namespace Omega.String.Pos

public theorem instTotalLe {s : Omega.String} :
    @Omega.Std.Total (Omega.String.Pos s) Omega.LE.le :=
  ⟨fun a b => Omega.Nat.le_total a.offset.byteIdx b.offset.byteIdx⟩

public theorem Raw.instTotalLe :
    @Omega.Std.Total Omega.String.Pos.Raw Omega.LE.le :=
  ⟨fun a b => Omega.Nat.le_total a.byteIdx b.byteIdx⟩

public theorem Raw.instLawfulOrderLT : Omega.Std.LawfulOrderLT Omega.String.Pos.Raw :=
  ⟨fun _ _ => ⟨fun h => ⟨Omega.Nat.le_of_lt h, Omega.Nat.not_le_of_lt h⟩,
    fun h => Omega.Nat.lt_of_not_le h.right⟩⟩

end Omega.String.Pos

namespace Omega.String.Pos.Raw

public theorem instAntisymmLe : @Omega.Std.Antisymm Omega.String.Pos.Raw Omega.LE.le :=
  ⟨fun _ _ hab hba => Omega.String.Pos.Raw.ext (Omega.Nat.le_antisymm hab hba)⟩

private theorem instTransLe._proof_1 {a b c : Omega.String.Pos.Raw}
    (hab : Omega.Nat.le a.byteIdx b.byteIdx) (hbc : Omega.Nat.le b.byteIdx c.byteIdx)
    (hn : Omega.Not (Omega.Nat.le a.byteIdx c.byteIdx)) : Omega.False :=
  hn (Omega.Nat.le_trans hab hbc)

end Omega.String.Pos.Raw

port_private_declaration String.Pos.Raw.instTotalLe._simp_2 by_reflexivity
port_proof String.Pos.Raw.instTransLe._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Pos.Raw.instTransLe with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.String.Pos.Raw.instTotalLe
attribute [instance] Omega.String.Pos.Raw.instTransLe
attribute [instance] Omega.String.Pos.Raw.instAntisymmLe
attribute [instance] Omega.String.Pos.Raw.instLawfulOrderLT
attribute [instance] Omega.String.Pos.instTotalLe
attribute [instance] Omega.String.Pos.instTransLe
attribute [instance] Omega.String.Pos.instLawfulOrderLT
attribute [instance] Omega.String.Slice.Pos.instTransLe
attribute [instance] Omega.String.Slice.Pos.instAntisymmLe
attribute [instance] Omega.String.Slice.Pos.instLawfulOrderLT
