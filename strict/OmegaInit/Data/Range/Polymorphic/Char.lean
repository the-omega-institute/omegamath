/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Char.Ordinal
public import OmegaInit.Data.Range.Polymorphic.Fin
import OmegaInit.Data.Range.Polymorphic.Map
import OmegaInit.Data.Char.Order
import all OmegaInit.Data.Char.Ordinal
import all OmegaInit.Data.Fin.OverflowAware
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Option.Lemmas

port_definition Char.instUpwardEnumerable with_native_code with_pinned_visibility
attribute [instance] Omega.Char.instUpwardEnumerable
port_proof Char.pRangeSucc?_eq by_reflexivity with_pinned_visibility
port_proof Char.pRangeSuccMany?_eq by_reflexivity with_pinned_visibility
port_definition Char.instHasSize with_native_code with_pinned_visibility
attribute [instance] Omega.Char.instHasSize
port_definition Char.instHasSize_1 with_native_code with_pinned_visibility
attribute [instance] Omega.Char.instHasSize_1
port_definition Char.instHasSize_2 with_native_code with_pinned_visibility
attribute [instance] Omega.Char.instHasSize_2
port_definition Char.instLeast? with_native_code with_pinned_visibility
attribute [instance] Omega.Char.instLeast?
port_proof Char.least?_eq by_reflexivity with_pinned_visibility
port_private_declaration Char.map._proof_1 using (fun c => (Omega.Char.map_ordinal_succ? (c := c)).symm)
port_private_declaration Char.map._proof_2 using (fun n c =>
  ((Omega.congrArg (Omega.Option.map Omega.Char.ordinal) (Omega.Char.succMany?_eq (m := n) (c := c))).trans
   (Omega.Option.casesOn (motive := fun o : Omega.Option (Omega.Fin Omega.Char.numCodePoints) =>
     Omega.Eq (Omega.Option.map Omega.Char.ordinal (Omega.Option.map Omega.Char.ofOrdinal o)) o)
     (Omega.Fin.addNat? (Omega.Char.ordinal c) n) Omega.rfl
     (fun _ => Omega.congrArg Omega.Option.some Omega.Char.ordinal_ofOrdinal))).symm)
port_private_declaration Char.map keeping_private_names
port_private_declaration Char.toFun_map by_reflexivity
attribute [local instance] Omega.instLEFin
port_private_declaration Char.instPreservesLEFinNumCodePointsMap using ⟨Omega.Char.le_iff_ordinal_le⟩
port_private_declaration Char.instPreservesRxcSizeFinNumCodePointsMap using ⟨Omega.rfl⟩
port_private_declaration Char.instPreservesRxoSizeFinNumCodePointsMap using ⟨Omega.rfl⟩
port_private_declaration Char.instPreservesRxiSizeFinNumCodePointsMap using ⟨Omega.rfl⟩
port_private_declaration Char.instPreservesLeast?FinNumCodePointsMap using ⟨Omega.congrArg Omega.Option.some Omega.Char.ordinal_zero⟩
port_proof Char.instLawfulUpwardEnumerable by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulUpwardEnumerable
port_proof Char.instLawfulUpwardEnumerableLE by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulUpwardEnumerableLE
port_proof Char.instLawfulUpwardEnumerableLT by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulUpwardEnumerableLT
port_proof Char.instLawfulUpwardEnumerableLeast? by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulUpwardEnumerableLeast?
port_proof Char.instLawfulHasSize by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulHasSize
port_alternative_proof Char.instIsAlwaysFinite from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
attribute [instance] Omega.Char.instIsAlwaysFinite
port_proof Char.instLawfulHasSize_1 by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulHasSize_1
port_alternative_proof Char.instIsAlwaysFinite_1 from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
attribute [instance] Omega.Char.instIsAlwaysFinite_1
port_proof Char.instLawfulHasSize_2 by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Char.instLawfulHasSize_2
port_alternative_proof Char.instIsAlwaysFinite_2 from OmegaChecks.InitPort.Alternatives.Range.Characters by_constructive_rules keeping_private_names
attribute [instance] Omega.Char.instIsAlwaysFinite_2

/- Char.instPreservesLEFinNumCodePointsMap._simp_1 turns the equivalence between
ordering characters and ordering their ordinals into equality of propositions by
propositional extensionality. The map instance uses Char.le_iff_ordinal_le directly. -/
