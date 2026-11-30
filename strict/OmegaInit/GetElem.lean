/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module
prelude
import OmegaInit.Data.Option.Basic
public import OmegaInit.Util
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.Nat.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Div.Basic

/- Open at its pinned type. `isSome_getElem?` identifies the proposition
`c[i]?.isSome = true` with the index domain `dom c i`. Lawful lookup gives
their equivalence. At the base universes the original equality is equivalent
to propositional extensionality for decidable propositions, as proved by
`OmegaChecks.InitBoundaries.OptionalIndex.isSomeIffDecidablePropExt`.
The same extensionality suffices at every container, index and element universe. -/

port_native_records GetElem
port_definition Array.instGetElemNatLtSize

port_definition List.instGetElemNatLtLength
port_definition List.getElem_cons_drop._f
port_proof List.getElem_cons_drop

port_definition decidableGetElem? with_native_code
port_definition outOfBounds with_native_code
attribute [never_extract] Omega.outOfBounds
port_definition GetElem?.match_1 with_native_code
port_definition GetElem?.getElem!._default with_native_code
port_native_records GetElem?
port_definition instGetElem?OfGetElemOfDecidable with_native_code
attribute [instance 100] Omega.instGetElem?OfGetElemOfDecidable

port_definition Fin.instGetElemFinVal with_native_code with_pinned_visibility

port_proof getElem_congr by_constructive_casts
port_proof getElem_congr_coll by_constructive_casts
port_proof getElem_congr_idx by_constructive_casts

port_private_declaration List.getElem_mem.match_1_1
port_definition List.getElem_mem._f by_constructive_casts
port_proof List.getElem_mem by_constructive_casts

port_definition List.get?Internal._sparseCasesOn_1 with_pinned_visibility
port_definition List.get?Internal.match_1 with_pinned_visibility
port_definition List.get?Internal._f with_pinned_visibility
port_definition List.get?Internal with_pinned_visibility
port_structural_code List.get?Internal on_arg 2
port_definition List.get!Internal._f with_pinned_visibility
port_definition List.get!Internal with_pinned_visibility
port_structural_code List.get!Internal on_arg 3
port_definition List.instGetElem?NatLtLength with_native_code with_pinned_visibility
port_proof List.get?Internal_eq_getElem? by_reflexivity
port_proof List.get!Internal_eq_getElem! by_reflexivity

port_proof GetElem.getElem.congr_simp by_constructive_casts
port_congr_kinds GetElem.getElem.congr_simp

port_proof List.getElem?_eq_getElem by_constructive_casts

port_definition LawfulGetElem.getElem?_def._autoParam
port_definition LawfulGetElem.getElem!_def._autoParam
port_native_records LawfulGetElem
port_proof instLawfulGetElem by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance 100] Omega.instLawfulGetElem
attribute [instance] Omega.Fin.instGetElemFinVal
attribute [instance] Omega.List.instGetElem?NatLtLength
port_private_declaration List.getElem?_eq_none_iff.match_1_1
port_definition List.getElem?_eq_none_iff._f by_constructive_casts
port_proof List.getElem?_eq_none_iff by_constructive_casts
port_proof List.instLawfulGetElemNatLtLength by_constructive_casts
port_proof getElem?_neg by_constructive_casts
port_proof getElem?_pos by_constructive_casts
port_definition Array.instGetElem?NatLtSize with_native_code
port_proof Array.instLawfulGetElemNatLtSize by_constructive_casts
port_proof List.getElem?_eq_none by_constructive_casts
attribute [instance] Omega.List.instLawfulGetElemNatLtLength Omega.Array.instGetElem?NatLtSize
attribute [instance] Omega.Array.instLawfulGetElemNatLtSize

port_proof getElem!_pos by_constructive_rules

port_proof getElem?_eq_some_iff by_constructive_rules

port_proof getElem?_eq_some_getElem_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof some_getElem_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.getElem_cons_zero by_constructive_rules keeping_private_names with_pinned_visibility

port_proof get_getElem?._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof get_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof getElem?_eq_none_iff from OmegaChecks.InitPort.Alternatives.Indexing by_constructive_rules keeping_private_names
port_alternative_proof none_eq_getElem?_iff from OmegaChecks.InitPort.Alternatives.Indexing by_constructive_rules keeping_private_names

port_proof getElem!_neg by_constructive_rules keeping_private_names with_pinned_visibility

port_definition Lean.Syntax.instGetElemNatTrue with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Lean.Syntax.instGetElemNatTrue

port_proof some_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
