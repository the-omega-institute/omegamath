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
import OmegaInit.Data.Nat.Bitwise.Basic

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
attribute [local instance 100] Omega.instGetElem?OfGetElemOfDecidable

port_definition Fin.instGetElemFinVal with_native_code with_pinned_visibility

port_proof getElem_congr by_constructive_casts
port_proof getElem_congr_coll by_constructive_casts
port_proof getElem_congr_idx by_constructive_casts

port_private_declaration List.getElem_mem.match_1_1
port_definition List.getElem_mem._f by_constructive_casts
port_proof List.getElem_mem by_constructive_casts

port_definition List.get?Internal._sparseCasesOn_1 with_pinned_visibility using_constructor_bit Omega.Nat._consMask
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

port_definition LawfulGetElem.getElem?_def._autoParam with_meta_code with_pinned_visibility
port_definition LawfulGetElem.getElem!_def._autoParam with_meta_code with_pinned_visibility
port_native_records LawfulGetElem
port_proof instLawfulGetElem by_constructive_rules keeping_private_names with_pinned_visibility
attribute [local instance 100] Omega.instLawfulGetElem
attribute [local instance] Omega.Fin.instGetElemFinVal
attribute [local instance] Omega.List.instGetElem?NatLtLength
port_private_declaration List.getElem?_eq_none_iff.match_1_1
port_definition List.getElem?_eq_none_iff._f by_constructive_casts
port_proof List.getElem?_eq_none_iff by_constructive_casts
port_proof List.instLawfulGetElemNatLtLength by_constructive_casts
port_proof getElem?_neg by_constructive_casts
port_proof getElem?_pos by_constructive_casts
port_definition Array.instGetElem?NatLtSize with_native_code
port_proof Array.instLawfulGetElemNatLtSize by_constructive_casts
port_proof List.getElem?_eq_none by_constructive_casts
attribute [local instance] Omega.List.instLawfulGetElemNatLtLength Omega.Array.instGetElem?NatLtSize
attribute [local instance] Omega.Array.instLawfulGetElemNatLtSize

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
attribute [local instance] Omega.Lean.Syntax.instGetElemNatTrue

port_proof some_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.getInternal_eq_getElem by_reflexivity with_pinned_visibility

port_proof Array.get!Internal.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.get!Internal_eq_getElem! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getInternal.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Fin.instGetElem?FinVal with_native_code keeping_private_names with_pinned_visibility
port_proof Fin.getElem!_fin by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.getElem?_fin by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.getElem_fin by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instLawfulGetElemValOfNat by_constructive_rules keeping_private_names with_pinned_visibility
port_definition GetElem.ctorIdx keeping_private_names with_pinned_visibility
port_definition GetElem.noConfusionType keeping_private_names with_pinned_visibility
port_definition GetElem.noConfusion keeping_private_names with_pinned_visibility
port_definition GetElem.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition GetElem?.ctorIdx keeping_private_names with_pinned_visibility
port_definition GetElem?.noConfusionType keeping_private_names with_pinned_visibility
port_definition GetElem?.noConfusion keeping_private_names with_pinned_visibility
port_definition GetElem?.mk.noConfusion keeping_private_names with_pinned_visibility
port_proof List.getElem_cons_drop_succ_eq_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.none_eq_getElem?_iff from OmegaChecks.InitPort.Alternatives.Indexing by_constructive_rules keeping_private_names
port_proof decidableGetElem?.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof getElem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof of_getElem?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof of_getElem_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof outOfBounds_eq_default by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.GetElem?.toGetElem
attribute [instance 100] Omega.instGetElem?OfGetElemOfDecidable Omega.instLawfulGetElem
attribute [instance] Omega.Fin.instGetElemFinVal Omega.Fin.instGetElem?FinVal Omega.Fin.instLawfulGetElemValOfNat Omega.List.instGetElemNatLtLength
attribute [instance] Omega.List.instGetElem?NatLtLength Omega.List.instLawfulGetElemNatLtLength Omega.Array.instGetElemNatLtSize Omega.Array.instGetElem?NatLtSize
attribute [instance] Omega.Array.instLawfulGetElemNatLtSize Omega.Lean.Syntax.instGetElemNatTrue

port_direct_simp_rules

port_defeq_tags

port_grind_pattern getElem?_pos
port_grind_pattern getElem?_neg
port_grind_pattern getElem!_pos
port_grind_pattern getElem!_neg
port_grind_pattern get_getElem?
port_grind_pattern Fin.getElem_fin
port_grind_pattern Fin.getElem?_fin
port_grind_pattern Fin.getElem!_fin
port_grind_pattern List.getElem_cons_zero
port_grind_pattern List.getElem_cons_succ
port_grind_pattern List.getElem_mem
port_grind_pattern List.getElem?_eq_none

port_definition «term__[_]'_» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term__[_]_!» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term__[_]_?» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term__[_]» with_meta_code keeping_private_names with_pinned_visibility
port_index_syntax

recommended_spelling "getElem" for "xs[i]" in [Omega.GetElem.getElem, Omega.«term__[_]»]
recommended_spelling "getElem" for "xs[i]'h" in [Omega.GetElem.getElem, Omega.«term__[_]'_»]
recommended_spelling "getElem?" for "xs[i]?" in [Omega.GetElem?.getElem?, Omega.«term__[_]_?»]
recommended_spelling "getElem!" for "xs[i]!" in [Omega.GetElem?.getElem!, Omega.«term__[_]_!»]

port_proof dite.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility

public section
namespace Omega.dite
export _root_.dite (congr_simp)
end Omega.dite
