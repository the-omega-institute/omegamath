/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Joachim Breitner
-/
module

prelude
public meta import OmegaInit.Prelude
public import OmegaInit.Data.Array.Basic
public import OmegaInit.WFTactics
import OmegaInit.Data.List.BasicAux
import OmegaInit.Data.Nat.Internal.Linear
meta import OmegaInit.MetaTypes
import OmegaInit.Data.Nat.Lemmas

port_alternative_proof Array.sizeOf_lt_of_mem from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_alternative_proof Array.sizeOf_get from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_proof Array.sizeOf_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array._aux_Init_Data_Array_Mem___macroRules_tacticDecreasing_trivial_1 with_meta_code keeping_private_names with_pinned_visibility
port_definition Array.tacticArray_get_dec with_meta_code keeping_private_names with_pinned_visibility
port_definition Array._aux_Init_Data_Array_Mem___macroRules_Array_tacticArray_mem_dec_1 with_meta_code keeping_private_names with_pinned_visibility
port_definition Array._aux_Init_Data_Array_Mem___macroRules_Array_tacticArray_get_dec_1 with_meta_code keeping_private_names with_pinned_visibility
port_definition Array.tacticArray_mem_dec with_meta_code keeping_private_names with_pinned_visibility
port_definition Array._aux_Init_Data_Array_Mem___macroRules_tacticDecreasing_trivial_2 with_meta_code keeping_private_names with_pinned_visibility

port_termination_tactics

/- The generated helper Array.sizeOf_getElem._simp_1 states equality with True.
Its pinned proof uses eq_true, which requires propext. The original size bound
is available as Array.sizeOf_getElem and through the decreasing tactics. -/
