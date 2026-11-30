/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import OmegaInit.Notation
public meta import OmegaInit.Tactics

/- The upstream public meta import Init.Grind.Tactics also exposes the grind tactic grammar.
The strict list notation uses the available foundational tactic and syntax modules. -/
port_definition «term[_]» with_meta_code keeping_private_names with_pinned_visibility
port_definition «term%[_|_]» with_meta_code keeping_private_names with_pinned_visibility

port_private_declaration Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1».expandListLit.match_1 keeping_private_names
port_private_declaration Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1».expandListLit._f keeping_private_names
port_structural_code private Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1».expandListLit on_arg 2 keeping_private_names
port_definition Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1» with_meta_code keeping_private_names with_pinned_visibility

port_private_declaration Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1».expandListLit._sunfold keeping_private_names

/- The pinned compiler emits the partial worker
Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1».expandListLit._unsafe_rec.
The strict executable uses the checked equations of the total expandListLit directly. -/
port_list_literal_syntax

recommended_spelling "nil" for "[]" in [Omega.List.nil, Omega.«term[_]»]
recommended_spelling "singleton" for "[a]" in [Omega.List.cons, Omega.«term[_]»]
