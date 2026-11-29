/-
Copyright (c) 2023 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module
prelude
public import OmegaInit.Prelude
public import OmegaInit.WF
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.Lemmas
import OmegaInit.PropLemmas
import OmegaInit.Data.Subtype.Basic

port_proof wfParam.eq_1 by_reflexivity

port_proof List.pmap._proof_1
port_proof List.pmap._proof_2
port_definition List.pmap.match_1 with_native_code with_pinned_visibility
port_definition List.pmap._f
port_definition List.pmap
port_structural_code List.pmap on_arg 5
port_proof List.attach._proof_1
port_definition List.attachWith with_native_code with_pinned_visibility
port_definition List.attach with_native_code with_pinned_visibility
port_definition List.unattach with_native_code with_pinned_visibility
port_proof List.attachWith_cons by_reflexivity
port_definition List.attach_cons.match_1 with_native_code with_pinned_visibility
port_alternative_proof List.attachWith_eq_map_attach from OmegaChecks.InitPort.Alternatives.ListAttach
port_alternative_proof List.length_attachWith from OmegaChecks.InitPort.Alternatives.ArrayAttachments
port_alternative_proof List.unattach_attachWith from OmegaChecks.InitPort.Alternatives.ArrayAttachments

port_proof List.attachWith.eq_1 by_reflexivity
port_proof List.attach.eq_1 by_reflexivity
port_proof List.map_pmap by_constructive_rules
port_proof List.pmap.eq_1 by_reflexivity
port_proof List.pmap.eq_2 by_reflexivity
port_proof List.pmap_congr_left by_constructive_rules
port_proof List.pmap_eq_map_attach by_constructive_rules
port_proof List.pmap_eq_map by_constructive_rules
port_proof List.attach_map_val by_constructive_rules
port_proof List.attach_map_subtype_val by_constructive_rules
port_proof List.mem_attach by_constructive_rules
port_proof List.mem_pmap by_constructive_rules
