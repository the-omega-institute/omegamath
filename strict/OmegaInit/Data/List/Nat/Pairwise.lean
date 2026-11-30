/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, James Gallicchio
-/
module

prelude
public import OmegaInit.GetElem
import OmegaInit.Data.BEq
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.Pairwise
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.List.TakeDrop
public import OmegaInit.Data.List.FinRange
public import OmegaInit.Data.List.Find

port_proof List.map_getElem_sublist._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_getElem_sublist by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.pairwise_lt_finRange by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.nodup_finRange by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.pairwise_le_finRange by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.sublist_eq_map_getElem from OmegaChecks.InitPort.Alternatives.ListNat by_constructive_rules keeping_private_names
port_private_declaration List.Nodup.idxOf_getElem.match_1_1 by_constructive_rules keeping_private_names
port_proof List.Nodup.idxOf_getElem by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.sublist_eq_map_getElem._simp_1_5 by_reflexivity
port_defeq_tags
port_direct_simp_rules
