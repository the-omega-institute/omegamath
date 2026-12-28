/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
import OmegaInit.Data.List.Lemmas
import OmegaInit.PropLemmas
public import OmegaInit.Data.String.Modify
import all OmegaInit.Data.String.Modify
import OmegaInit.Data.String.Lemmas.Basic

/-!
# Lemmas for `Init.Data.String.Modify`

This file contains lemmas for the operations defined in `Init.Data.String.Modify`.

Note that `Init.Data.String.Modify` already proves a few lemmas which are needed immediately.
-/

port_private_declaration String.mapAux._unary.eq_def by_pointwise_recursion keeping_private_names
port_proof String.mapAux._unary.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.mapAux.induct_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.Splits.pastSet by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.Splits.pastModify by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.toList_mapAux by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.toList_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.map_eq_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.map_eq_internal by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.map_id by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.map_map by_constructive_rules keeping_private_names with_pinned_visibility

attribute [cbv_eval] Omega.String.map_eq_internal
port_private_declaration String.map.eq_1 by_reflexivity exposing_proof
port_defeq_tags

/- The pinned simp preprocessor for String.map_eq_empty._simp_1 uses propext.
The equivalence is available above. Its proposition equality is open. -/
port_direct_simp_rules
