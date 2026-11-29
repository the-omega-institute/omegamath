/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.FindPos
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Omega
import OmegaInit.ByCases
import OmegaInit.Data.String.Lemmas.FindPos

port_alternative_proof String.Slice.Pos.wellFounded_gt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pos.instWellFoundedRelation with_native_code keeping_private_names with_pinned_visibility
port_native_records String.Slice.Pos.Down
port_alternative_proof String.Slice.Pos.wellFounded_lt from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_proof String.Slice.Pos.instWellFoundedRelationDown._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.instWellFoundedRelationDown with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.down with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pos.inner_down by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.Pos.instWellFoundedRelation
attribute [instance] Omega.String.Slice.Pos.instWellFoundedRelationDown
