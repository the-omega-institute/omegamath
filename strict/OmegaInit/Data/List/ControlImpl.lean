/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.List.Impl

port_definition List.flatMapMTR.match_1 with_native_code with_pinned_visibility
port_private_declaration List.flatMapM.match_1.splitter
port_proof List.flatMapM.match_1.congr_eq_1
port_proof List.flatMapM.match_1.congr_eq_2
port_alternative_proof List.flatMapM.loop.eq_def from OmegaChecks.InitPort.Alternatives.MonadicLists.Folds
port_proof List.flatMapM.loop.induct_unfolding by_constructive_casts
port_definition List.flatMapMTR.loop._f with_pinned_visibility
port_definition List.flatMapMTR.loop with_pinned_visibility
port_structural_code List.flatMapMTR.loop on_arg 6
port_proof List.flatMapMTR.loop.eq_1 by_reflexivity
port_proof List.flatMapMTR.loop.eq_2 by_reflexivity
port_private_declaration List.flatMapMTR.match_1.splitter
port_proof List.flatMapMTR.loop.eq_def by_constructive_casts
port_definition List.flatMapMTR with_native_code with_pinned_visibility
port_proof List.flatMapM_eq_flatMapMTR by_reflexivity
attribute [csimp] Omega.List.flatMapM_eq_flatMapMTR
port_proof List.flatMapMTR.eq_1 by_reflexivity
port_proof List.flatMapM.eq_1 by_reflexivity exposing_proof
