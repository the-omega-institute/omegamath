/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.Attach
import all OmegaInit.Data.Array.Basic
import OmegaInit.BinderNameHint
import all OmegaInit.Data.List.Attach
import OmegaInit.Data.List.Control
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.List.Monadic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.List.ToArray
import OmegaInit.Data.Bool
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Control.Lawful.Basic

port_alternative_proof Array.map_toList_inj from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.mapM_pure from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.idRun_mapM by_constructive_casts

port_alternative_proof Array.anyM_pure from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.allM_pure from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.filterMapM.eq_1 by_reflexivity
port_alternative_proof Array.filterM_congr from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.filterMapM_congr from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.flatMapM_congr from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.filterRevM_congr from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldlM_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.forM_append from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.findM?_pure from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.findSomeM?_pure from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.forM_congr from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.mapM_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.forIn'_map from OmegaChecks.InitPort.Alternatives.MonadicLists

port_definition Array.foldlM_attachWith.match_1 with_native_code with_pinned_visibility
port_definition Array.foldlM_filterMap.match_1 with_native_code with_pinned_visibility
port_definition Array.foldlM_unattach.match_1 with_native_code with_pinned_visibility
port_definition Array.forIn'_eq_foldlM.match_1 with_native_code with_pinned_visibility
port_alternative_proof Array.foldrM_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.forIn'_pure_yield_eq_foldl from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.forIn_pure_yield_eq_foldl from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.idRun_forIn'_yield_eq_foldl from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.idRun_forIn_yield_eq_foldl from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.forIn_map by_constructive_casts
port_proof Array.forM_map by_constructive_casts
port_alternative_proof Array.mapM_subtype from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.mapM_unattach by_constructive_casts
port_proof Array.mapM_wfParam by_constructive_casts
port_alternative_proof Array.filterMapM_subtype from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.filterMapM_unattach by_constructive_casts
port_alternative_proof Array.filterMapM_wfParam from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.flatMapM_subtype from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.flatMapM_unattach by_constructive_casts
port_alternative_proof Array.flatMapM_wfParam from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldlM_attachWith from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldrM_attachWith from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldlM_unattach from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldrM_unattach from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldlM_wfParam from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldrM_wfParam from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldlM_filter from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldlM_filterMap from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldrM_filter from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.foldrM_filterMap from OmegaChecks.InitPort.Alternatives.MonadicLists

/- At their official types, Array.foldlM_subtype, Array.foldrM_subtype and
Array.forIn'_congr imply function extensionality (InitInventory.Traversal).
The following general laws remain open for arbitrary lawful monads:

* Array.forIn'_eq_foldlM, Array.forIn_eq_foldlM, Array.forIn'_yield_eq_foldlM,
  Array.forIn_yield_eq_foldlM.
* Array.mapM_append, Array.mapM_eq_foldlM_push.
* List.filterM_toArray, List.filterM_toArray', Array.toList_filterM,
  List.filterRevM_toArray, List.filterRevM_toArray', Array.toList_filterRevM.
* List.filterMapM_toArray, List.filterMapM_toArray', Array.toList_filterMapM,
  List.flatMapM_toArray, Array.toList_flatMapM.

For each of filterM, filterRevM, filterMapM and flatMapM the two conversion
directions are equivalent at the full pinned types. For each filter, fixing
the endpoint by an equality hypothesis is also equivalent to the default
endpoint (InitInventory.Traversal.MonadicCollectionEquations). -/
