/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Control.Lawful
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Option.Lemmas
import all OmegaInit.Data.Option.Instances
import all OmegaInit.Data.Array.Bootstrap
import all OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.Data.Option.List
import OmegaInit.PropLemmas

port_proof Option.mem_toArray by_constructive_casts
port_proof Option.forIn'_toArray._proof_1 by_constructive_casts
port_alternative_proof Option.forIn'_toArray from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.forIn_toArray from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.foldlM_toArray from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.foldrM_toArray from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.foldl_toArray from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.foldr_toArray from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.toList_toArray by_constructive_casts
port_proof Option.toArray_toList by_constructive_casts
port_alternative_proof Option.toArray_filter from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.toArray_bind from OmegaChecks.InitPort.Alternatives.Option
port_alternative_proof Option.toArray_join from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.toArray_map by_constructive_casts
port_alternative_proof Option.toArray_min from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.size_toArray_le by_constructive_casts
port_proof Option.size_toArray by_constructive_casts
port_proof Option.toArray_eq_empty_iff by_constructive_casts
port_proof Option.toArray_eq_singleton_iff by_constructive_casts
port_proof Option.size_toArray_eq_zero_iff by_constructive_casts
port_proof Option.size_toArray_eq_one_iff by_constructive_casts

attribute [simp] Omega.Option.forIn'_toArray Omega.Option.forIn_toArray Omega.Option.foldlM_toArray
  Omega.Option.foldrM_toArray Omega.Option.foldl_toArray Omega.Option.foldr_toArray
  Omega.Option.toList_toArray Omega.Option.toArray_toList

/- The pinned simp rules for mem_toArray, size_toArray_le, toArray_eq_empty_iff,
toArray_eq_singleton_iff and size_toArray_eq_one_iff produce proposition equalities
using propext. -/

/- Option.size_toArray_choice_eq_one forces a selector with the type of Option.choice
to return some a at each inhabited type. Extracting a yields Classical.choice, as
proved by OmegaChecks.InitBoundaries.OptionSelector.fromArraySize. -/
