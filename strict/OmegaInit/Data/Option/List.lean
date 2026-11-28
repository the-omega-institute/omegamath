/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
import all OmegaInit.Data.List.Control
import all OmegaInit.Data.Option.Instances
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Bool
public import OmegaInit.Control.Lawful.Basic
import OmegaInit.PropLemmas
import OmegaInit.Data.List.Lemmas

port_proof Option.mem_toList by_constructive_casts
port_proof Option.forIn'_toList._proof_1 by_constructive_casts
port_proof Option.forIn'_toList by_constructive_casts
port_proof Option.forIn_toList by_constructive_casts
port_proof Option.foldlM_toList by_constructive_casts
port_alternative_proof Option.foldrM_toList from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.foldl_toList by_constructive_casts
port_proof Option.foldr_toList by_constructive_casts
port_alternative_proof Option.pairwise_toList from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.head?_toList by_constructive_casts
port_proof Option.toList_filter by_constructive_casts
port_proof Option.toList_bind by_constructive_casts
port_proof Option.toList_join by_constructive_casts
port_proof Option.toList_map by_constructive_casts
port_alternative_proof Option.toList_min from OmegaChecks.InitPort.Alternatives.Option
port_proof Option.length_toList by_constructive_casts
port_proof Option.length_toList_le by_constructive_casts
port_proof Option.toList_eq_nil_iff by_constructive_casts
port_proof Option.toList_eq_singleton_iff by_constructive_casts
port_proof Option.length_toList_eq_zero_iff by_constructive_casts
port_proof Option.length_toList_eq_one_iff by_constructive_casts

attribute [simp] Omega.Option.forIn'_toList Omega.Option.forIn_toList Omega.Option.foldlM_toList
  Omega.Option.foldrM_toList Omega.Option.foldl_toList Omega.Option.foldr_toList Omega.Option.head?_toList

/- The pinned simp rules for mem_toList, pairwise_toList, length_toList_le,
toList_eq_nil_iff, toList_eq_singleton_iff and length_toList_eq_one_iff produce
proposition equalities. Their generated rewrite proofs use propext. -/

/- Open: Option.length_toList_choice_eq_one states that (Option.choice α).toList.length = 1
for every inhabited type α. This forces a selector with the pinned type of Option.choice to
return some a at each inhabited type, giving Classical.choice by extracting a.
OmegaChecks.InitBoundaries.OptionSelector.fromListLength proves this implication. -/
