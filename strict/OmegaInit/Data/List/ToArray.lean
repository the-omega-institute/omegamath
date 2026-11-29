/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.List.Monadic
import all OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.Find
import OmegaInit.Data.List.Control
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.Nat.Lemmas

port_proof Array.findSomeM?.eq_1 by_reflexivity
port_proof Array.findSome?.eq_1 by_reflexivity
port_proof Array.find?.eq_1 by_reflexivity
port_proof List.append_toArray by_constructive_casts
port_proof Array.forM.eq_1 by_reflexivity
port_proof List.foldlM_toArray by_constructive_casts
port_alternative_proof List.forIn'_toArray from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof List.forIn_toArray from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof List.forM_toArray' from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof List.forM_toArray by_constructive_casts

port_proof Array.forIn'.loop.eq_1 by_reflexivity
port_proof Array.forIn'.loop.eq_2 by_reflexivity
port_alternative_proof List.find?_toArray from OmegaChecks.InitPort.Alternatives.List
port_alternative_proof List.findSome?_toArray from OmegaChecks.InitPort.Alternatives.List

port_proof Array.swap_def._proof_1 by_constructive_casts
port_proof Array.swap_def by_constructive_casts
port_proof List.push_toArray by_constructive_casts

port_proof List.push_append_toArray by_constructive_rules keeping_private_names with_pinned_visibility

/- Open. On a singleton, List.findM?_toArray and List.findSomeM?_toArray
compare two complete reader functions (MonadicTraversal.SingletonSearch).
List.findRevM?_toArray is equivalent to List.findM?_eq_findSomeM?
(MonadicTraversal.ReverseSearch.predicateIff).

List.zipWithMAux_toArray_zero and List.zipWithM_toArray require the corresponding
two-element traversals to agree in every lawful monad. MonadicZip.pairOfAccumulatorConversion
retains the starting array prefix and pairOfArrayConversion takes an empty prefix. -/

/- The pinned backward_defeq registration of the private Array.eraseIdxIfInBounds.eq_1
requires definitional equality with the array erasure body in Init.Data.List.ToArray.
The strict kernel rejects the reflexivity term for this equation at that defining site. -/
