/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Search
import all OmegaInit.Data.String.Slice
import all OmegaInit.Data.String.Pattern.String
import OmegaInit.ByCases
import OmegaInit.Data.String.Lemmas.Pattern.Find.Basic
import OmegaInit.Data.String.Lemmas.Pattern.String.ForwardSearcher
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import all OmegaInit.Data.String.Search
import OmegaInit.Data.Iterators.Lemmas.Consumers.Loop
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Bitwise.Lemmas
import all OmegaInit.Data.String.Basic
import all OmegaInit.Data.String.Lemmas.Pattern.String.ForwardSearcher
import OmegaInit.Data.List.Sublist

port_private_declaration String.Slice.isInfix_toList_iff by_constructive_rules keeping_private_names
port_finite_proof String.Slice.contains_slice_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants
port_alternative_proof String.contains_slice_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_proof String.contains_slice_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.contains_string_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_alternative_proof String.contains_string_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_proof String.contains_string_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.contains_string_eq_internal by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.contains_slice_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.contains_string_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.contains.eq_1 by_reflexivity exposing_proof
port_direct_simp_rules
port_defeq_tags
attribute [cbv_eval] Omega.String.contains_string_eq_internal
