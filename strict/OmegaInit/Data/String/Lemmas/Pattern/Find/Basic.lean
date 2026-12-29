/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
import all OmegaInit.Data.String.Slice
import all OmegaInit.Data.String.Search
import OmegaInit.Data.Iterators.Lemmas.Consumers.Loop
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.String.Lemmas.Basic
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.Int.OfNat

port_proof String.contains_eq_contains_toSlice by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.find?_eq_find?_toSlice by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.find?_eq_find?_toSlice by_constructive_rules keeping_private_names with_pinned_visibility
port_finite_proof String.Slice.isSome_find? from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants
port_proof String.Slice.find?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pos.find?_eq_find?_sliceFrom by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.find?_eq_some_iff.match_1_2 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.find?_eq_some_iff._proof_1_7 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_private_declaration String.Slice.Pattern.Model.find?_eq_some_iff._proof_1_8 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Slice.Pattern.Model.find?_eq_some_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants
port_alternative_proof String.Slice.Pattern.Model.find?_eq_none_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.contains_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.Model.contains_eq_true_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pattern.Model.posFind?_eq_none_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.Pattern.Model.posFind?_eq_some_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Invariants by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.LawfulToForwardSearcherModel.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_congr_kinds String.Slice.Pattern.Model.LawfulToForwardSearcherModel.congr_simp

port_private_declaration String.Slice.find?.eq_1 by_reflexivity exposing_proof
port_private_declaration String.Slice.contains.eq_1 by_reflexivity exposing_proof
port_defeq_tags

/- The named equivalence find?_eq_none_iff is available above. Its simp helper
String.Slice.find?_eq_none_iff._simp_1 requires an equality between the propositions
`s.find? pat = none` and `s.contains pat = false`. A constructive proof is open. -/
port_direct_simp_rules
