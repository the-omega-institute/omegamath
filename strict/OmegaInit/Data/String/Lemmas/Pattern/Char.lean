/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.String.Search
import all OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Pattern.Char
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Lemmas.Pattern.Pred
import all OmegaInit.Data.String.Slice
import all OmegaInit.Data.String.Pattern.Char
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.String.Lemmas.Basic
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Omega
import OmegaInit.Data.String.Lemmas.FindPos

port_definition String.Slice.Pattern.Model.Char.instPatternModelChar with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.Char.instStrictPatternModelChar by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.Pattern.Model.Char.instPatternModelChar
attribute [instance] Omega.String.Slice.Pattern.Model.Char.instStrictPatternModelChar

/- These public theorem types refer to the general language selectors
String.Slice.Pattern.Model.matchAt? or revMatchAt?. For the character instances,
the lawful skip operation computes the same position. Its equality with the
sealed official selector requires a proof. The original types remain open.
String.Slice.Pattern.Model.Char.matchAt?_eq
String.Slice.Pattern.Model.Char.matchAt?_eq_matchAt?_beq
String.Slice.Pattern.Model.Char.revMatchAt?_eq
String.Slice.Pattern.Model.Char.revMatchAt?_eq_revMatchAt?_beq
-/

port_proof String.Slice.Pattern.Model.Char.instNoPrefixPatternModelChar by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.Char.isMatch_iff.match_1_4 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.Char.isMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.Char.isMatch_iff_isMatch_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.Char.isLongestMatch_iff_isLongestMatch_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.Char.isLongestMatchAt_iff_isLongestMatchAt_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.Model.Char.isValidSearchFrom_iff_isValidSearchFrom_beq from OmegaChecks.InitPort.Alternatives.StringPattern.Models by_constructive_rules keeping_private_names
port_finite_proof String.Slice.Pattern.Model.Char.instLawfulToForwardSearcherModelCharDefaultForwardSearcherForallBoolBeq from OmegaChecks.InitPort.Alternatives.StringPattern.Searchers
port_proof String.Slice.Pattern.Model.Char.isLongestMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.Char.isLongestMatchAt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.Char.matchesAt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_finite_proof String.Slice.contains_char_eq_contains_beq
port_finite_proof String.Slice.find?_char_eq_find?_beq
port_finite_proof String.Slice.Pos.find?_char_eq_find?_beq

attribute [instance] Omega.String.Slice.Pattern.Model.Char.instNoPrefixPatternModelChar
attribute [instance] Omega.String.Slice.Pattern.Model.Char.instLawfulToForwardSearcherModelCharDefaultForwardSearcherForallBoolBeq
