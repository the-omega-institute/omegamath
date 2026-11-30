/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Pattern.Pred
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Search
import all OmegaInit.Data.String.Slice
import all OmegaInit.Data.String.Pattern.Pred
import all OmegaInit.Data.String.Search
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.String.Lemmas.Basic
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.PropLemmas
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Omega
import OmegaInit.Data.String.Lemmas.FindPos

port_definition String.Slice.Pattern.Model.CharPred.instPatternModelForallCharBool with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.Model.CharPred.Decidable.instPatternModelForallCharPropOfDecidablePred with_native_code keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.CharPred.instStrictPatternModelForallCharBool by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.CharPred.Decidable.instStrictPatternModelForallCharProp by_constructive_rules keeping_private_names with_pinned_visibility

/- These public theorem types refer to the general language selectors
String.Slice.Pattern.Model.matchAt? or revMatchAt?. For the predicate instances,
the lawful skip operation computes the same position. Its equality with the
sealed official selector requires a proof. The original types remain open.
String.Slice.Pattern.Model.CharPred.matchAt?_eq
String.Slice.Pattern.Model.CharPred.revMatchAt?_eq
String.Slice.Pattern.Model.CharPred.Decidable.matchAt?_eq
String.Slice.Pattern.Model.CharPred.Decidable.matchAt?_eq_matchAt?_decide
String.Slice.Pattern.Model.CharPred.Decidable.revMatchAt?_eq
String.Slice.Pattern.Model.CharPred.Decidable.revMatchAt?_eq_revMatchAt?_decide
-/

port_proof String.Slice.Pattern.Model.CharPred.instNoPrefixPatternModelForallCharBool by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.CharPred.isMatch_iff.match_1_4 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.CharPred.isMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.CharPred.isLongestMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.Model.CharPred.instLawfulForwardPatternModelForallCharBool from OmegaChecks.InitPort.Alternatives.StringPattern.Models by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.CharPred.instLawfulToForwardSearcherModelForallCharBoolDefaultForwardSearcher by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.CharPred.isLongestMatchAt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.CharPred.matchesAt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_finite_proof String.Slice.contains_prop_eq_contains_decide
port_finite_proof String.Slice.find?_prop_eq_find?_decide
port_finite_proof String.Slice.Pos.find?_prop_eq_find?_decide

attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.instPatternModelForallCharBool
attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.instStrictPatternModelForallCharBool
attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.instNoPrefixPatternModelForallCharBool
attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.instLawfulForwardPatternModelForallCharBool
attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.instLawfulToForwardSearcherModelForallCharBoolDefaultForwardSearcher
attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.Decidable.instPatternModelForallCharPropOfDecidablePred
attribute [instance] Omega.String.Slice.Pattern.Model.CharPred.Decidable.instStrictPatternModelForallCharProp
