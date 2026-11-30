/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Pattern.Basic
public import OmegaInit.Data.String.Lemmas.Splits
public import OmegaInit.Data.Iterators.Consumers.Collect
import all OmegaInit.Data.String.Pattern.Basic
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.String.Lemmas.IsEmpty
public import OmegaInit.Data.String.Lemmas.Basic
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.String.Termination
import OmegaInit.Data.Order.Lemmas
import OmegaInit.ByCases
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.String.Lemmas.FindPos

port_native_records String.Slice.Pattern.Model.PatternModel
port_prop_record String.Slice.Pattern.Model.StrictPatternModel
port_proof String.Slice.Pattern.Model.not_matches_empty by_constructive_rules keeping_private_names with_pinned_visibility

port_prop_record String.Slice.Pattern.Model.IsMatch
port_proof String.Slice.Pattern.Model.isMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_prop_record String.Slice.Pattern.Model.IsRevMatch
port_proof String.Slice.Pattern.Model.isRevMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_prop_record String.Slice.Pattern.Model.IsLongestMatch
port_proof String.Slice.Pattern.Model.isLongestMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_prop_record String.Slice.Pattern.Model.IsLongestRevMatch
port_proof String.Slice.Pattern.Model.isLongestRevMatch_iff by_constructive_rules keeping_private_names with_pinned_visibility

/- `IsMatch.exists_isLongestMatch`, `IsRevMatch.exists_isLongestRevMatch`,
   `matchesAt_iff_exists_isMatch`, and `revMatchesAt_iff_exists_isRevMatch` each
   imply excluded middle for an arbitrary proposition `P`. On a one-character
   slice the language accepting the empty string or `P` always has an empty
   match. Its longest match distinguishes `P` from `¬ P` in either direction.
   The four implications replay against the pinned theorem types in StringLongestCheck. -/

port_native_records String.Slice.Pattern.Model.LawfulForwardPatternModel
attribute [instance] Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel.toLawfulForwardPattern
port_native_records String.Slice.Pattern.Model.LawfulBackwardPatternModel
attribute [instance] Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel.toLawfulBackwardPattern

/- String.Slice.Pattern.Model.matchAt? and String.Slice.Pattern.Model.revMatchAt?
   Matching the official success condition for every PatternModel decides every proposition.
   The reductions are OmegaChecks.InitInventory.StringPatterns.decidableOfForwardResult and
   decidableOfBackwardResult. For lawful forward and backward instances, the matching
   positions are computed by String.Slice.Pos.skip? and String.Slice.Pos.revSkip?.
   With a supplied selector, matchAt?_eq_some_iff and revMatchAt?_eq_some_iff
   each imply excluded middle for all propositions. The failure specifications
   matchAt?_eq_none_iff and revMatchAt?_eq_none_iff each imply weak excluded
   middle, ∀ P, ¬P ∨ ¬¬P. StringLongestCheck compares the complete pinned
   statements with the selector abstracted, then replays each implication.
   The following TakeDrop.Basic theorems retain the sealed model selectors in their
   public types. A proof relates the lawful skip implementation to those selectors.
   String.Slice.Pattern.Model.Pos.skip?_eq_matchAt?
   String.Slice.Pattern.Model.Pos.revSkip?_eq_revMatchAt?
   String.Slice.Pattern.Model.Pos.skipWhile_eq
   String.Slice.Pattern.Model.Pos.revSkipWhile_eq -/

port_prop_record String.Slice.Pattern.Model.IsLongestMatchAt
port_prop_record String.Slice.Pattern.Model.MatchesAt
port_private_declaration String.Slice.Pattern.Model.matchesAt_iff_exists_isLongestMatchAt.match_1_1 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.matchesAt_iff_exists_isLongestMatchAt by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.isLongestMatchAt_iff.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.isLongestMatchAt_iff.match_1_3 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.isLongestMatchAt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_prop_record String.Slice.Pattern.Model.NoPrefixPatternModel
port_private_declaration String.Slice.Pattern.Model.isMatch_iff_exists_splits.match_1_1 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.isMatch_iff_exists_splits by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.isLongestMatch_iff_isMatch by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.NoPrefixPatternModel.of_length_toList_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_prop_record String.Slice.Pattern.Model.IsLongestRevMatchAt
port_prop_record String.Slice.Pattern.Model.RevMatchesAt
port_private_declaration String.Slice.Pattern.Model.revMatchesAt_iff_exists_isLongestRevMatchAt.match_1_1 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.revMatchesAt_iff_exists_isLongestRevMatchAt by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.isLongestRevMatchAt_iff.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.isLongestRevMatchAt_iff.match_1_3 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.isLongestRevMatchAt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_prop_record String.Slice.Pattern.Model.NoSuffixPatternModel
port_private_declaration String.Slice.Pattern.Model.isRevMatch_iff_exists_splits.match_1_1 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.isRevMatch_iff_exists_splits by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.isLongestRevMatch_iff_isRevMatch by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.NoSuffixPatternModel.of_length_toList_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_inductive String.Slice.Pattern.Model.IsLongestMatchAtChain
port_proof String.Slice.Pattern.Model.IsLongestMatchAtChain.le by_constructive_rules keeping_private_names with_pinned_visibility
port_inductive String.Slice.Pattern.Model.IsLongestRevMatchAtChain
port_proof String.Slice.Pattern.Model.IsLongestRevMatchAtChain.le by_constructive_rules keeping_private_names with_pinned_visibility
port_inductive String.Slice.Pattern.Model.IsValidRevSearchFrom
port_inductive String.Slice.Pattern.Model.IsValidSearchFrom

namespace Omega.String.Slice.Pattern.Model

public class LawfulToForwardSearcherModel {ρ : Type} (pat : ρ) [PatternModel pat]
    {σ : Omega.String.Slice → Type} [ToForwardSearcher pat σ]
    [∀ s, Omega.Std.Iterator (σ s) Omega.Id (SearchStep s)]
    [∀ s, Omega.Std.Iterators.Finite (σ s) Omega.Id] : Prop where
  isValidSearchFrom_toList (s : Omega.String.Slice) :
    IsValidSearchFrom pat s.startPos
      (Omega.Std.Iter.Total.toList ⟨ToForwardSearcher.toSearcher pat s⟩)

end Omega.String.Slice.Pattern.Model
port_proof String.Slice.Pattern.Model.IsMatch.ne_startPos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.IsLongestMatch.ne_startPos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.IsLongestMatchAt.lt by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pattern.Model.not_matchesAt_endPos from OmegaChecks.InitPort.Alternatives.StringSearch by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.IsLongestMatchAt.matchesAt by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.isLongestMatch_of_eq by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom._proof_1_2 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom._proof_1_3 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Model.isLongestMatchAt_iff_isLongestMatchAt_ofSliceFrom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Model.matchesAt_iff_matchesAt_ofSliceFrom by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags
