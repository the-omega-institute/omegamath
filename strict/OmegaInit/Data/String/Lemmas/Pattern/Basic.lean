/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Pattern.Basic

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

port_defeq_tags
