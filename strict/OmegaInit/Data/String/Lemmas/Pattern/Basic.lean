/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Pattern.Basic
public import OmegaInit.Data.String.Slice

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

port_native_records String.Slice.Pattern.Model.LawfulForwardPatternModel
attribute [instance] Omega.String.Slice.Pattern.Model.LawfulForwardPatternModel.toLawfulForwardPattern
port_native_records String.Slice.Pattern.Model.LawfulBackwardPatternModel
attribute [instance] Omega.String.Slice.Pattern.Model.LawfulBackwardPatternModel.toLawfulBackwardPattern

namespace Omega.String.Slice.Pattern.Model
/-- Compute the position selected by a lawful forward matcher for this language. -/
@[expose] public def matchAtOfLawful? {ρ : Type} (pat : ρ) [PatternModel pat] [ForwardPattern pat]
    [LawfulForwardPatternModel pat] {s : String.Slice} (p : s.Pos) : Option s.Pos :=
  p.skip? pat

/-- Compute the position selected by a lawful backward matcher for this language. -/
@[expose] public def revMatchAtOfLawful? {ρ : Type} (pat : ρ) [PatternModel pat] [BackwardPattern pat]
    [LawfulBackwardPatternModel pat] {s : String.Slice} (p : s.Pos) : Option s.Pos :=
  p.revSkip? pat
end Omega.String.Slice.Pattern.Model

/- String.Slice.Pattern.Model.matchAt? and String.Slice.Pattern.Model.revMatchAt?
   Matching the official success condition for every PatternModel decides every proposition.
   The reductions are OmegaChecks.InitInventory.StringPatterns.decidableOfForwardResult and
   decidableOfBackwardResult. For lawful forward and backward instances, the matching
   positions are computed by matchAtOfLawful? and revMatchAtOfLawful?. The literal
   types of the following TakeDrop.Basic theorems mention the general selectors.
   String.Slice.Pattern.Model.Pos.skip?_eq_matchAt?
   String.Slice.Pattern.Model.Pos.revSkip?_eq_revMatchAt?
   String.Slice.Pattern.Model.Pos.skipWhile_eq
   String.Slice.Pattern.Model.Pos.revSkipWhile_eq -/

port_defeq_tags
