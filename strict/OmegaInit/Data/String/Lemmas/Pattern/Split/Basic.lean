/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Lemmas.Pattern.Basic
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Search
import all OmegaInit.Data.String.Slice
import all OmegaInit.Data.String.Search
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.String.Termination
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.ByCases
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.Iterators.Lemmas.Basic
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap
import OmegaInit.Data.String.Lemmas.IsEmpty

port_proof String.split_eq_split_toSlice by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pattern.Model.splitFromSteps.match_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.splitFromSteps._f by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Model.splitFromSteps by_constructive_rules keeping_private_names
port_private_declaration String.Slice.splitToSubslice.eq_1 by_reflexivity exposing_proof
port_private_declaration String.Slice.Pattern.Model.SplitIterator.toList_eq_splitFromSteps.match_1_3 by_constructive_rules keeping_private_names
port_private_finite_proof String.Slice.Pattern.Model.SplitIterator.toList_eq_splitFromSteps
port_private_finite_proof String.Slice.Pattern.Model.toList_splitToSubslice_eq_splitFromSteps
port_finite_proof String.Slice.toList_splitToSubslice_of_isEmpty from OmegaChecks.InitPort.Alternatives.StringTransforms
port_finite_proof String.Slice.toList_split_eq_splitToSubslice
port_finite_proof String.Slice.toList_split_of_isEmpty
port_finite_proof String.toList_split_empty

namespace Omega.String.Slice

open Pattern Pattern.Model

set_option backward.privateInPublic true in
private def splitAtEnd {ρ : Type} (pat : ρ) [PatternModel pat] [StrictPatternModel pat]
    {s : Omega.String.Slice} (first : s.Pos) (le : Omega.LE.le first s.endPos) : Omega.List s.Subslice :=
  .cons (s.subslice first s.endPos le) .nil

set_option backward.privateInPublic true in
private noncomputable def splitFromLawfulSearcher {ρ : Type} (pat : ρ) [PatternModel pat] [StrictPatternModel pat]
    {σ : Omega.String.Slice → Type} [ToForwardSearcher pat σ]
    [∀ s, Omega.Std.Iterator (σ s) Omega.Id (SearchStep s)]
    [∀ s, Omega.Std.Iterators.Finite (σ s) Omega.Id] [LawfulToForwardSearcherModel pat]
    (s : Omega.String.Slice) (_ : Omega.LE.le s.startPos s.startPos) : Omega.List s.Subslice :=
  Pattern.Model.splitFromSteps s.startPos (Omega.Std.Iter.Total.toList ⟨ToForwardSearcher.toSearcher pat s⟩)

/- The terminal position and a known finite, lawful searcher each determine a constructive
specialization of the model. The unrestricted splitter together with its positive match
equation implies weak excluded middle by OmegaChecks.InitInventory.SplitPositive.weakEMOfPositive. -/
private theorem splitEndPosProof {ρ : Type} {pat : ρ} [PatternModel pat] [StrictPatternModel pat]
    {s : Omega.String.Slice} {firstRejected : s.Pos} :
    Eq (splitAtEnd pat firstRejected (Omega.String.Slice.Pos.le_endPos _))
      (.cons (s.subslice firstRejected s.endPos (Omega.String.Slice.Pos.le_endPos _)) .nil) := Eq.refl _

public theorem Pattern.Model.split_endPos :
    type_of% (private_decl% @Omega.String.Slice.splitEndPosProof) := @splitEndPosProof

private theorem splitToModelProof {ρ : Type} (pat : ρ) [PatternModel pat]
    [StrictPatternModel pat] {σ : Omega.String.Slice → Type} [ToForwardSearcher pat σ]
    [∀ s, Omega.Std.Iterator (σ s) Omega.Id (SearchStep s)]
    [∀ s, Omega.Std.Iterators.Finite (σ s) Omega.Id] [LawfulToForwardSearcherModel pat]
    (s : Omega.String.Slice) :
    Eq (Omega.Std.Iter.Total.toList ⟨s.splitToSubslice pat⟩)
      (splitFromLawfulSearcher pat s (Omega.Nat.le_refl _)) :=
  Pattern.Model.toList_splitToSubslice_eq_splitFromSteps s

public theorem Pattern.toList_splitToSubslice_eq_modelSplit :
    type_of% (private_decl% @Omega.String.Slice.splitToModelProof) := @splitToModelProof

end Omega.String.Slice

port_private_declaration String.Slice.Pattern.Model.splitFromSteps.eq_1 by_reflexivity exposing_proof
port_private_declaration String.Slice.Pattern.Model.splitFromSteps.eq_2 by_reflexivity exposing_proof
port_private_declaration String.Slice.Pattern.Model.splitFromSteps.eq_3 by_reflexivity exposing_proof
port_private_declaration String.Slice.split.eq_1 by_reflexivity exposing_proof
port_defeq_tags

port_direct_simp_rules
attribute [cbv_eval] Omega.String.Slice.Pattern.toList_splitToSubslice_eq_modelSplit

/- Original-type boundaries at this definition site.

String.Slice.Pattern.Model.split and split_eq_of_isLongestMatchAt together imply weak
excluded middle (OmegaChecks.InitInventory.SplitPositive.weakEMOfPositive).
The original types of split_endPos, split_eq_next_of_not_matchesAt,
split_eq_of_not_matchesAt and split.congr_simp refer to that unrestricted splitter.
The endpoint and both negative equations admit a one-suffix function which fails the
positive equation (SplitPositive.endAndMissAllowIncorrectSplit).

String.toList_split_empty, String.Slice.toList_splitToSubslice_of_isEmpty,
String.Slice.toList_split_eq_splitToSubslice and String.Slice.toList_split_of_isEmpty
use the unrestricted Std.Iter.toList in their original types. These four theorems use
the finiteness evidence already supplied by their callers. A total collector agreeing
on all finite iterators decides limited omniscience
(OmegaChecks.InitBoundaries.Collector.limitedOmniscienceFromCollector). The original toList_splitToSubslice_eq_modelSplit
mentions both unrestricted operations, and has a specialization for a lawful searcher. -/
