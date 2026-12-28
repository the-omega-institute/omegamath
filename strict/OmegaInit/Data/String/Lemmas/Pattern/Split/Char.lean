/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.List.SplitOn.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Char
import all OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
import OmegaInit.Data.String.Termination
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap
import OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
import all OmegaInit.Data.String.Lemmas.Pattern.Split.Pred
import OmegaInit.Data.String.Lemmas.Pattern.Char
import OmegaInit.ByCases
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.String.Lemmas.Intercalate
import OmegaInit.Data.List.SplitOn.Lemmas
import OmegaInit.Data.String.Lemmas.Slice

import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import all OmegaInit.Data.String.Search
import all OmegaInit.Data.String.Slice
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.String.Lemmas.Basic

port_finite_proof String.Slice.toList_splitToSubslice_char from OmegaChecks.InitPort.Alternatives.StringTransforms
port_private_finite_proof String.Slice.toList_split_char._simp_1_1
port_finite_proof String.Slice.toList_split_char
port_finite_proof String.toList_split_char
port_finite_proof String.toList_split_intercalate from OmegaChecks.InitPort.Alternatives.StringTransforms
port_finite_proof String.toList_split_intercalate_beq from OmegaChecks.InitPort.Alternatives.StringTransforms
port_finite_proof String.Slice.toList_split_intercalate from OmegaChecks.InitPort.Alternatives.StringTransforms
port_finite_proof String.Slice.toList_split_intercalate_beq from OmegaChecks.InitPort.Alternatives.StringTransforms

namespace Omega.String.Slice

set_option backward.privateInPublic true in
@[expose] private noncomputable def splitOnChar (c : Omega.Char) {s : Omega.String.Slice}
    (first curr : s.Pos) (le : Omega.LE.le first curr) : Omega.List s.Subslice :=
  splitOnBool (fun x => Omega.BEq.beq x c) first curr le

set_option backward.privateInPublic true in
private theorem splitCharEq {c : Omega.Char} {s : Omega.String.Slice}
    (f curr : s.Pos) (hle : Omega.LE.le f curr) :
    Omega.Eq (splitOnChar c f curr hle) (splitOnBool (fun x => Omega.BEq.beq x c) f curr hle) :=
  Omega.Eq.refl _

set_option backward.privateInPublic true in
public theorem Pattern.Model.split_char_eq_split_beq : type_of% @splitCharEq := @splitCharEq

attribute [cbv_eval] Pattern.Model.split_char_eq_split_beq
end Omega.String.Slice

/- String.Slice.toList_splitToSubslice_char, String.Slice.toList_split_char, String.toList_split_char,
String.Slice.toList_split_intercalate, String.Slice.toList_split_intercalate_beq,
String.toList_split_intercalate and String.toList_split_intercalate_beq use the
unrestricted Std.Iter.toList in their original types. Here each call uses a finite
searcher (InitBoundaries.Collector.limitedOmniscienceFromCollector).

String.Slice.Pattern.Model.split_char_eq_split_beq specializes the model to the
one-character test. Its original type calls the generic splitter, whose positive
match equation implies weak excluded middle (InitInventory.SplitPositive.weakEMOfPositive). -/
