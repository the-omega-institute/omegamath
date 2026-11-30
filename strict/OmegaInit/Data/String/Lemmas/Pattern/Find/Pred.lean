/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.String.Lemmas.Splits
import all OmegaInit.Data.String.Slice
import all OmegaInit.Data.String.Search
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.Data.String.Lemmas.Pattern.Find.Basic
import OmegaInit.Data.String.Lemmas.Pattern.Pred
import OmegaInit.Data.String.Lemmas.Basic
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.String.Termination
import OmegaInit.Data.String.Lemmas.Iterate

import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.String.OrderInstances

/- The pinned statements select the default forward-search loop, which is unrestricted
for arbitrary patterns. At these Boolean and decidable predicates, the forward searcher
is finite. Each named proof uses that particular iterator's termination witness. -/
port_finite_proof String.Slice.contains_bool_eq from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.contains_bool_eq from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.contains_prop_eq_contains_decide
port_finite_proof String.contains_prop_eq from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Slice.find?_bool_eq_some_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_bool_eq_some_iff._proof_1
port_finite_proof String.find?_bool_eq_some_iff
port_finite_proof String.Slice.find?_bool_eq_some_iff_splits
port_finite_proof String.find?_bool_eq_some_iff_splits
port_finite_proof String.find?_prop_eq_find?_decide
port_finite_proof String.find?_prop_eq_some_iff
port_finite_proof String.find?_prop_eq_some_iff_splits
port_finite_proof String.Slice.Pos.find?_bool_eq_none_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_bool_eq_none_iff
port_finite_proof String.Slice.Pos.find?_bool_eq_none_iff_of_splits
port_finite_proof String.Pos.find?_bool_eq_none_iff_of_splits
port_finite_proof String.Slice.Pos.find?_bool_eq_some_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_bool_eq_some_iff
port_finite_proof String.Slice.Pos.find?_bool_eq_some_iff_splits
port_finite_proof String.Pos.find?_bool_eq_some_iff_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_prop_eq_find?_decide
port_finite_proof String.Pos.find?_prop_eq_none_iff
port_finite_proof String.Slice.Pos.find?_prop_eq_none_iff_of_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_prop_eq_none_iff_of_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_prop_eq_some_iff
port_finite_proof String.Slice.Pos.find?_prop_eq_some_iff_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_prop_eq_some_iff_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Slice.contains_prop_eq
port_finite_proof String.Slice.find?_prop_eq_some_iff
port_finite_proof String.Slice.find?_prop_eq_some_iff_splits
port_finite_proof String.Slice.Pos.find?_prop_eq_none_iff
port_finite_proof String.Slice.Pos.find?_prop_eq_some_iff

attribute [cbv_eval, simp] Omega.String.Slice.contains_bool_eq
attribute [simp] Omega.String.Slice.contains_prop_eq Omega.String.contains_bool_eq Omega.String.contains_prop_eq
