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
import all OmegaInit.Data.String.Search
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.String.Lemmas.Pattern.Find.Basic
import OmegaInit.Data.String.Lemmas.Pattern.Char
import OmegaInit.Data.String.Lemmas.Basic
import OmegaInit.Data.String.Lemmas.Order
import OmegaInit.Data.String.Termination
import OmegaInit.Data.String.Lemmas.Iterate

import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.String.OrderInstances

/- Each character defines a finite forward searcher. The pinned statements use
the general default loop, while these 17 named theorems select its finite traversal. -/
port_finite_proof String.Slice.contains_char_eq from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.contains_char_eq from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.contains_char_eq_contains_beq
port_finite_proof String.find?_char_eq_find?_beq
port_finite_proof String.Slice.find?_char_eq_some_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_char_eq_some_iff._proof_1
port_finite_proof String.find?_char_eq_some_iff
port_finite_proof String.Slice.find?_char_eq_some_iff_splits
port_finite_proof String.find?_char_eq_some_iff_splits
port_finite_proof String.Pos.find?_char_eq_find?_beq
port_finite_proof String.Slice.Pos.find?_char_eq_none_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_char_eq_none_iff
port_finite_proof String.Slice.Pos.find?_char_eq_none_iff_not_mem_of_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_char_eq_none_iff_not_mem_of_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Slice.Pos.find?_char_eq_some_iff from OmegaChecks.InitPort.Alternatives.StringPattern.Find
port_finite_proof String.Pos.find?_char_eq_some_iff
port_finite_proof String.Slice.Pos.find?_char_eq_some_iff_splits
port_finite_proof String.Pos.find?_char_eq_some_iff_splits from OmegaChecks.InitPort.Alternatives.StringPattern.Find

attribute [simp] Omega.String.Slice.contains_char_eq
attribute [simp, cbv_eval] Omega.String.contains_char_eq
