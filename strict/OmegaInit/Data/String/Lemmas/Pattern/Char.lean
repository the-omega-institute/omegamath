/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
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
