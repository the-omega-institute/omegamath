/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Paul Reichert, Robin Arnez
-/
module

prelude
public import OmegaInit.Data.Order.Ord
public import OmegaInit.Data.String.Basic
import OmegaInit.Data.Char.Lemmas
import OmegaInit.Data.String.Lemmas.StringOrder

port_definition String.compare with_native_code keeping_private_names with_pinned_visibility
port_definition String.instOrd with_native_code keeping_private_names with_pinned_visibility
port_proof String.instTransOrd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.instLawfulEqOrd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Char.instTransOrd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Char.instLawfulEqOrd by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.instOrd
attribute [instance] Omega.String.instTransOrd
attribute [instance] Omega.String.instLawfulEqOrd
attribute [instance] Omega.Char.instTransOrd
attribute [instance] Omega.Char.instLawfulEqOrd
