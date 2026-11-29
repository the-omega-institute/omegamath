/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.LawfulHashable
import all OmegaInit.Data.String.Slice
import OmegaInit.Data.String.Lemmas.Slice

port_proof String.hash_eq by_reflexivity with_pinned_visibility
port_proof String.Slice.hash_eq by_reflexivity with_pinned_visibility
port_proof String.Slice.instLawfulHashable by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.Slice.instLawfulHashable
