/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Basic
import all OmegaInit.Data.String.Basic
import OmegaInit.Data.ByteArray.Lemmas
import OmegaInit.Data.Nat.MinMax

port_proof String.empty_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.push_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.singleton_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility

/- The three pinned simp preprocessors turn the equivalence or negation into an
equality of propositions, using propext. The original theorems are available above. -/
