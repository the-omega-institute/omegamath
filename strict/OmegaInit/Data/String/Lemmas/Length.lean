/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
import OmegaInit.Data.List.Lemmas
import OmegaInit.PropLemmas
public import OmegaInit.Data.String.Length
public import OmegaInit.Data.String.Modify
import OmegaInit.Data.String.Lemmas.Modify
import OmegaInit.Data.String.Lemmas.Intercalate

port_private_declaration String.length_eq_zero_iff._simp_1_1 by_constructive_rules keeping_private_names
port_proof String.length_eq_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.length_join._simp_1_1 by_constructive_rules keeping_private_names
port_proof String.length_join by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.length_map._simp_1_1 by_constructive_rules keeping_private_names
port_proof String.length_map by_constructive_rules keeping_private_names with_pinned_visibility

/- The pinned simp preprocessor for String.length_eq_zero_iff._simp_1 uses propext.
The equivalence is available above. Its proposition equality is open. -/
port_direct_simp_rules
