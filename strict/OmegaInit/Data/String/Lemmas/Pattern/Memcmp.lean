/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Pattern.Basic
import all OmegaInit.Data.String.Pattern.Basic
import OmegaInit.Data.ByteArray.Lemmas
import OmegaInit.ByCases
import OmegaInit.Data.Nat.MinMax

port_private_declaration String.Slice.Pattern.Internal.memcmpStr.go.eq_def by_pointwise_recursion keeping_private_names
port_alternative_proof String.Slice.Pattern.Internal.memcmpStr_eq_true_iff from OmegaChecks.InitPort.Alternatives.StringSearch by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice.eq_1 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice_eq_true_iff._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration String.Slice.Pattern.Internal.memcmpSlice_eq_true_iff._proof_1_5 by_constructive_rules keeping_private_names
port_proof String.Slice.Pattern.Internal.memcmpSlice_eq_true_iff by_constructive_rules keeping_private_names with_pinned_visibility
