/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro, Markus Himmel
-/
module

prelude
import OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.ByteArray.Basic
import all OmegaInit.Data.String.Decode
public import OmegaInit.Data.String.Decode
public import OmegaInit.Data.String.Defs
import OmegaInit.Data.ByteArray.Lemmas
import OmegaInit.Data.Char.Lemmas
public import OmegaInit.Data.Char.Basic
import OmegaInit.ByCases
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Omega

port_definition ByteArray.utf8Decode?.go.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.utf8Decode?.go._unary._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.utf8Decode?.go._unary with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.utf8Decode?.go with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.utf8Decode?._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.utf8Decode? with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.utf8Decode?.go._unary.eq_def by_pointwise_recursion with_pinned_visibility
port_proof ByteArray.utf8Decode?.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.utf8Decode?.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.utf8Decode?_utf8Encode from OmegaChecks.InitPort.Alternatives.UTF8.Decode by_constructive_rules keeping_private_names
port_alternative_proof String.Internal.toArray._proof_1 from OmegaChecks.InitPort.Alternatives.UTF8.Decode by_constructive_rules keeping_private_names
port_definition String.Internal.toArray with_native_code keeping_private_names with_pinned_visibility
port_definition String.toList with_native_code keeping_private_names with_pinned_visibility
port_definition String.instLT with_native_code keeping_private_names with_pinned_visibility
port_definition String.decidableLT with_native_code keeping_private_names with_pinned_visibility
port_definition String.le with_native_code keeping_private_names with_pinned_visibility
port_definition String.instLE with_native_code keeping_private_names with_pinned_visibility
port_proof String.decLE._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.decLE with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof String.toList_ofList from OmegaChecks.InitPort.Alternatives.UTF8 by_constructive_rules
port_alternative_proof String.ofList_toList from OmegaChecks.InitPort.Alternatives.UTF8 by_constructive_rules
port_proof String.toList_injective by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.ext by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.String.instLT
attribute [instance] Omega.String.decidableLT
attribute [instance] Omega.String.instLE
attribute [instance] Omega.String.decLE
