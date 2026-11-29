/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module
prelude
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Nat.MinMax
public import OmegaInit.Data.ByteArray.Basic
import OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Array.Extract
import OmegaInit.Data.List.ToArray
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Omega

port_proof List.toByteArray_append by_constructive_casts

port_proof ByteArray.fastAppend_eq_copySlice by_reflexivity
attribute [defeq] Omega.ByteArray.fastAppend_eq_copySlice

port_proof ByteArray.toList_data_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.data_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.size_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof ByteArray.data_extract from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules
port_proof ByteArray.size_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.getElem_extract_aux by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.getElem_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof ByteArray.extract_zero_size from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules
port_proof ByteArray.extract_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof ByteArray.extract_append_eq_right from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules
port_proof List.data_toByteArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.size_toByteArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_toByteArray._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_toByteArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.getElem_append_left by_constructive_rules keeping_private_names with_pinned_visibility


port_alternative_proof ByteArray.extract_same from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules

port_proof ByteArray.empty_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.size_empty by_constructive_rules keeping_private_names with_pinned_visibility

attribute [simp] Omega.ByteArray.data_extract
attribute [simp] Omega.ByteArray.extract_zero_size
attribute [simp] Omega.ByteArray.extract_same
attribute [simp] Omega.List.toByteArray_append
attribute [simp] Omega.ByteArray.toList_data_append
attribute [simp] Omega.ByteArray.data_append
attribute [simp] Omega.ByteArray.size_empty
attribute [simp] Omega.List.data_toByteArray
attribute [simp] Omega.List.size_toByteArray
attribute [simp] Omega.ByteArray.empty_append
attribute [simp] Omega.ByteArray.size_append
attribute [simp] Omega.ByteArray.getElem_append_left
attribute [simp] Omega.List.getElem_toByteArray
attribute [simp] Omega.ByteArray.size_extract
