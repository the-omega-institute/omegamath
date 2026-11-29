/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.ToString.Basic
public import OmegaInit.Data.Float.Model.Float
import OmegaInit.SizeOf

port_native_records Float
port_definition Float.ctorIdx keeping_private_names with_pinned_visibility
port_definition Float.noConfusionType keeping_private_names with_pinned_visibility
port_definition Float.noConfusion keeping_private_names with_pinned_visibility
port_definition Float.ofModel.noConfusion keeping_private_names with_pinned_visibility
port_definition Float._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Float._sizeOf_inst keeping_private_names with_pinned_visibility
port_definition Float.nan with_native_code keeping_private_names with_pinned_visibility
port_definition Float.inf with_native_code keeping_private_names with_pinned_visibility
port_definition Float.ofBits with_native_code keeping_private_names with_pinned_visibility
port_definition Float.toBits with_native_code keeping_private_names with_pinned_visibility
port_proof Float.ofModel.inj by_constructive_casts
port_proof Float.ofModel.sizeOf_spec by_constructive_casts
port_proof instNonemptyFloat by_constructive_casts
port_proof instDecidableEqFloat.decEq._proof_1 by_constructive_casts
port_proof instDecidableEqFloat.decEq._proof_3 by_constructive_casts
port_definition instDecidableEqFloat.decEq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqFloat.decEq with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqFloat with_native_code keeping_private_names with_pinned_visibility

port_definition Float.beq with_native_code keeping_private_names with_pinned_visibility
port_definition instBEqFloat with_native_code keeping_private_names with_pinned_visibility
port_definition UInt64.toFloat with_native_code keeping_private_names with_pinned_visibility
port_definition instInhabitedFloat with_native_code keeping_private_names with_pinned_visibility

@[extern "omega_word_Float_toString"]
public opaque Omega.Float.toString : Omega.Float → Omega.String :=
  fun _ => Omega.String.instInhabited.default

port_definition instToStringFloat with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Float._sizeOf_inst Omega.instDecidableEqFloat Omega.instNonemptyFloat
attribute [instance] Omega.instBEqFloat Omega.instToStringFloat Omega.instInhabitedFloat

/- Open: Float.ofModel.injEq equates two propositions. Its pinned proof uses
propext. Float.ofModel.inj gives injectivity of the model constructor. -/
