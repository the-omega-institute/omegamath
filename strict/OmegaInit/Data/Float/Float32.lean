/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Float
public import OmegaInit.Data.Float.Model.Float32
import OmegaInit.SizeOf

port_native_records Float32
port_definition Float32.ctorIdx keeping_private_names with_pinned_visibility
port_definition Float32.noConfusionType keeping_private_names with_pinned_visibility
port_definition Float32.noConfusion keeping_private_names with_pinned_visibility
port_definition Float32.ofModel.noConfusion keeping_private_names with_pinned_visibility
port_definition Float32._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Float32._sizeOf_inst keeping_private_names with_pinned_visibility
port_definition Float32.nan with_native_code keeping_private_names with_pinned_visibility
port_definition Float32.inf with_native_code keeping_private_names with_pinned_visibility
port_definition Float32.ofBits with_native_code keeping_private_names with_pinned_visibility
port_definition Float32.toBits with_native_code keeping_private_names with_pinned_visibility
port_proof Float32.ofModel.inj by_constructive_casts
port_proof Float32.ofModel.sizeOf_spec by_constructive_casts
port_proof instNonemptyFloat32 by_constructive_casts
port_proof instDecidableEqFloat32.decEq._proof_1 by_constructive_casts
port_proof instDecidableEqFloat32.decEq._proof_3 by_constructive_casts
port_definition instDecidableEqFloat32.decEq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqFloat32.decEq with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqFloat32 with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.instDecidableEqFloat32
attribute [instance] Omega.instNonemptyFloat32

/- Open: Float32.ofModel.injEq equates two propositions. Its pinned proof uses
propext. Float32.ofModel.inj gives injectivity of the model constructor. -/
