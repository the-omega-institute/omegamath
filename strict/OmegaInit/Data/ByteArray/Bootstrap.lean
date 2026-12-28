/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.List.Basic
import OmegaInit.Core

port_proof ByteArray.data_push by_reflexivity
port_definition ByteArray.append with_native_code
port_proof ByteArray.toList_data_append' by_reflexivity
port_proof ByteArray.ext by_constructive_casts
port_proof Array.push.eq_1 by_reflexivity exposing_proof
port_proof List.toByteArray.eq_1 by_reflexivity exposing_proof
port_proof List.toByteArray.loop.eq_def by_constructive_casts exposing_proof
port_proof List.toByteArray.match_1.congr_eq_1 by_constructive_casts exposing_proof
port_proof List.toByteArray.match_1.congr_eq_2 by_constructive_casts exposing_proof
port_proof List.toByteArray.loop.induct_unfolding by_constructive_casts exposing_proof
port_alternative_proof List.toList_data_toByteArray from OmegaChecks.InitPort.Alternatives.ByteBootstrap
port_proof List.toByteArray_append' by_constructive_casts

port_equation_metadata List.toByteArray.loop.induct_unfolding

attribute [defeq] Omega.Array.push.eq_1 Omega.ByteArray.data_push Omega.List.toByteArray.eq_1
attribute [simp] Omega.ByteArray.data_push Omega.ByteArray.toList_data_append' Omega.List.toList_data_toByteArray
