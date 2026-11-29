/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module
prelude
public import OmegaInit.Data.ByteArray.Basic

port_proof List.toByteArray_append by_constructive_casts
attribute [simp] Omega.List.toByteArray_append

port_proof ByteArray.fastAppend_eq_copySlice by_reflexivity
attribute [defeq] Omega.ByteArray.fastAppend_eq_copySlice
