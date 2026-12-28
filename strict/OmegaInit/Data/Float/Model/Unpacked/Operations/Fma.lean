/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Round
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Bitwise.Lemmas

port_definition Float.Model.UnpackedFloat.fma.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.fma._sparseCasesOn_3 with_native_code with_pinned_visibility
port_definition Float.Model.UnpackedFloat.fma._sparseCasesOn_4 with_native_code with_pinned_visibility
port_definition Float.Model.UnpackedFloat.fma.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.fma with_native_code keeping_private_names with_pinned_visibility
