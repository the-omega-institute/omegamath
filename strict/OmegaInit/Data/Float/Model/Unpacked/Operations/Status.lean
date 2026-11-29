/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Bitwise.Lemmas

port_definition Float.Model.UnpackedFloat.isNaN._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isNaN.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isNaN with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isInf._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isInf.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isInf with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isFinite.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.isFinite with_native_code keeping_private_names with_pinned_visibility
