/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Operations.Mul
public import OmegaInit.Data.Float.Model.Unpacked.Operations.Div
public import OmegaInit.Data.Nat.Bitwise.Lemmas

port_proof Float.Model.UnpackedFloat.ofScientific._proof_3 by_constructive_casts
port_proof Float.Model.UnpackedFloat.ofScientific._proof_1 by_constructive_casts
port_proof Float.Model.UnpackedFloat.ofScientific._proof_2 by_constructive_casts
port_proof Float.Model.UnpackedFloat.ofScientific._proof_4 by_constructive_casts
port_proof Float.Model.UnpackedFloat.ofScientific._proof_5 by_constructive_casts
port_definition Float.Model.UnpackedFloat.ofScientific with_native_code keeping_private_names with_pinned_visibility

/- Open: ofScientific._simp_1 equates 0 < n with n ≠ 0 as propositions.
Its pinned proof uses propext. Nat.pos_iff_ne_zero gives the equivalence. -/
