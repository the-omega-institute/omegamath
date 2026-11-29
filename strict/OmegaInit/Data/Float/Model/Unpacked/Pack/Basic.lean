/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Basic
public import OmegaInit.Data.Float.Model.Format.Basic
public import OmegaInit.Data.Nat.Bitwise
public import OmegaInit.Omega
public import OmegaInit.Data.BitVec.Lemmas
public import OmegaInit.Data.BitVec.Bootstrap
import OmegaInit.Data.Nat.Lemmas

port_definition Float.Model.UnpackedFloat.packComponents with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.packedNaN with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.packedZero with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.unpackMantissa with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.unpackSign with_native_code keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.unpack._proof_4 by_constructive_casts
port_definition Float.Model.UnpackedFloat.unpackExponent with_native_code keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.unpack._proof_3 by_constructive_casts
port_definition Float.Model.UnpackedFloat.unpack with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.packedInfinity with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.pack.match_1 with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Float.Model.UnpackedFloat.unpack._simp_1 by_reflexivity
port_definition Float.Model.UnpackedFloat.pack with_native_code keeping_private_names with_pinned_visibility

/- Open: unpack._simp_2 equates bitvector positivity with disequality as
propositions. Its pinned proof uses propext. The constructive equivalence is
BitVec.pos_iff_ne_zero, and unpack._proof_3 supplies the required implication. -/
