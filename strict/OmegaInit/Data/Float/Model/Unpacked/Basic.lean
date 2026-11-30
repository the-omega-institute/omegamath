/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Sign
public import OmegaInit.Data.Int.Repr
import all OmegaInit.Data.Nat.Bitwise.Lemmas
import all OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.SizeOf

port_inductive Float.Model.UnpackedFloat

port_definition Float.Model.UnpackedFloat.ctorElimType keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat._sizeOf_inst keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.zero.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.notANumber.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.finite.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.infinity.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.noConfusionType keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.noConfusion keeping_private_names with_pinned_visibility
port_definition Float.Model.UnpackedFloat.finite.noConfusion keeping_private_names with_pinned_visibility
port_proof Float.Model.instBEqUnpackedFloat.beq._proof_1 by_constructive_casts
port_proof Float.Model.instBEqUnpackedFloat.beq._proof_2 by_constructive_casts
port_definition Float.Model.instBEqUnpackedFloat.beq._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Float.Model.instBEqUnpackedFloat.beq._sparseCasesOn_4 with_native_code with_pinned_visibility
port_definition Float.Model.instBEqUnpackedFloat.beq._sparseCasesOn_3 with_native_code with_pinned_visibility
port_definition Float.Model.instBEqUnpackedFloat.beq._sparseCasesOn_2 with_native_code with_pinned_visibility
port_definition Float.Model.instBEqUnpackedFloat.beq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.instBEqUnpackedFloat.beq with_native_code keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.notANumber.sizeOf_spec by_constructive_casts
port_proof Float.Model.UnpackedFloat.infinity.sizeOf_spec by_constructive_casts
port_definition Float.Model.UnpackedFloat.zero.noConfusion keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.zero.inj by_constructive_casts
port_definition Float.Model.UnpackedFloat.infinity.noConfusion keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.infinity.inj by_constructive_casts
port_proof Float.Model.UnpackedFloat.finite.inj by_constructive_casts
port_proof Float.Model.UnpackedFloat.finite.sizeOf_spec by_constructive_casts
port_private_declaration Float.Model.instReprUnpackedFloat.repr.match_1 keeping_private_names
port_definition Float.Model.instReprUnpackedFloat.repr with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.instReprUnpackedFloat with_native_code keeping_private_names with_pinned_visibility
port_definition Float.Model.instBEqUnpackedFloat with_native_code keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.zero.sizeOf_spec by_constructive_casts

attribute [instance] Omega.Float.Model.instReprUnpackedFloat
attribute [instance] Omega.Float.Model.instBEqUnpackedFloat

/- Open: UnpackedFloat.infinity.injEq, UnpackedFloat.zero.injEq and
UnpackedFloat.finite.injEq identify propositions by equality. Their pinned
proofs use propositional extensionality. The corresponding inj lemmas
give the forward field equalities. -/

/- Open constructor proposition equalities at their pinned types.
Float.Model.UnpackedFloat.finite.injEq, Float.Model.UnpackedFloat.infinity.injEq,
Float.Model.UnpackedFloat.zero.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
