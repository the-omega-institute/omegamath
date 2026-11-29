/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Array.Subarray
public import OmegaInit.Data.Slice.Operations
public import OmegaInit.Data.ToString.Extra
import all OmegaInit.Data.Range.Polymorphic.Basic
import OmegaInit.Omega.Constraint
import OmegaInit.Omega.LinearCombo
import OmegaInit.Omega.Int
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order

port_native_records SubarrayIterator
attribute [unbox] Omega.SubarrayIterator
port_definition SubarrayIterator.ctorIdx with_native_code with_pinned_visibility
port_definition SubarrayIterator.noConfusionType with_pinned_visibility
port_definition SubarrayIterator.noConfusion with_pinned_visibility
port_definition SubarrayIterator.mk.noConfusion with_pinned_visibility
port_definition SubarrayIterator._sizeOf_1 with_pinned_visibility
port_definition SubarrayIterator._sizeOf_inst with_pinned_visibility
attribute [instance] Omega.SubarrayIterator._sizeOf_inst
port_proof SubarrayIterator.mk.sizeOf_spec by_reflexivity
attribute [simp] Omega.SubarrayIterator.mk.sizeOf_spec
port_grind_pattern SubarrayIterator.mk.sizeOf_spec
port_proof SubarrayIterator.mk.inj

/- SubarrayIterator.mk.injEq asks for equality of the two propositions. The
pinned proof uses propositional extensionality. SubarrayIterator.mk.inj proves
the implication for equal iterator records. -/

port_definition SubarrayIterator.step.match_1 with_native_code with_pinned_visibility
port_private_declaration SubarrayIterator.step._proof_3 by_constructive_rules keeping_private_names
port_proof SubarrayIterator.step._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration SubarrayIterator.step._proof_5 by_constructive_rules keeping_private_names
port_proof SubarrayIterator.step._proof_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition SubarrayIterator.step with_native_code with_pinned_visibility
attribute [inline] Omega.SubarrayIterator.step
port_proof instIteratorSubarrayIteratorId._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition instIteratorSubarrayIteratorId with_native_code with_pinned_visibility
attribute [instance] Omega.instIteratorSubarrayIteratorId
port_proof instIteratorSubarrayIteratorId.eq_1
port_private_declaration SubarrayIterator.instFinitelessRelation._proof_1 by_constructive_rules keeping_private_names
port_private_declaration SubarrayIterator.instFinitelessRelation._proof_2 keeping_private_names from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_private_declaration SubarrayIterator.instFinitelessRelation keeping_private_names
port_proof SubarrayIterator.instFinite by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.SubarrayIterator.instFinite
port_definition Subarray.instToIterator with_native_code with_pinned_visibility
attribute [inline] Omega.Subarray.instToIterator
port_alternative_definition instIteratorLoopSubarrayIteratorIdOfMonad from OmegaChecks.InitPort.Alternatives.FiniteLoop
attribute [instance] Omega.instIteratorLoopSubarrayIteratorIdOfMonad Omega.Subarray.instToIterator
port_definition instForInSubarrayOfMonad with_native_code with_pinned_visibility
attribute [instance] Omega.instForInSubarrayOfMonad
port_definition Subarray.forIn with_native_code with_pinned_visibility

attribute [inline] Omega.Subarray.forIn

namespace Omega

@[expose, coe] public def Subarray.copy {α : Type u} (s : Subarray α) : Array α :=
  Std.Slice._finiteToArray s

@[simp] public theorem Subarray.copy_eq_toArray {α : Type u} {s : Subarray α} :
    Eq s.copy (Std.Slice._finiteToArray s) := Eq.refl _

/- The pinned grind pattern for Subarray.sliceToArray_eq_toArray starts with
Std.Slice.toArray on arbitrary iterators. The finite operation below computes
the same concrete subarray, while the generic pattern head is unavailable. -/
public theorem Subarray.sliceToArray_eq_toArray {α : Type u} {s : Subarray α} :
    Eq (Std.Slice._finiteToArray s) (Std.Slice._finiteToArray s) := Eq.refl _

@[irreducible] public def Array.ofSubarray {α : Type u} (s : Subarray α) : Array α :=
  Std.Slice._finiteToArray s

end Omega

port_definition instCoeSubarrayArray with_native_code with_pinned_visibility
port_alternative_definition Array.instAppendSubarray from OmegaChecks.InitPort.Alternatives.IteratorSlice
attribute [instance] Omega.instCoeSubarrayArray Omega.Array.instAppendSubarray
port_private_declaration SubarrayIterator.step.match_1.eq_1 keeping_private_names
port_private_declaration SubarrayIterator.step.match_1.splitter keeping_private_names
port_proof SubarrayIterator.step.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_definition Array.Subarray.repr from OmegaChecks.InitPort.Alternatives.IteratorSlice
port_definition Array.instReprSubarray with_native_code with_pinned_visibility
port_alternative_definition Array.instToStringSubarray from OmegaChecks.InitPort.Alternatives.IteratorSlice
attribute [instance] Omega.Array.instReprSubarray Omega.Array.instToStringSubarray

port_defeq_tags
