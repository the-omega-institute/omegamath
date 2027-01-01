/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem
import OmegaInit.Data.List.Attach
public import OmegaInit.Data.Array.Basic
import all OmegaInit.Data.Array.DecidableEq
import all OmegaInit.Data.Nat.Basic
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.WF

/-!
The pinned unsafe workers have independent machine-word endpoints.

* `ByteArray.forInUnsafe.loop` reads at `i` whenever `i < sz`.
* `ByteArray.foldlMUnsafe.fold` reads at `i` whenever `i != stop`, including when
  incrementing the cursor will wrap around the machine word.

For an empty array with cursor zero and endpoint one, the pinned logical
bodies supply the impossible bound from `lcProof`. Both observed bytes
reduce to a `False.rec` and fail conversion to each of the 256 byte literals.
Abstracting the bound at every occurrence in either public reduction reconstructs
the observed byte under precisely `0 < 0`. The extracted proof of `(0 < 0) → False`
checks as a safe theorem. Keeping the original `lcProof` in that proof fails the
same kernel check.
The native workers call `lean_byte_array_uget` with an erased bound proof.
That primitive requires an in-bounds address.

Both unsafe function types admit closed total implementations. In
`OmegaChecks.InitBoundaries.ByteArrayReads`, `forIn_eq_on_read_domain` and
`fold_eq_on_read_domain` prove that all extensions of the same in-bounds reader
give identical actions throughout their respective read domains. Preserving the
public stop-one reduction on the empty array requires a closed proof of False
as the major premise of the same recursor in the strict kernel.
ByteArrayReads.eliminateEmptyRead maps that premise to the full type of sorryAx.
-/

port_definition ByteArray.get._auto_1
port_definition ByteArray.get.match_1 with_native_code
port_definition ByteArray.get with_native_code
port_definition ByteArray.instGetElemNatUInt8LtSize with_native_code
attribute [local instance] Omega.ByteArray.instGetElemNatUInt8LtSize

@[extern "omega_word_ByteArray_hash"]
public protected opaque Omega.ByteArray.hash (a : @& Omega.ByteArray) : Omega.UInt64 :=
  Omega.instInhabitedUInt64.default

port_definition ByteArray.instHashable with_native_code keeping_private_names with_pinned_visibility

port_definition ByteArray.instAppend with_native_code with_pinned_visibility
attribute [local instance] Omega.ByteArray.instAppend
port_proof ByteArray.append_eq by_reflexivity

port_definition ByteArray.get!.match_1 with_native_code
port_definition ByteArray.get! with_native_code with_pinned_visibility
port_proof ByteArray.toList.loop._unary._proof_1 by_constructive_casts
port_definition ByteArray.toList.loop._unary by_constructive_casts
port_definition ByteArray.toList.loop with_pinned_visibility
port_definition ByteArray.toList with_pinned_visibility

port_definition ByteArray.copySlice with_native_code with_pinned_visibility
port_definition ByteArray.fastAppend with_native_code with_pinned_visibility
port_proof ByteArray.fastAppend.eq_1 by_reflexivity exposing_proof
port_alternative_proof ByteArray.fastAppend_eq from OmegaChecks.InitPort.Alternatives.ByteArray

/- `ByteArray.append_eq_fastAppend` equates the two complete functions.
`OmegaChecks.InitBoundaries.PublicAlgorithmEquations.ofByteCopy` proves equivalence
to `ByteCopyChunks`. The pointwise result `ByteArray.fastAppend_eq` is available.
The full function equality remains open. -/

port_definition ByteArray.extract with_native_code keeping_private_names with_pinned_visibility

port_proof ByteArray.ext_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_definition ByteArray.set._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.set.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.set with_native_code keeping_private_names with_pinned_visibility

port_private_declaration ByteArray.foldlM._proof_1 using
  fun _ _ bound _ before contra => contra (Omega.Nat.lt_of_lt_of_le before bound)
port_proof ByteArray.foldlM._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.foldlM.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.foldlM.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.foldlM.loop keeping_private_names with_pinned_visibility
port_structural_code ByteArray.foldlM.loop on_arg 8 keeping_private_names
port_proof ByteArray.forIn._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.foldlM with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.foldl with_native_code keeping_private_names with_pinned_visibility

/- Open constructor proposition equalities at their pinned types.
ByteArray.Iterator.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition ByteArray.beq with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.copySlice.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ByteArray.decEq._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.decEq with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.findFinIdx?.loop._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.findFinIdx?.loop with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.findFinIdx? with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.findFinIdx?.loop.eq_def by_pointwise_recursion with_pinned_visibility
port_proof ByteArray.findIdx?.loop._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.findIdx?.loop with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.findIdx? with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.findIdx?.loop.eq_def by_pointwise_recursion with_pinned_visibility
port_definition ByteArray.uget.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.uget._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.uget with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition ByteArray.foldlMUnsafe from OmegaChecks.InitPort.Alternatives.WordFold with_compiled_nat_rec keeping_private_names
port_definition ByteArray.forIn.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.forInUnsafe.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.forIn._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.forIn.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.forIn.loop keeping_private_names with_pinned_visibility
port_structural_code ByteArray.forIn.loop on_arg 6 keeping_private_names
port_definition ByteArray.forIn with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.usize with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition ByteArray.forInUnsafe from OmegaChecks.InitPort.Alternatives.WordForIn with_compiled_nat_rec keeping_private_names
port_definition ByteArray.instBEq with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.instDecidableEq with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.instEmptyCollection with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.instForInUInt8OfMonad with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.instGetElemUSizeUInt8LtNatValToFinSize with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.instInhabited with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.isEmpty with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.markLinear with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.markLinear_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.propagateMark with_native_code keeping_private_names with_pinned_visibility
attribute [never_extract] Omega.ByteArray.markLinear Omega.ByteArray.propagateMark
port_proof ByteArray.propagateMark_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition ByteArray.set!.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.set! with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.size_data by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof ByteArray.toList.loop.eq_def from OmegaChecks.InitPort.Alternatives.ByteArray by_constructive_rules keeping_private_names
port_definition ByteArray.uset.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.uset._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_definition ByteArray.uset with_native_code keeping_private_names with_pinned_visibility
port_proof ByteArray.usize.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_native_records ByteArray.Iterator
port_definition ByteArray.mkIterator with_native_code with_pinned_visibility
port_definition ByteArray.iter with_native_code with_pinned_visibility
port_definition ByteArray.Iterator.remainingBytes.match_1 with_pinned_visibility
port_definition ByteArray.Iterator.remainingBytes with_native_code with_pinned_visibility
port_definition ByteArray.Iterator.forward.match_1 with_pinned_visibility
port_definition ByteArray.Iterator.forward with_native_code with_pinned_visibility

port_definition ByteArray.Iterator.hasNext with_native_code with_pinned_visibility
port_equation_metadata ByteArray.Iterator.hasNext
port_proof ByteArray.Iterator.hasNext.eq_1 by_reflexivity with_pinned_visibility
port_definition ByteArray.Iterator.curr'.match_1 with_native_code with_pinned_visibility
port_equation_metadata ByteArray.Iterator.curr'.match_1

private theorem iteratorCurrInBounds (arr : Omega.ByteArray) (i : Nat)
    (h : _root_.Eq (Omega.ByteArray.Iterator.hasNext (Omega.ByteArray.Iterator.mk arr i)) _root_.Bool.true) :
    @Omega.LT.lt Nat Omega.instLTNat i (Omega.ByteArray.size arr) :=
  @Omega.of_decide_eq_true _ (Omega.Nat.decLt i (Omega.ByteArray.size arr)) h

port_proof ByteArray.Iterator.curr'._proof_5 using iteratorCurrInBounds
port_definition ByteArray.Iterator.curr' with_native_code with_pinned_visibility
port_equation_metadata ByteArray.Iterator.curr'
port_definition ByteArray.Iterator.next' with_native_code with_pinned_visibility
port_equation_metadata ByteArray.Iterator.next'

attribute [instance] Omega.ByteArray.instBEq
attribute [instance] Omega.ByteArray.instDecidableEq
attribute [instance] Omega.ByteArray.instInhabited
attribute [instance] Omega.ByteArray.instEmptyCollection
attribute [instance] Omega.ByteArray.instGetElemNatUInt8LtSize
attribute [instance] Omega.ByteArray.instGetElemUSizeUInt8LtNatValToFinSize
attribute [instance] Omega.ByteArray.instHashable
attribute [instance] Omega.ByteArray.instAppend
attribute [instance] Omega.ByteArray.instForInUInt8OfMonad

port_direct_simp_rules

port_defeq_tags

port_grind_pattern ByteArray.markLinear_eq
port_grind_pattern ByteArray.propagateMark_eq
