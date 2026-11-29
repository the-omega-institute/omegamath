/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.ByteArray.Bootstrap
public import OmegaInit.GetElem

/-!
The pinned unsafe workers have independent machine-word endpoints.

* `ByteArray.forInUnsafe.loop` reads at `i` whenever `i < sz`.
* `ByteArray.foldlMUnsafe.fold` reads at `i` whenever `i != stop`, including when
  incrementing the cursor will wrap around the machine word.

For an empty array with cursor zero and endpoint one, both reads require a proof
of `0 < 0`. The pinned kernel bodies supply `lcProof`. Their exposed byte on this
input reduces to `False.rec` and differs from every literal byte. The native
`lean_byte_array_uget` requires an in-bounds address. Thus these two declarations
have no zero-axiom port preserving that reduction on every official input.
`OmegaChecks.InitBoundaries.ByteArrayReads` checks the reduction and gives the
precise address bounds in `forInReadDomain` and `foldReadDomain`.
-/

port_definition ByteArray.get._auto_1
port_definition ByteArray.get.match_1 with_native_code
port_definition ByteArray.get with_native_code
port_definition ByteArray.instGetElemNatUInt8LtSize with_native_code
attribute [instance] Omega.ByteArray.instGetElemNatUInt8LtSize
