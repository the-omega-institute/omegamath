/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Selsam
-/
module
prelude
public import OmegaInit.Data.List.Control
import OmegaInit.SizeOf

port_native_records Std.Queue
port_definition Std.Queue.ctorIdx
port_definition Std.Queue.noConfusionType
port_definition Std.Queue.noConfusion
port_definition Std.Queue.mk.noConfusion
port_proof Std.Queue.mk.inj
port_definition Std.Queue._sizeOf_1
port_definition Std.Queue._sizeOf_inst
port_proof Std.Queue.mk.sizeOf_spec
port_definition Std.Queue.empty with_native_code
port_definition Std.Queue.instEmptyCollection with_native_code
port_definition Std.Queue.instInhabited with_native_code
port_definition Std.Queue.isEmpty with_native_code
port_definition Std.Queue.enqueue with_native_code
port_definition Std.Queue.enqueueAll with_native_code
port_private_declaration Std.Queue.dequeue?.match_3
port_private_declaration Std.Queue.dequeue?.match_1
port_definition Std.Queue.dequeue? with_native_code
port_definition Std.Queue.filterM with_native_code

attribute [instance] Omega.Std.Queue.instEmptyCollection Omega.Std.Queue.instInhabited

/- Std.Queue.toArray is callable in the generated product. Its source entry depends
on Array.reverse and its private well-founded loop at Init.Data.Array.Basic. -/

/- Open: Std.Queue.mk.injEq identifies constructor equality and the conjunction of
the two field equalities as propositions. Std.Queue.mk.inj provides the forward
implication. The pinned proof uses propositional extensionality. -/
