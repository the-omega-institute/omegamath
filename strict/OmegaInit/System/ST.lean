/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.Control.Except
public import OmegaInit.Control.MonadAttach
import OmegaInit.SizeOf

port_alternative_definition Void.nonemptyType from OmegaChecks.InitPort.Alternatives.StateToken
port_definition Void with_native_code
port_proof Void.instNonempty
attribute [instance] Omega.Void.instNonempty
port_alternative_definition Void.mk from OmegaChecks.InitPort.Alternatives.StateToken
attribute [never_extract] Omega.Void.mk

port_native_records ST.Out
port_definition ST.Out.ctorIdx with_native_code
port_definition ST.Out.noConfusionType
port_definition ST.Out.noConfusion
port_definition ST.Out._sizeOf_1
port_definition ST.Out._sizeOf_inst
port_definition ST.Out.mk.noConfusion
port_proof ST.Out.mk.inj
port_proof ST.Out.mk.sizeOf_spec
/- Open: ST.Out.mk.injEq identifies constructor equality with the conjunction
of field equalities. The pinned proof uses propositional extensionality. -/

port_definition ST with_native_code
port_private_declaration ST.bind.match_1
port_definition ST.bind with_native_code with_pinned_visibility
port_definition ST.pure with_native_code with_pinned_visibility
attribute [always_inline, inline] Omega.ST.bind Omega.ST.pure

port_definition instMonadST with_native_code
port_definition instMonadFinallyST.match_1 with_native_code
port_definition instMonadFinallyST with_native_code
port_definition instInhabitedST with_native_code
port_definition instMonadAttachST.match_1 with_native_code
port_proof instMonadAttachST._proof_1
port_definition instMonadAttachST with_native_code
attribute [instance] Omega.instMonadST Omega.instMonadFinallyST Omega.instInhabitedST Omega.instMonadAttachST

port_inductive EST.Out
port_constructor_eliminators EST.Out
port_definition EST.Out.noConfusionType
port_definition EST.Out.noConfusion
port_definition EST.Out._sizeOf_1
port_definition EST.Out._sizeOf_inst
port_definition EST.Out.ok.noConfusion
port_proof EST.Out.ok.inj
port_proof EST.Out.ok.sizeOf_spec
/- Open: EST.Out.ok.injEq identifies constructor equality with the conjunction
of field equalities. The pinned proof uses propositional extensionality. -/
port_definition EST.Out.error.noConfusion
port_proof EST.Out.error.inj
port_proof EST.Out.error.sizeOf_spec
/- Open: EST.Out.error.injEq identifies constructor equality with the conjunction
of field equalities. The pinned proof uses propositional extensionality. -/

port_definition EST with_native_code
port_definition EST.pure with_native_code with_pinned_visibility
port_private_declaration EST.bind.match_1
port_definition EST.bind with_native_code with_pinned_visibility
port_definition EST.throw with_native_code with_pinned_visibility
port_definition EST.tryCatch with_native_code with_pinned_visibility
attribute [always_inline, inline] Omega.EST.pure Omega.EST.bind Omega.EST.throw Omega.EST.tryCatch

port_definition instMonadEST with_native_code
port_definition instMonadFinallyEST.match_1 with_native_code
port_definition instMonadFinallyEST with_native_code
port_definition instMonadAttachEST.match_1 with_native_code
port_proof instMonadAttachEST._proof_1
port_definition instMonadAttachEST with_native_code
port_definition instMonadExceptOfEST with_native_code
port_definition instInhabitedEST with_native_code
attribute [instance] Omega.instMonadEST Omega.instMonadFinallyEST Omega.instMonadAttachEST
  Omega.instMonadExceptOfEST Omega.instInhabitedEST

port_native_records STWorld
port_definition STWorld.ctorIdx
port_definition STWorld.noConfusionType
port_definition STWorld.noConfusion
port_definition instSTWorldOfMonadLift with_native_code
port_definition instSTWorldST with_native_code
port_definition instSTWorldEST with_native_code
attribute [instance] Omega.instSTWorldOfMonadLift Omega.instSTWorldST Omega.instSTWorldEST

port_private_declaration runEST.match_1
port_definition runEST with_native_code with_pinned_visibility
port_private_declaration runST.match_1
port_definition runST with_native_code with_pinned_visibility
port_definition instMonadLiftSTEST with_native_code
attribute [instance] Omega.instMonadLiftSTEST
attribute [noinline, nospecialize] Omega.runEST Omega.runST
attribute [always_inline] Omega.instMonadFinallyST Omega.instMonadFinallyEST Omega.instMonadLiftSTEST

port_handle_model ST.RefPointed
port_native_records ST.Ref
port_definition ST.Ref.ctorIdx with_native_code
port_definition ST.Ref.noConfusionType
port_definition ST.Ref.noConfusion
port_definition ST.Ref.mk.noConfusion
port_proof ST.Ref.mk.inj
/- Open: ST.Ref.mk.injEq in the official module identifies constructor equality
and equality of its handle field as propositions using propext. -/
port_definition ST.Ref._sizeOf_1
port_definition ST.Ref._sizeOf_inst
port_proof ST.Ref.mk.sizeOf_spec

namespace Omega.ST
public instance {σ α} [s : Nonempty α] : Nonempty (Ref σ α) :=
  Nonempty.rec (motive := fun _ => Nonempty (Ref σ α)) (fun handle => ⟨⟨handle, s⟩⟩) RefPointed.property
end Omega.ST

port_handle_model ST.Prim.mkRef

namespace Omega.ST.Prim
/- Open: ST.Prim.inhabitedFromRef, ST.Prim.Ref.get and the unsafe ST.Prim.Ref.take would each return
an element of any nonempty α when given a common handle and a world token.
For the unsafe take the reduction concerns a total logical body. The live
runtime reads and removes the stored value using lean_st_ref_take.
ReferenceRoundTrip.primTake and .take rule out any total model returning every
initial payload after fresh allocation, even when the allocator can vary. -/
@[extern "omega_st_ref_swap"]
public opaque Ref.swap {σ α : Type} (r : @& Ref σ α) (a : α) : ST σ α := ST.pure a

end Omega.ST.Prim
port_reference_put ST.Prim.Ref.put

namespace Omega.ST.Prim
@[extern "omega_st_ref_ptr_eq"]
public opaque Ref.ptrEq {σ α : Type} (r1 r2 : @& Ref σ α) : ST σ Bool := ST.pure Bool.false
end Omega.ST.Prim

port_definition ST.Prim.Ref.set with_native_code with_pinned_visibility
port_reference_modify
/- Open: ST.Prim.Ref.modifyGet and ST.Prim.Ref.modifyGetUnsafe return a value
from any nonempty payload via the callback a ↦ (a, a). For the unsafe variant
this characterizes the logical body. Its native take and put act on the live cell.
ReferenceRoundTrip.primModifyGetUnsafe refutes the fresh-cell round trip already
for the callback that returns its argument and writes it back. -/

port_definition ST.mkRef with_native_code with_pinned_visibility
/- Open: ST.Ref.get and ST.Ref.take specialize to the primitive state monad,
where a total logical body yields choice. The native take lifts the primitive
operation through the supplied MonadLiftT instance. -/
port_definition ST.Ref.set with_native_code with_pinned_visibility
port_definition ST.Ref.swap with_native_code with_pinned_visibility
port_reference_put ST.Ref.put
port_definition ST.Ref.ptrEq with_native_code with_pinned_visibility
port_definition ST.Ref.modify with_native_code with_pinned_visibility
/- Open: ST.Ref.modifyGet specializes to ST.Prim.Ref.modifyGet. The get field
of ST.Ref.toMonadStateOf also selects from any nonempty payload. -/
attribute [inline] Omega.ST.Prim.Ref.set Omega.ST.mkRef Omega.ST.Ref.set Omega.ST.Ref.swap
  Omega.ST.Ref.put Omega.ST.Ref.ptrEq Omega.ST.Ref.modify
