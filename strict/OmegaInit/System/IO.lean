/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luke Nelson, Jared Roesch, Leonardo de Moura, Sebastian Ullrich, Mac Malone, Henrik Böving
-/
module
prelude
public import OmegaInit.System.IOError
public import OmegaInit.System.ST
import all OmegaInit.System.ST

noncomputable section

public section

namespace Omega

inductive IO.FS.FileType where
  | dir
  | file
  | symlink
  | other

inductive IO.FS.Mode where
  | «read»
  | «write»
  | writeNew
  | readWrite
  | append

inductive IO.Process.Stdio where
  | piped
  | inherit
  | null

inductive IO.TaskState where
  | waiting
  | running
  | finished

end Omega

namespace Omega
public opaque IO.RealWorld.nonemptyType : NonemptyType.{0} :=
  Omega.instInhabitedNonemptyType.default
end Omega

port_definition IO.RealWorld with_native_code
port_proof IO.RealWorld.instNonempty
attribute [local instance] Omega.IO.RealWorld.instNonempty
port_definition BaseIO with_native_code
port_definition instMonadBaseIO._aux_1 with_native_code
port_definition instMonadBaseIO._aux_3 with_native_code
port_definition instMonadBaseIO._aux_5 with_native_code
port_definition instMonadBaseIO._aux_7 with_native_code
port_definition instMonadBaseIO._aux_9 with_native_code
port_definition instMonadBaseIO._aux_11 with_native_code
port_definition instMonadBaseIO._aux_13 with_native_code
port_definition instMonadBaseIO with_native_code
attribute [local instance] Omega.instMonadBaseIO

port_definition EIO with_native_code with_pinned_visibility
port_definition BaseIO.toEIO with_native_code with_pinned_visibility
port_definition instMonadLiftBaseIOEIO with_native_code with_pinned_visibility
attribute [local instance] Omega.instMonadLiftBaseIOEIO
port_definition EIO.toBaseIO with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_1 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_3 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_5 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_7 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_9 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_11 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_13 with_native_code with_pinned_visibility
port_definition instMonadEIO with_native_code with_pinned_visibility
attribute [local instance] Omega.instMonadEIO
port_definition instMonadExceptOfEIO._aux_1 with_native_code with_pinned_visibility
port_definition instMonadExceptOfEIO._aux_3 with_native_code with_pinned_visibility
port_definition instMonadExceptOfEIO with_native_code with_pinned_visibility
attribute [local instance] Omega.instMonadExceptOfEIO
port_definition EIO.throw with_native_code with_pinned_visibility
port_definition EIO.tryCatch with_native_code with_pinned_visibility
port_definition IO with_native_code with_pinned_visibility
attribute [always_inline, inline] Omega.BaseIO.toEIO Omega.EIO.toBaseIO

port_definition IO.instInhabitedTaskState.default with_native_code
port_definition IO.instInhabitedTaskState with_native_code
attribute [local instance] Omega.IO.instInhabitedTaskState
namespace Omega.IO
@[extern "omega_io_get_task_state"]
public opaque getTaskState {α : Type u} : (@& Task α) → BaseIO TaskState :=
  fun _ => ST.pure TaskState.waiting
end Omega.IO
namespace Omega.IO
@[irreducible, inline] public def hasFinished (task : Task α) : BaseIO Bool :=
  ST.bind (getTaskState task) (fun s => ST.pure (s.casesOn Bool.false Bool.false Bool.true))
end Omega.IO

port_base_map_task
port_definition BaseIO.chainTask with_native_code with_pinned_visibility
port_definition IO.Ref with_native_code
port_definition IO.instMonadLiftSTRealWorldBaseIO.match_1 with_native_code
port_definition IO.instMonadLiftSTRealWorldBaseIO with_native_code
attribute [local instance] Omega.IO.instMonadLiftSTRealWorldBaseIO
port_definition IO.mkRef with_native_code with_pinned_visibility

/- Open constructor proposition equalities at their pinned types.
IO.AccessRight.mk.injEq, IO.FileRight.mk.injEq, IO.FS.DirEntry.mk.injEq, IO.FS.Metadata.mk.injEq,
IO.FS.Stream.mk.injEq, IO.FS.SystemTime.mk.injEq, IO.Process.Output.mk.injEq,
IO.Process.SpawnArgs.mk.injEq, IO.Process.StdioConfig.mk.injEq, IO.FS.Stream.Buffer.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition BaseIO.map with_native_code keeping_private_names with_pinned_visibility
port_definition BaseIO.toIO with_native_code keeping_private_names with_pinned_visibility
port_private_declaration EIO.toBaseIO.match_1 by_constructive_rules keeping_private_names
port_definition EIO.adapt with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.adaptExcept with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.catchExceptions with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.mapTask with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.chainTask with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.map with_native_code keeping_private_names with_pinned_visibility
port_private_declaration EIO.ofExcept.match_1 by_constructive_rules keeping_private_names
port_definition EIO.ofExcept with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.toIO with_native_code keeping_private_names with_pinned_visibility
port_definition EIO.toIO' with_native_code keeping_private_names with_pinned_visibility
port_definition IO.FS.FileType._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition IO.FS.FileType._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof IO.FS.FileType.dir.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.FileType.file.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.FileType.other.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.FileType.symlink.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition IO.FS.Mode._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition IO.FS.Mode._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof IO.FS.Mode.append.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.Mode.read.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.Mode.readWrite.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.Mode.write.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.FS.Mode.writeNew.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition IO.FS.instBEqFileType.beq with_native_code keeping_private_names with_pinned_visibility
port_definition IO.FS.instBEqFileType with_native_code keeping_private_names with_pinned_visibility
port_private_declaration IO.FS.instReprFileType.repr.match_1 by_constructive_rules keeping_private_names
port_definition IO.FS.instReprFileType.repr with_native_code keeping_private_names with_pinned_visibility
port_definition IO.FS.instReprFileType with_native_code keeping_private_names with_pinned_visibility
port_definition IO.Process.Stdio._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition IO.Process.Stdio._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof IO.Process.Stdio.inherit.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.Process.Stdio.null.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.Process.Stdio.piped.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition IO.Process.Stdio.toHandleType.match_1 keeping_private_names with_pinned_visibility
port_definition IO.TaskState._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition IO.TaskState._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof IO.TaskState.finished.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition IO.TaskState.ofNat with_native_code keeping_private_names with_pinned_visibility
port_proof IO.TaskState.ofNat_ctorIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.TaskState.running.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration IO.instReprTaskState.repr.match_1 by_constructive_rules keeping_private_names
port_definition IO.TaskState.toString with_native_code keeping_private_names with_pinned_visibility
port_proof IO.TaskState.waiting.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_definition IO.chainTask with_native_code keeping_private_names with_pinned_visibility
port_proof IO.instDecidableEqTaskState._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof IO.instDecidableEqTaskState._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition IO.instDecidableEqTaskState with_native_code keeping_private_names with_pinned_visibility
port_definition IO.instReprTaskState.repr with_native_code keeping_private_names with_pinned_visibility
port_definition IO.instReprTaskState with_native_code keeping_private_names with_pinned_visibility
port_definition IO.instToStringTaskState with_native_code keeping_private_names with_pinned_visibility
port_definition IO.lazyPure with_native_code keeping_private_names with_pinned_visibility
port_definition IO.mapTask with_native_code keeping_private_names with_pinned_visibility
port_definition IO.toEIO with_native_code keeping_private_names with_pinned_visibility
port_effect_runner Runtime.forget
port_effect_runner Runtime.hold
port_effect_runner Runtime.markMultiThreaded
port_effect_runner Runtime.markPersistent
port_definition instInhabitedEIO._aux_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instInhabitedEIO with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadAttachBaseIO._aux_1 keeping_private_names with_pinned_visibility
port_definition instMonadAttachBaseIO._aux_3 with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadAttachBaseIO with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadAttachEIO._aux_1 keeping_private_names with_pinned_visibility
port_definition instMonadAttachEIO._aux_3 with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadAttachEIO with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadFinallyBaseIO._aux_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadFinallyBaseIO with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadFinallyEIO._aux_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instMonadFinallyEIO with_native_code keeping_private_names with_pinned_visibility
port_definition instOrElseEIO with_native_code keeping_private_names with_pinned_visibility
port_definition termPrintln!__ with_meta_code keeping_private_names with_pinned_visibility
port_private_declaration BaseIO.toEIO.match_1 by_constructive_rules keeping_private_names
port_effect_runner unsafeBaseIO
port_effect_runner unsafeEIO
port_effect_runner unsafeIO

attribute [instance] Omega.IO.RealWorld.instNonempty
attribute [instance] Omega.instMonadBaseIO
attribute [instance] Omega.instMonadFinallyBaseIO
attribute [instance] Omega.instMonadAttachBaseIO
attribute [instance] Omega.instMonadLiftBaseIOEIO
attribute [instance] Omega.instMonadEIO
attribute [instance] Omega.instMonadFinallyEIO
attribute [instance] Omega.instMonadAttachEIO
attribute [instance] Omega.instMonadExceptOfEIO
attribute [instance] Omega.instOrElseEIO
attribute [instance] Omega.instInhabitedEIO
attribute [instance] Omega.IO.TaskState._sizeOf_inst
attribute [instance] Omega.IO.instInhabitedTaskState
attribute [instance] Omega.IO.instReprTaskState
attribute [instance] Omega.IO.instDecidableEqTaskState
attribute [instance] Omega.IO.instToStringTaskState
attribute [instance] Omega.IO.FS.Mode._sizeOf_inst
attribute [instance] Omega.IO.FS.FileType._sizeOf_inst
attribute [instance] Omega.IO.FS.instReprFileType
attribute [instance] Omega.IO.FS.instBEqFileType
attribute [instance] Omega.IO.Process.Stdio._sizeOf_inst
attribute [instance] Omega.IO.instMonadLiftSTRealWorldBaseIO

port_direct_simp_rules

port_grind_pattern IO.TaskState.waiting.sizeOf_spec
port_grind_pattern IO.TaskState.running.sizeOf_spec
port_grind_pattern IO.TaskState.finished.sizeOf_spec
port_grind_pattern IO.FS.Mode.read.sizeOf_spec
port_grind_pattern IO.FS.Mode.write.sizeOf_spec
port_grind_pattern IO.FS.Mode.writeNew.sizeOf_spec
port_grind_pattern IO.FS.Mode.readWrite.sizeOf_spec
port_grind_pattern IO.FS.Mode.append.sizeOf_spec
port_grind_pattern IO.FS.FileType.dir.sizeOf_spec
port_grind_pattern IO.FS.FileType.file.sizeOf_spec
port_grind_pattern IO.FS.FileType.symlink.sizeOf_spec
port_grind_pattern IO.FS.FileType.other.sizeOf_spec
port_grind_pattern IO.Process.Stdio.piped.sizeOf_spec
port_grind_pattern IO.Process.Stdio.inherit.sizeOf_spec
port_grind_pattern IO.Process.Stdio.null.sizeOf_spec
