/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luke Nelson, Jared Roesch, Leonardo de Moura, Sebastian Ullrich, Mac Malone, Henrik Böving
-/
module
prelude
public import OmegaInit.System.IOError
public import OmegaInit.System.ST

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
attribute [instance] Omega.IO.RealWorld.instNonempty
port_definition BaseIO with_native_code
port_definition instMonadBaseIO._aux_1 with_native_code
port_definition instMonadBaseIO._aux_3 with_native_code
port_definition instMonadBaseIO._aux_5 with_native_code
port_definition instMonadBaseIO._aux_7 with_native_code
port_definition instMonadBaseIO._aux_9 with_native_code
port_definition instMonadBaseIO._aux_11 with_native_code
port_definition instMonadBaseIO._aux_13 with_native_code
port_definition instMonadBaseIO with_native_code
attribute [instance] Omega.instMonadBaseIO

port_definition EIO with_native_code with_pinned_visibility
port_definition BaseIO.toEIO with_native_code with_pinned_visibility
port_definition instMonadLiftBaseIOEIO with_native_code with_pinned_visibility
attribute [instance] Omega.instMonadLiftBaseIOEIO
port_definition EIO.toBaseIO with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_1 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_3 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_5 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_7 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_9 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_11 with_native_code with_pinned_visibility
port_definition instMonadEIO._aux_13 with_native_code with_pinned_visibility
port_definition instMonadEIO with_native_code with_pinned_visibility
attribute [instance] Omega.instMonadEIO
port_definition instMonadExceptOfEIO._aux_1 with_native_code with_pinned_visibility
port_definition instMonadExceptOfEIO._aux_3 with_native_code with_pinned_visibility
port_definition instMonadExceptOfEIO with_native_code with_pinned_visibility
attribute [instance] Omega.instMonadExceptOfEIO
port_definition EIO.throw with_native_code with_pinned_visibility
port_definition EIO.tryCatch with_native_code with_pinned_visibility
port_definition IO with_native_code with_pinned_visibility
attribute [always_inline, inline] Omega.BaseIO.toEIO Omega.EIO.toBaseIO

port_definition IO.instInhabitedTaskState.default with_native_code
port_definition IO.instInhabitedTaskState with_native_code
attribute [instance] Omega.IO.instInhabitedTaskState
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
attribute [instance] Omega.IO.instMonadLiftSTRealWorldBaseIO
port_definition IO.mkRef with_native_code with_pinned_visibility

/- Open constructor proposition equalities at their pinned types.
IO.AccessRight.mk.injEq, IO.FileRight.mk.injEq, IO.FS.DirEntry.mk.injEq, IO.FS.Metadata.mk.injEq,
IO.FS.Stream.mk.injEq, IO.FS.SystemTime.mk.injEq, IO.Process.Output.mk.injEq,
IO.Process.SpawnArgs.mk.injEq, IO.Process.StdioConfig.mk.injEq, IO.FS.Stream.Buffer.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
