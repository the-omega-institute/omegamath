module
public import Init.System.IO
public import OmegaInit.System.IOError
public import OmegaInit.System.ST

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BaseIO BaseIO.chainTask BaseIO.map BaseIO.mapTask BaseIO.toEIO BaseIO.toIO EIO EIO.adapt EIO.adaptExcept EIO.catchExceptions EIO.chainTask EIO.map EIO.mapTask EIO.ofExcept EIO.throw EIO.toBaseIO EIO.toIO EIO.toIO' EIO.tryCatch IO IO.FS.FileType.dir.elim IO.FS.FileType.dir.sizeOf_spec IO.FS.FileType.file.elim IO.FS.FileType.file.sizeOf_spec IO.FS.FileType.other.elim IO.FS.FileType.other.sizeOf_spec IO.FS.FileType.symlink.elim IO.FS.FileType.symlink.sizeOf_spec IO.FS.Mode.append.elim IO.FS.Mode.append.sizeOf_spec IO.FS.Mode.read.elim IO.FS.Mode.read.sizeOf_spec IO.FS.Mode.readWrite.elim IO.FS.Mode.readWrite.sizeOf_spec IO.FS.Mode.write.elim IO.FS.Mode.write.sizeOf_spec IO.FS.Mode.writeNew.elim IO.FS.Mode.writeNew.sizeOf_spec IO.FS.instBEqFileType.beq IO.FS.instReprFileType.repr IO.Process.Stdio.inherit.elim IO.Process.Stdio.inherit.sizeOf_spec IO.Process.Stdio.null.elim IO.Process.Stdio.null.sizeOf_spec IO.Process.Stdio.piped.elim IO.Process.Stdio.piped.sizeOf_spec IO.Process.Stdio.toHandleType.match_1 IO.RealWorld IO.RealWorld.instNonempty IO.RealWorld.nonemptyType IO.Ref IO.TaskState IO.TaskState.finished.elim IO.TaskState.finished.sizeOf_spec IO.TaskState.running.elim IO.TaskState.running.sizeOf_spec IO.TaskState.waiting.elim IO.TaskState.waiting.sizeOf_spec IO.chainTask IO.getTaskState IO.hasFinished IO.instDecidableEqTaskState IO.instInhabitedTaskState IO.instInhabitedTaskState.default IO.instMonadLiftSTRealWorldBaseIO IO.instMonadLiftSTRealWorldBaseIO.match_1 IO.instReprTaskState IO.instReprTaskState.repr IO.instToStringTaskState IO.lazyPure IO.mapTask IO.mkRef IO.toEIO instInhabitedEIO instMonadAttachBaseIO instMonadAttachEIO instMonadBaseIO instMonadEIO instMonadExceptOfEIO instMonadFinallyBaseIO instMonadFinallyEIO instMonadLiftBaseIOEIO instOrElseEIO termPrintln!__ unsafeBaseIO unsafeEIO unsafeIO)
end Omega
namespace Omega.IO.FS
export _root_.IO.FS (FileType Mode instBEqFileType instReprFileType)
end Omega.IO.FS
namespace Omega.IO.FS.FileType
export _root_.IO.FS.FileType (casesOn ctorElim ctorElimType ctorIdx dir file noConfusion noConfusionType other rec recOn symlink)
end Omega.IO.FS.FileType
namespace Omega.IO.FS.Mode
export _root_.IO.FS.Mode (append casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType read readWrite rec recOn write writeNew)
end Omega.IO.FS.Mode
namespace Omega.IO.Process
export _root_.IO.Process (Stdio)
end Omega.IO.Process
namespace Omega.IO.Process.Stdio
export _root_.IO.Process.Stdio (casesOn ctorElim ctorElimType ctorIdx inherit noConfusion noConfusionType null piped rec recOn)
end Omega.IO.Process.Stdio
namespace Omega.IO.TaskState
export _root_.IO.TaskState (casesOn ctorElim ctorElimType ctorIdx finished noConfusion noConfusionType ofNat ofNat_ctorIdx rec recOn running toString waiting)
end Omega.IO.TaskState
namespace Omega.Runtime
export _root_.Runtime (forget hold markMultiThreaded markPersistent)
end Omega.Runtime
