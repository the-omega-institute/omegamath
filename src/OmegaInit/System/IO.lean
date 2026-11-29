module
public import Init.System.IO
public import OmegaInit.System.IOError
public import OmegaInit.System.ST

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BaseIO BaseIO.chainTask BaseIO.mapTask BaseIO.toEIO EIO EIO.throw EIO.toBaseIO EIO.tryCatch IO IO.FS.FileType.dir.elim IO.FS.FileType.file.elim IO.FS.FileType.other.elim IO.FS.FileType.symlink.elim IO.FS.Mode.append.elim IO.FS.Mode.read.elim IO.FS.Mode.readWrite.elim IO.FS.Mode.write.elim IO.FS.Mode.writeNew.elim IO.Process.Stdio.inherit.elim IO.Process.Stdio.null.elim IO.Process.Stdio.piped.elim IO.RealWorld IO.RealWorld.instNonempty IO.RealWorld.nonemptyType IO.Ref IO.TaskState IO.TaskState.finished.elim IO.TaskState.running.elim IO.TaskState.waiting.elim IO.getTaskState IO.hasFinished IO.instInhabitedTaskState IO.instInhabitedTaskState.default IO.instMonadLiftSTRealWorldBaseIO IO.instMonadLiftSTRealWorldBaseIO.match_1 IO.mkRef instMonadBaseIO instMonadEIO instMonadExceptOfEIO instMonadLiftBaseIOEIO)
end Omega
namespace Omega.IO.FS
export _root_.IO.FS (FileType Mode)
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
export _root_.IO.TaskState (casesOn ctorElim ctorElimType ctorIdx finished noConfusion noConfusionType rec recOn running waiting)
end Omega.IO.TaskState
