module
public import Init.System.IO
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.System.FilePath
public import OmegaInit.System.IOError
public import OmegaInit.System.ST

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (BaseIO BaseIO.asTask BaseIO.bindTask BaseIO.chainTask BaseIO.map BaseIO.mapTask BaseIO.mapTasks BaseIO.toEIO BaseIO.toIO EIO EIO.adapt EIO.adaptExcept EIO.asTask EIO.bindTask EIO.catchExceptions EIO.chainTask EIO.map EIO.mapTask EIO.mapTasks EIO.ofExcept EIO.throw EIO.toBaseIO EIO.toIO EIO.toIO' EIO.tryCatch IO IO.AccessRight IO.AccessRight.mk.inj IO.AccessRight.mk.noConfusion IO.AccessRight.mk.sizeOf_spec IO.FS.DirEntry.mk.inj IO.FS.DirEntry.mk.noConfusion IO.FS.DirEntry.mk.sizeOf_spec IO.FS.FileType.dir.elim IO.FS.FileType.dir.sizeOf_spec IO.FS.FileType.file.elim IO.FS.FileType.file.sizeOf_spec IO.FS.FileType.other.elim IO.FS.FileType.other.sizeOf_spec IO.FS.FileType.symlink.elim IO.FS.FileType.symlink.sizeOf_spec IO.FS.Handle.flush IO.FS.Handle.getLine IO.FS.Handle.isTty IO.FS.Handle.lock IO.FS.Handle.mk IO.FS.Handle.putStr IO.FS.Handle.putStrLn IO.FS.Handle.read IO.FS.Handle.rewind IO.FS.Handle.truncate IO.FS.Handle.tryLock IO.FS.Handle.unlock IO.FS.Handle.write IO.FS.Metadata.mk.inj IO.FS.Metadata.mk.noConfusion IO.FS.Metadata.mk.sizeOf_spec IO.FS.Mode.append.elim IO.FS.Mode.append.sizeOf_spec IO.FS.Mode.read.elim IO.FS.Mode.read.sizeOf_spec IO.FS.Mode.readWrite.elim IO.FS.Mode.readWrite.sizeOf_spec IO.FS.Mode.write.elim IO.FS.Mode.write.sizeOf_spec IO.FS.Mode.writeNew.elim IO.FS.Mode.writeNew.sizeOf_spec IO.FS.Stream.Buffer.mk.inj IO.FS.Stream.Buffer.mk.noConfusion IO.FS.Stream.Buffer.mk.sizeOf_spec IO.FS.Stream.mk.inj IO.FS.Stream.mk.noConfusion IO.FS.Stream.mk.sizeOf_spec IO.FS.SystemTime.mk.inj IO.FS.SystemTime.mk.noConfusion IO.FS.SystemTime.mk.sizeOf_spec IO.FS.instBEqFileType.beq IO.FS.instBEqSystemTime.beq IO.FS.instInhabitedStream.default IO.FS.instInhabitedSystemTime.default IO.FS.instReprDirEntry.repr IO.FS.instReprFileType.repr IO.FileRight IO.FileRight.mk.inj IO.FileRight.mk.noConfusion IO.FileRight.mk.sizeOf_spec IO.Process.Output.mk.inj IO.Process.Output.mk.noConfusion IO.Process.Output.mk.sizeOf_spec IO.Process.SpawnArgs.mk.inj IO.Process.SpawnArgs.mk.noConfusion IO.Process.SpawnArgs.mk.sizeOf_spec IO.Process.Stdio.inherit.elim IO.Process.Stdio.inherit.sizeOf_spec IO.Process.Stdio.null.elim IO.Process.Stdio.null.sizeOf_spec IO.Process.Stdio.piped.elim IO.Process.Stdio.piped.sizeOf_spec IO.Process.Stdio.toHandleType.match_1 IO.Process.StdioConfig.mk.inj IO.Process.StdioConfig.mk.noConfusion IO.Process.StdioConfig.mk.sizeOf_spec IO.RealWorld IO.RealWorld.instNonempty IO.RealWorld.nonemptyType IO.Ref IO.TaskState IO.TaskState.finished.elim IO.TaskState.finished.sizeOf_spec IO.TaskState.running.elim IO.TaskState.running.sizeOf_spec IO.TaskState.waiting.elim IO.TaskState.waiting.sizeOf_spec IO.addHeartbeats IO.appPath IO.asTask IO.bindTask IO.cancel IO.chainTask IO.checkCanceled IO.currentDir IO.getEnv IO.getNumHeartbeats IO.getRandomBytes IO.getStderr IO.getStdin IO.getStdout IO.getTID IO.getTaskState IO.hasFinished IO.initializing IO.instDecidableEqTaskState IO.instInhabitedTaskState IO.instInhabitedTaskState.default IO.instLETaskState IO.instLTTaskState IO.instMaxTaskState IO.instMinTaskState IO.instMonadLiftSTRealWorldBaseIO IO.instMonadLiftSTRealWorldBaseIO.match_1 IO.instOrdTaskState IO.instOrdTaskState.ord IO.instReprTaskState IO.instReprTaskState.repr IO.instToStringTaskState IO.lazyPure IO.mapTask IO.mapTasks IO.mkRef IO.monoMsNow IO.monoNanosNow IO.ofExcept IO.setNumHeartbeats IO.setStderr IO.setStdin IO.setStdout IO.sleep IO.toEIO IO.wait IO.waitAny IO.waitAny' allocprof instInhabitedEIO instMonadAttachBaseIO instMonadAttachEIO instMonadBaseIO instMonadEIO instMonadExceptOfEIO instMonadFinallyBaseIO instMonadFinallyEIO instMonadLiftBaseIOEIO instOrElseEIO termPrintln!__ timeit unsafeBaseIO unsafeEIO unsafeIO)
end Omega
namespace Omega.IO.AccessRight
export _root_.IO.AccessRight (casesOn ctorIdx execution flags mk noConfusion noConfusionType read rec recOn write)
end Omega.IO.AccessRight
namespace Omega.IO.FS
export _root_.IO.FS (DirEntry FileType Handle Metadata Mode Stream SystemTime createDir createTempDir createTempFile hardLink instBEqFileType instBEqSystemTime instInhabitedStream instInhabitedSystemTime instReprDirEntry instReprFileType realPath removeDir removeFile rename)
end Omega.IO.FS
namespace Omega.IO.FS.DirEntry
export _root_.IO.FS.DirEntry (casesOn ctorIdx fileName mk noConfusion noConfusionType path rec recOn root)
end Omega.IO.FS.DirEntry
namespace Omega.IO.FS.FileType
export _root_.IO.FS.FileType (casesOn ctorElim ctorElimType ctorIdx dir file noConfusion noConfusionType other rec recOn symlink)
end Omega.IO.FS.FileType
namespace Omega.IO.FS.Metadata
export _root_.IO.FS.Metadata (accessed byteSize casesOn ctorIdx mk modified noConfusion noConfusionType numLinks rec recOn type)
end Omega.IO.FS.Metadata
namespace Omega.IO.FS.Mode
export _root_.IO.FS.Mode (append casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType read readWrite rec recOn write writeNew)
end Omega.IO.FS.Mode
namespace Omega.IO.FS.Stream
export _root_.IO.FS.Stream (Buffer casesOn ctorIdx flush getLine isTty mk noConfusion noConfusionType putStr putStrLn read rec recOn write)
end Omega.IO.FS.Stream
namespace Omega.IO.FS.Stream.Buffer
export _root_.IO.FS.Stream.Buffer (casesOn ctorIdx data mk noConfusion noConfusionType pos rec recOn)
end Omega.IO.FS.Stream.Buffer
namespace Omega.IO.FS.SystemTime
export _root_.IO.FS.SystemTime (casesOn ctorIdx mk noConfusion noConfusionType nsec rec recOn sec)
end Omega.IO.FS.SystemTime
namespace Omega.IO.FileRight
export _root_.IO.FileRight (casesOn ctorIdx flags group mk noConfusion noConfusionType other rec recOn user)
end Omega.IO.FileRight
namespace Omega.IO.Prim
export _root_.IO.Prim (setAccessRights)
end Omega.IO.Prim
namespace Omega.IO.Process
export _root_.IO.Process (Child Output SpawnArgs Stdio StdioConfig exit forceExit getCurrentDir getPID setCurrentDir spawn)
end Omega.IO.Process
namespace Omega.IO.Process.Child
export _root_.IO.Process.Child (casesOn ctorIdx kill noConfusion noConfusionType pid rec recOn stderr stdin stdout takeStdin tryWait wait)
end Omega.IO.Process.Child
namespace Omega.IO.Process.Output
export _root_.IO.Process.Output (casesOn ctorIdx exitCode mk noConfusion noConfusionType rec recOn stderr stdout)
end Omega.IO.Process.Output
namespace Omega.IO.Process.SpawnArgs
export _root_.IO.Process.SpawnArgs (args casesOn cmd ctorIdx cwd env inheritEnv mk noConfusion noConfusionType rec recOn setsid toStdioConfig)
end Omega.IO.Process.SpawnArgs
namespace Omega.IO.Process.Stdio
export _root_.IO.Process.Stdio (casesOn ctorElim ctorElimType ctorIdx inherit noConfusion noConfusionType null piped rec recOn toHandleType)
end Omega.IO.Process.Stdio
namespace Omega.IO.Process.StdioConfig
export _root_.IO.Process.StdioConfig (casesOn ctorIdx mk noConfusion noConfusionType rec recOn stderr stdin stdout)
end Omega.IO.Process.StdioConfig
namespace Omega.IO.TaskState
export _root_.IO.TaskState (casesOn ctorElim ctorElimType ctorIdx finished noConfusion noConfusionType ofNat ofNat_ctorIdx rec recOn running toString waiting)
end Omega.IO.TaskState
namespace Omega.Runtime
export _root_.Runtime (forget hold markMultiThreaded markPersistent)
end Omega.Runtime
namespace Omega.System.FilePath
export _root_.System.FilePath (metadata readDir symlinkMetadata)
end Omega.System.FilePath
