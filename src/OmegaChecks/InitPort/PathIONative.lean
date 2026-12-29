module
import all Lean.Compiler.LCNF.ToImpureType
import all Lean.Compiler.LCNF.MonoTypes
import OmegaChecks.InitPort.BufferReference
meta import OmegaChecks.InitPort.BufferReference
import OmegaChecks.InitPort.Translation
meta import OmegaChecks.InitPort.Translation
import OmegaChecks.InitPort.NativeState
meta import OmegaChecks.InitPort.NativeState

import OmegaChecks.InitPort.PathIO
meta import OmegaChecks.InitPort.PathIO

open Lean Compiler.LCNF OmegaChecks.InitPort.NativeState OmegaChecks.InitPort.PathIO

private def readFunctions := #[
  (`IO.FS.readFile, "omega_io_read_file", "omega_string_from_lean"),
  (`IO.FS.readBinFile, "omega_io_read_bin_file", "from_byte_array"),
  (`IO.FS.lines, "omega_io_read_lines", "strict_string_array"),
  (`IO.FS.Handle.lines, "omega_io_handle_lines", "strict_string_array"),
  (`IO.FS.Handle.readToEnd, "omega_io_handle_read_to_end", "omega_string_from_lean"),
  (`IO.FS.Handle.readBinToEnd, "omega_io_handle_read_bin_to_end", "from_byte_array"),
  (`IO.FS.Handle.readBinToEndInto, "omega_io_handle_read_bin_into", "from_byte_array")]

private def bufferOperations := OmegaChecks.InitPort.BufferReference.operations.toArray.map fun op =>
  (OmegaChecks.InitPort.BufferReference.support op, "", "omega_buffer_" ++ op.getString!)

private def reads := readFunctions.map fun (name, symbol, _) => (name, "", symbol)

private def readWrapper (source strict : Environment) (n : Name) (symbol decoder : String) : IO String := do
  let some a := source.find? n | throw <| IO.userError s!"missing file reader {n}"
  let some b := strict.find? (`Omega ++ n) | throw <| IO.userError s!"missing strict file reader {n}"
  unless b.type == InitKernelPort.translate InitKernelPort.portName a.type do throw <| IO.userError s!"different file reader types {n}"
  let some (.fdecl _ params .object ..) := IR.findEnvDecl source n | throw <| IO.userError s!"missing pinned file reader IR {n}"
  let path := n.getPrefix != `IO.FS.Handle
  let buffer := n == `IO.FS.Handle.readBinToEndInto
  let extra := if buffer then #[(IR.IRType.object, false)] else #[]
  let args := #[(if path then IR.IRType.object else .tobject, true)] ++ extra ++ #[(.void, false)]
  unless params.map (fun p => (p.ty, p.borrow)) == args do throw <| IO.userError s!"unexpected pinned read signature {n}"
  let some (.extern _ formals .object ⟨[.standard `all entry]⟩) := IR.findEnvDecl strict (`Omega ++ n)
    | throw <| IO.userError s!"missing strict file reader ABI {n}"
  unless formals.map (·.ty) == Array.replicate args.size .tobject && entry == symbol do
    throw <| IO.userError s!"unexpected strict file reader signature {n}"
  let target := getSymbolStem source n
  let more := if buffer then ", lean_obj_arg bytes" else ""
  let input := if path then "native" else "input"
  let rest := if buffer then ", packed" else ""
  let prepare := if path then "  lean_object *native = omega_string_to_lean(input);\n" else
    if buffer then (if formals[1]!.borrow then "  lean_inc(bytes);\n" else "") ++
      "  lean_object *alias;\n  lean_object *packed = omega_bytes_native_owner(bytes, &alias);\n  uintptr_t original = (uintptr_t)packed;\n" else ""
  let release := (if path then "  lean_dec(native);\n" else "") ++ (if !formals[0]!.borrow then "  lean_dec(input);\n" else "") ++
    (if buffer then "  if (alias) lean_dec_ref(alias);\n" else "") ++ (if formals.back!.borrow then "  lean_inc(world);\n" else "")
  let finish := if buffer then "strict_byte_update_result(r, world, bytes, original)" else s!"strict_result(r, world, {decoder})"
  return s!"\nextern lean_obj_res {target}(b_lean_obj_arg input{more});\n" ++
    s!"LEAN_EXPORT lean_obj_res {symbol}(b_lean_obj_arg input{more}, lean_obj_arg world) \{\n" ++
    s!"{prepare}  lean_object *r = {target}({input}{rest});\n{release}  return {finish};\n}\n"

public unsafe def main (args : List String) : IO Unit := do
  let (ir, args) := if args.head? == some "--interpreter" then (true, args.drop 1) else (false, args)
  let [lib, file] := args | throw <| IO.userError "expected strict library and C output"
  let source ← importModules #[{module := `Init.System.IO}] {}
  searchPathRef.set [lib]
  let owner := `OmegaInit.System.IO
  let imports := #[{module := owner, importAll := true : Import}]
  let env ← importModules imports {}
  let roots := (entries ++ reads ++ bufferOperations).filter fun (n, _, _) => env.contains (InitKernelPort.portName n)
  if roots.isEmpty then return
  let fs := roots.any fun (n, _, _) => n != `IO.getEnv
  let handles := roots.any fun (n, _, _) => `IO.FS.Handle |>.isPrefixOf n
  let readDir := roots.any fun (n, _, _) => n == `System.FilePath.readDir
  let getters := [`IO.getStdin, `IO.getStdout, `IO.getStderr]
  let setters := [`IO.setStdin, `IO.setStdout, `IO.setStderr]
  let streams := roots.any fun (n, _, _) => (getters ++ setters).contains n
  let buffers := bufferOperations.any fun op => env.contains (InitKernelPort.portName op.1)
  let processes := roots.any fun (n, _, _) => n == `IO.Process.spawn || (`IO.Process.Child).isPrefixOf n
  let metadata := roots.any fun (n, _, _) => [`System.FilePath.metadata, `System.FilePath.symlinkMetadata].contains n
  let extraFields := (if fs then [`Omega.UInt32, `Omega.System.FilePath] else []) ++
    (if metadata then [`Omega.UInt64] else []) ++
    (if roots.any (fun (n, _, _) => n == `IO.FS.Handle.read || n == `IO.getRandomBytes) then [`Omega.USize] else [])
  if !ir then
    for n in [`Omega.Fin, `Omega.BitVec, `Omega.UInt8, `Omega.Array, `Omega.ByteArray, `Omega.String] ++ extraFields ++ [`Omega.Option, `Omega.List, `Omega.ST.Out] ++ (if fs then [`Omega.EST.Out, `Omega.IO.Error] else []) ++
        (if metadata then [`Omega.IO.FS.SystemTime, `Omega.IO.FS.Metadata, `Omega.IO.FS.FileType, `Omega.Int] else []) ++
        (if streams then [`Omega.IO.FS.Stream] else []) ++
        (if buffers then [`Omega.IO.FS.Stream.Buffer] else []) ++
        (if processes then [`Omega.Prod, `Omega.IO.Process.Stdio, `Omega.IO.Process.StdioConfig, `Omega.IO.Process.SpawnArgs, `Omega.IO.Process.Child] else []) ++
        (if roots.any (fun (n, _, _) => n == `IO.FS.createTempFile) then [`Omega.Prod] else []) ++
        (if readDir then [`Omega.IO.FS.DirEntry] else []) ++ (if handles then [`Omega.IO.FS.Mode] else []) do
      let env ← importModules imports {}
      if (monoTypeExt.find? env n).isSome then continue
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"missing owner for {n}"
      writeCode lib env.header.moduleNames[idx]! (← compileLayouts env n) layouts
  let env ← importModules imports {}
  checkStrictString env
  for n in extraFields do checkErasedField env n
  for (n, tag, fields) in [(`Omega.Option.none, 0, 0), (`Omega.Option.some, 1, 1), (`Omega.ST.Out.mk, 0, 2)] ++
      (if fs then [(`Omega.EST.Out.ok, 0, 2), (`Omega.EST.Out.error, 1, 2)] else []) do
    let some l := ctorLayoutExt.find? env n | throw <| IO.userError s!"missing {n} layout"
    unless l.ctorInfo.cidx == tag && l.ctorInfo.size == fields && l.ctorInfo.usize == 0 && l.ctorInfo.ssize == 0 &&
        l.fieldInfo.size == fields do throw <| IO.userError s!"unexpected {n} layout"
    for f in l.fieldInfo, i in [:fields] do
      let .object j _ := f | throw <| IO.userError s!"expected boxed {n} field"
      unless i == j do throw <| IO.userError s!"unexpected {n} field position"
  if streams then checkStreams source env
  if processes then checkProcesses source env
  if roots.any (fun (n, _, _) => n == `IO.FS.createTempFile) then
    for (e, pair) in [(source, `Prod.mk), (env, `Omega.Prod.mk)] do
      let some l := ctorLayoutExt.find? e pair | throw <| IO.userError s!"missing temporary file pair {pair}"
      unless l.ctorInfo.cidx == 0 && l.ctorInfo.size == 2 && l.ctorInfo.usize == 0 && l.ctorInfo.ssize == 0 &&
          (l.fieldInfo matches #[.object 0 _, .object 1 _]) do throw <| IO.userError s!"unexpected temporary file pair {pair}"
  if metadata then checkMetadata source env
  if handles then
    for (n, tag) in [(`read, 0), (`write, 1), (`writeNew, 2), (`readWrite, 3), (`append, 4)] do
      for (e, mode) in [(source, `IO.FS.Mode), (env, `Omega.IO.FS.Mode)] do
        let some layout := ctorLayoutExt.find? e (mode ++ n) | throw <| IO.userError s!"missing mode {mode ++ n}"
        unless layout.ctorInfo.cidx == tag && layout.fieldInfo.isEmpty do throw <| IO.userError s!"unexpected file mode {n}"
  if readDir then
    for (e, ctor) in [(env, `Omega.IO.FS.DirEntry.mk), (source, `IO.FS.DirEntry.mk)] do
      let some l := ctorLayoutExt.find? e ctor | throw <| IO.userError s!"missing layout for {ctor}"
      let #[.object 0 _, .object 1 _] := l.fieldInfo | throw <| IO.userError s!"invalid directory entry fields in {ctor}"
      unless l.ctorInfo.cidx == 0 && l.ctorInfo.size == 2 && l.ctorInfo.usize == 0 && l.ctorInfo.ssize == 0 do
        throw <| IO.userError s!"incorrect layout for {ctor}"
  let ctx ← localEnv env owner (roots.map fun (n, _, _) => InitKernelPort.portName n)
  let compiled ← compile ctx do
    for (n, _, symbol) in roots do
      let strict := InitKernelPort.portName n
      modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := strict) e (strict, ⟨[.standard `all symbol]⟩)
      (← compileDeclsRef.get) #[strict] {}
  for (n, upstream, symbol) in roots do
    if readFunctions.any (·.1 == n) then continue
    if let some op := OmegaChecks.InitPort.BufferReference.operations.find? (fun op => n == OmegaChecks.InitPort.BufferReference.support op) then
      let strict := InitKernelPort.portName n
      let some (some ref) := impureTrivialStructureInfoExt.find? compiled `Omega.ST.Ref | throw <| IO.userError "missing strict reference layout"
      unless ref.numParams == 2 && ref.fieldIdx == 0 do throw <| IO.userError "unexpected strict reference layout"
      let implicitArgs := #[(IR.IRType.erased, false), (.erased, false)]
      let action := #[(IR.IRType.tobject, true), (.void, false)]
      if op == `ST.Prim.Ref.get then
        verify source op (implicitArgs ++ action) .tobject "lean_st_ref_get"
        verify compiled strict #[(.tobject, true), (.tobject, false)] .object symbol
      else
        verify source `ST.Prim.Ref.take (implicitArgs ++ action) .tobject "lean_st_ref_take"
        verify source `ST.Prim.Ref.put (implicitArgs ++ #[(.tobject, true), (.tobject, false), (.void, false)]) .tagged "lean_st_ref_put"
        let args := if op == `ST.Prim.Ref.modifyGet then #[(IR.IRType.erased, false)] else #[]
        verify compiled strict (args ++ #[(.tobject, false), (.object, false), (.tobject, false)]) .object symbol
      continue
    checkABI source compiled n upstream symbol
  unless ir do writeCode lib owner compiled codeExtensions
  let idx := (env.getModuleIdx? owner).get!
  let existing := (externAttr.ext.getModuleEntries env idx).any fun (name, _) =>
    !(roots.any fun (n, _, _) => name == InitKernelPort.portName n)
  let nativeOwner := if ir || existing then `StrictPathIO else owner
  let usesPinnedReaders := roots.any fun (n, _, _) => readFunctions.any (·.1 == n)
  emitBridge compiled nativeOwner none file
  if usesPinnedReaders then
    let init := mkModuleInitializationFunctionName (phases := .runtime) nativeOwner compiled.getModulePackage?
    let upstream := mkModuleInitializationFunctionName (phases := .runtime) `Init.System.IO
      (source.getModuleIdx? `Init.System.IO >>= source.getModulePackageByIdx?)
    let text ← IO.FS.readFile file
    let decl := s!"LEAN_EXPORT lean_object* {init}(uint8_t builtin) \{"
    let [before, after] := text.splitOn decl | throw <| IO.userError s!"missing native path initializer {init}"
    IO.FS.writeFile file (before ++ s!"extern lean_obj_res {upstream}(uint8_t);\n" ++ decl ++
      s!"\nlean_obj_res source = {upstream}(builtin);\nif (lean_io_result_is_error(source)) return source;\nlean_dec(source);\n" ++ after)
  let runtime ← IO.FS.readFile "src/OmegaChecks/InitPort/path_io_runtime.c"
  IO.FS.withFile file .append fun h => do
    if fs then h.putStrLn "#define OMEGA_PATH_IO_FS"
    h.putStr runtime
    if fs then
      h.putStr (← convertError source env false)
      h.putStr (← convertError source env true)
    for (name, symbol, decoder) in readFunctions do
      if roots.any (·.1 == name) then h.putStr (← readWrapper source compiled name symbol decoder)
