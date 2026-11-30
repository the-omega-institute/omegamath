module

public import OmegaChecks.InitPort.NativeState
import all Lean.Compiler.LCNF.ToImpureType

open Lean Compiler.LCNF OmegaChecks.InitPort.NativeState

namespace OmegaChecks.InitPort.PathIO

public def entries : Array (Name × String × String) := #[
  (`System.FilePath.metadata, "lean_io_metadata", "omega_io_metadata"),
  (`System.FilePath.symlinkMetadata, "lean_io_symlink_metadata", "omega_io_symlink_metadata"),
  (`IO.setStdin, "lean_get_set_stdin", "omega_io_set_stdin"),
  (`IO.setStdout, "lean_get_set_stdout", "omega_io_set_stdout"),
  (`IO.setStderr, "lean_get_set_stderr", "omega_io_set_stderr"),
  (`IO.getStdin, "lean_get_stdin", "omega_io_get_stdin"),
  (`IO.getStdout, "lean_get_stdout", "omega_io_get_stdout"),
  (`IO.getStderr, "lean_get_stderr", "omega_io_get_stderr"),
  (`IO.Process.spawn, "lean_io_process_spawn", "omega_io_process_spawn"),
  (`IO.Process.Child.wait, "lean_io_process_child_wait", "omega_io_process_child_wait"),
  (`IO.Process.Child.tryWait, "lean_io_process_child_try_wait", "omega_io_process_child_try_wait"),
  (`IO.Process.Child.kill, "lean_io_process_child_kill", "omega_io_process_child_kill"),
  (`IO.Process.Child.takeStdin, "lean_io_process_child_take_stdin", "omega_io_process_child_take_stdin"),
  (`IO.Process.Child.pid, "lean_io_process_child_pid", "omega_io_process_child_pid"),
  (`IO.Process.exit, "lean_io_exit", "omega_io_exit"),
  (`IO.Process.forceExit, "lean_io_force_exit", "omega_io_force_exit"),
  (`IO.getRandomBytes, "lean_io_get_random_bytes", "omega_io_random_bytes"),
  (`IO.Prim.setAccessRights, "lean_chmod", "omega_io_set_access_rights"),
  (`IO.getEnv, "lean_io_getenv", "omega_io_get_env"),
  (`IO.FS.createDir, "lean_io_create_dir", "omega_io_create_dir"),
  (`IO.FS.removeDir, "lean_io_remove_dir", "omega_io_remove_dir"),
  (`IO.FS.removeFile, "lean_io_remove_file", "omega_io_remove_file"),
  (`IO.FS.rename, "lean_io_rename", "omega_io_rename"),
  (`IO.FS.hardLink, "lean_io_hard_link", "omega_io_hard_link"),
  (`IO.FS.realPath, "lean_io_realpath", "omega_io_real_path"),
  (`IO.FS.createTempFile, "lean_io_create_tempfile", "omega_io_create_temp_file"),
  (`IO.FS.createTempDir, "lean_io_create_tempdir", "omega_io_create_temp_dir"),
  (`IO.appPath, "lean_io_app_path", "omega_io_app_path"), (`IO.currentDir, "lean_io_current_dir", "omega_io_current_dir"),
  (`IO.Process.getCurrentDir, "lean_io_process_get_current_dir", "omega_io_process_get_current_dir"),
  (`IO.Process.setCurrentDir, "lean_io_process_set_current_dir", "omega_io_process_set_current_dir"),
  (`System.FilePath.readDir, "lean_io_read_dir", "omega_io_read_dir"),
  (`IO.FS.Handle.mk, "lean_io_prim_handle_mk", "omega_io_handle_mk"),
  (`IO.FS.Handle.lock, "lean_io_prim_handle_lock", "omega_io_handle_lock"),
  (`IO.FS.Handle.tryLock, "lean_io_prim_handle_try_lock", "omega_io_handle_try_lock"),
  (`IO.FS.Handle.unlock, "lean_io_prim_handle_unlock", "omega_io_handle_unlock"),
  (`IO.FS.Handle.isTty, "lean_io_prim_handle_is_tty", "omega_io_handle_is_tty"),
  (`IO.FS.Handle.flush, "lean_io_prim_handle_flush", "omega_io_handle_flush"),
  (`IO.FS.Handle.rewind, "lean_io_prim_handle_rewind", "omega_io_handle_rewind"),
  (`IO.FS.Handle.truncate, "lean_io_prim_handle_truncate", "omega_io_handle_truncate"),
  (`IO.FS.Handle.read, "lean_io_prim_handle_read", "omega_io_handle_read"),
  (`IO.FS.Handle.write, "lean_io_prim_handle_write", "omega_io_handle_write"),
  (`IO.FS.Handle.getLine, "lean_io_prim_handle_get_line", "omega_io_handle_get_line"),
  (`IO.FS.Handle.putStr, "lean_io_prim_handle_put_str", "omega_io_handle_put_str")]

public def convertError (source strict : Environment) (toNative : Bool) : IO String := do
  let some (.inductInfo errors) := source.find? `IO.Error | throw <| IO.userError "missing official IO.Error"
  let some (.inductInfo targetErrors) := strict.find? `Omega.IO.Error | throw <| IO.userError "missing strict IO.Error"
  unless targetErrors.ctors == errors.ctors.map (`Omega ++ ·) do throw <| IO.userError "IO.Error variants differ"
  let mut groups : Array (String × Array Nat) := #[]
  for n in errors.ctors do
    let some (.ctorInfo c) := source.find? n | throw <| IO.userError s!"missing constructor {n}"
    let some src := ctorLayoutExt.find? source n | throw <| IO.userError s!"missing official layout {n}"
    let some dest := ctorLayoutExt.find? strict (`Omega ++ n) | throw <| IO.userError s!"missing strict layout {n}"
    let tag := src.ctorInfo.cidx
    unless tag == dest.ctorInfo.cidx && dest.fieldInfo.size == src.fieldInfo.size &&
        dest.ctorInfo.size == dest.fieldInfo.size && dest.ctorInfo.usize == 0 && dest.ctorInfo.ssize == 0 do
      throw <| IO.userError s!"unexpected IO.Error layout at {n}"
    unless src.ctorInfo.usize == 0 do throw <| IO.userError s!"unexpected native IO.Error pointer-sized field {n}"
    let output := if toNative then src.ctorInfo else dest.ctorInfo
    let mut body := s!"        lean_object *out = lean_alloc_ctor(tag, {output.size}, {output.ssize});\n"
    let mut ty := c.type
    for f in src.fieldInfo, g in dest.fieldInfo do
      let .forallE _ dom rest _ := ty | throw <| IO.userError s!"unexpected type of {n}"
      let .object toIdx _ := g | throw <| IO.userError s!"expected boxed strict field of {n}"
      let code ← match f with
        | .object idx _ =>
          let (decode, encode) ← if dom == mkConst `String then pure ("omega_string_from_lean", "omega_string_to_lean")
            else if dom == mkApp (mkConst `Option [.zero]) (mkConst `String) then pure ("strict_option_string", "native_option_string")
            else throw <| IO.userError s!"unrecognized object in {n}: {dom}"
          let (conv, input, output) := if toNative then (encode, toIdx, idx) else (decode, idx, toIdx)
          pure s!"lean_ctor_set(out, {output}, {conv}(lean_ctor_get(error, {input})));\n"
        | .scalar 4 offset _ =>
          unless dom == mkConst `UInt32 do throw <| IO.userError s!"unexpected scalar in {n}"
          let address := s!"{src.ctorInfo.size} * sizeof(void*) + {offset}"
          if toNative then pure s!"lean_ctor_set_uint32(out, {address}, lean_uint32_of_nat(lean_ctor_get(error, {toIdx})));\n"
          else pure s!"lean_ctor_set(out, {toIdx}, omega_nat_from_uint64(lean_ctor_get_uint32(error, {address})));\n"
        | _ => throw <| IO.userError s!"unsupported IO.Error field layout in {n}"
      body := body ++ "        " ++ code
      ty := rest
    body := if dest.fieldInfo.isEmpty then "        return lean_box(tag);\n" else body ++ "        return out;\n"
    if let some i := groups.findIdx? (·.1 == body) then
      groups := groups.modify i fun (code, tags) => (code, tags.push tag)
    else groups := groups.push (body, #[tag])
  let cases := String.join <| groups.toList.map fun (body, tags) =>
    String.join (tags.toList.map fun tag => s!"    case {tag}:\n") ++ "    {\n" ++ body ++ "    }\n"
  let name := if toNative then "native_io_error" else "strict_io_error"
  return s!"\nstatic lean_obj_res {name}(b_lean_obj_arg error) \{\n    unsigned tag = lean_obj_tag(error);\n    switch (tag) \{\n" ++
    cases ++ "    default: lean_internal_panic_unreachable();\n    }\n}\n"

/-- Check the ownership, representations and state-token convention of a native operation. -/
public def checkABI (source compiled : Environment) (n : Name) (upstream symbol : String) : IO Unit := do
  let getters := [`IO.getStdin, `IO.getStdout, `IO.getStderr]
  let setters := [`IO.setStdin, `IO.setStdout, `IO.setStderr]
  if (getters ++ setters).contains n then
    let args := if setters.contains n then #[(IR.IRType.object, false)] else #[]
    verify source n (args ++ #[(.void, false)]) .object upstream
    verify compiled (`Omega ++ n) (args ++ #[(.tobject, false)]) .object symbol
    return
  if n == `IO.Process.spawn then
    verify source n #[(.object, false), (.void, false)] .object upstream
    verify compiled (`Omega ++ n) #[(.object, false), (.tobject, false)] .object symbol
    return
  if `IO.Process.Child |>.isPrefixOf n then
    let pid := n == `IO.Process.Child.pid
    let child := #[(IR.IRType.object, true), (.object, !(pid || n == `IO.Process.Child.takeStdin))]
    verify source n (child ++ (if pid then #[] else #[(.void, false)])) (if pid then .uint32 else .object) upstream
    verify compiled (`Omega ++ n) (child ++ (if pid then #[] else #[(.tobject, false)])) (if pid then .tobject else .object) symbol
    return
  if [`IO.Process.exit, `IO.Process.forceExit].contains n then
    verify source n #[(.erased, false), (.uint8, false), (.void, false)] .object upstream
    verify compiled (`Omega ++ n) #[(.erased, false), (.tobject, false), (.tobject, false)] .object symbol
    return
  if n == `IO.getRandomBytes then
    verify source n #[(.usize, false), (.void, false)] .object upstream
    verify compiled (`Omega ++ n) #[(.tobject, false), (.tobject, false)] .object symbol
    return
  if n == `IO.Prim.setAccessRights then
    verify source n #[(.object, true), (.uint32, false), (.void, false)] .object upstream
    verify compiled (`Omega ++ n) #[(.tobject, true), (.tobject, false), (.tobject, false)] .object symbol
    return
  if `IO.FS.Handle |>.isPrefixOf n then
    let path := n == `IO.FS.Handle.mk
    let obj := if path then IR.IRType.object else .tobject
    let extra : Array (IR.IRType × Bool) :=
      if [`IO.FS.Handle.mk, `IO.FS.Handle.lock, `IO.FS.Handle.tryLock].contains n then #[(.uint8, false)]
      else if n == `IO.FS.Handle.read then #[(.usize, false)]
      else if [`IO.FS.Handle.write, `IO.FS.Handle.putStr].contains n then #[(.object, true)] else #[]
    verify source n (#[(obj, true)] ++ extra ++ #[(.void, false)])
      (if n == `IO.FS.Handle.isTty then .uint8 else .object) upstream
    let strict := extra.map fun (t, borrow) => (if t == .object || t == .usize then .tobject else t, borrow)
    verify compiled (`Omega ++ n) (#[((.tobject : IR.IRType), true)] ++ strict ++ #[(.tobject, false)]) .object symbol
    return
  let count := if [`IO.FS.rename, `IO.FS.hardLink].contains n then 2
    else if [`IO.FS.createTempFile, `IO.FS.createTempDir, `IO.appPath, `IO.currentDir, `IO.Process.getCurrentDir].contains n then 0 else 1
  let borrow := n != `IO.FS.realPath
  verify source n (Array.replicate count (.object, borrow) ++ #[(.void, false)])
    (if n == `IO.getEnv then .tobject else .object) upstream
  verify compiled (`Omega ++ n) (Array.replicate count (.tobject, borrow) ++ #[(.tobject, false)]) .object symbol

public def checkProcesses (source strict : Environment) : IO Unit := do
  for (env, p) in [(source, Name.anonymous), (strict, `Omega)] do
    let ctor := fun (n : Name) => do
      let some (.inductInfo t) := env.find? (p ++ n) | throw <| IO.userError s!"missing {p ++ n}"
      let [c] := t.ctors | throw <| IO.userError s!"expected structure {p ++ n}"
      let some layout := ctorLayoutExt.find? env c | throw <| IO.userError s!"missing layout {c}"
      pure layout
    let spawn ← ctor `IO.Process.SpawnArgs
    let cfg ← ctor `IO.Process.StdioConfig
    let child ← ctor `IO.Process.Child
    let pair ← ctor `Prod
    let shape := fun (l : CtorLayout) (objects scalars : Nat) =>
      l.ctorInfo.cidx == 0 && l.ctorInfo.size == objects && l.ctorInfo.usize == 0 && l.ctorInfo.ssize == scalars
    unless shape spawn 5 2 && (spawn.fieldInfo matches #[.object 0 _, .object 1 _, .object 2 _, .object 3 _, .object 4 _, .scalar 1 0 _, .scalar 1 1 _]) &&
        shape cfg 0 3 && (cfg.fieldInfo matches #[.scalar 1 0 _, .scalar 1 1 _, .scalar 1 2 _]) &&
        shape child 3 0 && (child.fieldInfo matches #[.object 0 _, .object 1 _, .object 2 _]) &&
        shape pair 2 0 && (pair.fieldInfo matches #[.object 0 _, .object 1 _]) do throw <| IO.userError "unexpected process record layout"
    for (n, i) in [(`piped, 0), (`inherit, 1), (`null, 2)] do
      let some layout := ctorLayoutExt.find? env (p ++ `IO.Process.Stdio ++ n) | throw <| IO.userError s!"missing process stream mode {n}"
      unless layout.ctorInfo.cidx == i && layout.fieldInfo.isEmpty do throw <| IO.userError s!"unexpected process stream mode {n}"

public def checkMetadata (source strict : Environment) : IO Unit := do
  for (env, p) in [(source, Name.anonymous), (strict, `Omega)] do
    let native := p.isAnonymous
    let ctor := fun (n : Name) => do
      let some l := ctorLayoutExt.find? env (p ++ n) | throw <| IO.userError s!"missing metadata layout {p ++ n}"
      pure l
    let time ← ctor `IO.FS.SystemTime.mk
    let metadata ← ctor `IO.FS.Metadata.mk
    let timeFields := if native then time.fieldInfo matches #[.object 0 _, .scalar 4 0 _]
      else time.fieldInfo matches #[.object 0 _, .object 1 _]
    let fileFields := if native then metadata.fieldInfo matches #[.object 0 _, .object 1 _, .scalar 8 0 _, .scalar 1 16 _, .scalar 8 8 _]
      else metadata.fieldInfo matches #[.object 0 _, .object 1 _, .object 2 _, .scalar 1 0 _, .object 3 _]
    unless timeFields && fileFields && time.ctorInfo.cidx == 0 && time.ctorInfo.usize == 0 &&
        time.ctorInfo.size == (if native then 1 else 2) && time.ctorInfo.ssize == (if native then 4 else 0) &&
        metadata.ctorInfo.cidx == 0 && metadata.ctorInfo.usize == 0 &&
        metadata.ctorInfo.size == (if native then 2 else 4) && metadata.ctorInfo.ssize == (if native then 17 else 1) do
      throw <| IO.userError "unexpected filesystem time or metadata layout"
    for (name, i) in [(`dir, 0), (`file, 1), (`symlink, 2), (`other, 3)] do
      let kind ← ctor (`IO.FS.FileType ++ name)
      unless kind.ctorInfo.cidx == i && kind.fieldInfo.isEmpty do throw <| IO.userError "unexpected filesystem type index"
  for (ctor, i) in [(`Omega.Int.ofNat, 0), (`Omega.Int.negSucc, 1)] do
    let some l := ctorLayoutExt.find? strict ctor | throw <| IO.userError s!"missing {ctor}"
    unless l.ctorInfo.cidx == i && l.ctorInfo.size == 1 && l.ctorInfo.ssize == 0 &&
        l.ctorInfo.usize == 0 && (l.fieldInfo matches #[.object 0 _]) do throw <| IO.userError "unexpected strict timestamp integer"

public def checkStreams (source env : Environment) : IO Unit := do
  for (e, n) in [(source, `IO.FS.Stream.mk), (env, `Omega.IO.FS.Stream.mk)] do
    let some l := ctorLayoutExt.find? e n | throw <| IO.userError s!"missing stream constructor {n}"
    unless l.ctorInfo.cidx == 0 && l.ctorInfo.size == 6 && l.ctorInfo.usize == 0 && l.ctorInfo.ssize == 0 &&
        (l.fieldInfo matches #[.object 0 _, .object 1 _, .object 2 _, .object 3 _, .object 4 _, .object 5 _]) do
      throw <| IO.userError s!"unexpected stream callback layout {n}"

end OmegaChecks.InitPort.PathIO
