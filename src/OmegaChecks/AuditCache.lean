import Lean
import OmegaChecks.ModuleSurface

open Lean

namespace OmegaChecks.AuditCache

/-- The importable files of a module in this search path, by extension. -/
def parts (name : Name) : IO (Array (String × System.FilePath)) := do
  let path ← findOLean name
  #["olean", "olean.server", "olean.private", "ir", "ir.sig"].filterMapM fun ext => do
    let part := path.withExtension ext
    return if ← part.pathExists then some (ext, part) else none

/-- Record all importable parts of the modules actually loaded in this search path. -/
def artifacts (env : Environment) : IO (Array (String × String)) :=
  env.allImportedModuleNames.flatMapM fun name => do
    return (← parts name).map fun (ext, part) => (s!"{name}/{ext}", part.toString)

/-- Look up one successful invocation. Its output, when present, belongs to the same record. -/
def withResult (kind : String) (args : Array String) (files : Array (String × String))
    (action : IO Unit) (report : Option System.FilePath := none) : IO Unit := do
  unless (← IO.getEnv "OMEGA_AUDIT_CACHE").isSome do return ← action
  IO.FS.withTempDir fun directory => do
    let manifest := directory / "inputs.json"
    let mut inputs := files.push ("driver/omegaAudit", (← IO.appPath).toString)
    inputs := inputs.push ("driver/lean", ((← findSysroot) / "bin" / "lean").toString)
    let data := Json.mkObj [("kind", toJson kind), ("arguments", toJson args), ("files", toJson inputs),
      ("report", toJson (report.map (·.toString)))]
    IO.FS.writeFile manifest data.compress
    let invoke := fun (operation : String) =>
      OmegaChecks.ModuleSurface.auditDriver #["cache", operation, manifest.toString]
    if (← invoke "lookup") == 0 then return
    action
    discard <| invoke "store"

end OmegaChecks.AuditCache
