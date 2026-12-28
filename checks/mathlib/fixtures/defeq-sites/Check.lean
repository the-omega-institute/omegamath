import OmegaChecks.ModuleSurface

open Lean

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected compiled fixture directory"
  let lib ← getLibDir (← findSysroot)
  searchPathRef.set [dir, lib]
  let owners := #[`OmegaInit.DefEqSiteA, `OmegaInit.DefEqSiteB]
  let mods := owners.map fun n => {module := n : Import}
  let strict ← importModules mods {} (level := .server)
  let full ← importModules mods {} (level := .private)
  for owner in owners do
    let ref ← importModules #[{module := owner.replacePrefix `OmegaInit `Init}] {} (level := .exported)
    OmegaChecks.ModuleSurface.checkDefEqTags strict full ref owner (strict.getModuleIdx? owner).get!
