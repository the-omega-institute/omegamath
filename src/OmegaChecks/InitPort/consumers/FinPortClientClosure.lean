import Lean
open Lean

def main (args : List String) : IO Unit := do
  let source :: roots := args | throw <| IO.userError "expected source and roots"
  searchPathRef.set [source]
  let env ← importModules (roots.toArray.map fun name => {module := name.toName, importAll := true}) {} (level := .private)
  for n in env.header.moduleNames do IO.println n
