import Lean
import OmegaChecks.DeclarationSite
import OmegaChecks.InitCompiler.Translation
open Lean

/-- Check the exported proof bodies owned by TakeDrop, including equation names
that Lean also serializes in List.Impl. The visible theorem may come from either owner. -/
private def checkEquations (pinned env : Environment) : IO Unit := do
  let owner := `OmegaInit.Data.List.TakeDrop
  let source := pinned.header.moduleData[(pinned.getModuleIdx? `Init.Data.List.TakeDrop).get!]!
  let installed := env.header.moduleData[(env.getModuleIdx? owner).get!]!
  for original in source.constants do
    if original.isTheorem then
      let name := InitKernelPort.portName original.name
      let some entry := installed.constants.find? (·.name == name) | continue
      unless entry.isTheorem && OmegaChecks.Interface.declaredIn env name owner do
        throw <| IO.userError s!"missing exported TakeDrop proof for {name}"
  let application := mkApp2 (mkConst `Omega.List.take.eq_2 [.zero]) (mkConst `Nat) (mkNatLit 2)
  unless (Kernel.check env {} application).isOk do
    throw <| IO.userError "List.take.eq_2 cannot be applied to Nat and 2"

def main (args : List String) : IO Unit := do
  let [lib] := args | throw <| IO.userError "expected the strict library directory"
  initSearchPath (← findSysroot)
  let pinned ← importModules #[{module := `Init.Data.List.TakeDrop}] {} (level := .exported)
  searchPathRef.set [lib]
  let takeDrop := `OmegaInit.Data.List.TakeDrop
  let impl := `OmegaInit.Data.List.Impl
  for order in #[#[takeDrop], #[takeDrop, impl], #[impl, takeDrop]] do
    checkEquations pinned (← importModules (order.map ({module := ·})) {} (level := .exported))
  for root in #[`OmegaInit.Data.Array.Extract, `OmegaInit.System.IOError] do
    let full ← importModules #[{module := root, importAll := true}] {} (level := .private)
    let basis := full.allImportedModuleNames.filter (`OmegaInit).isPrefixOf
    checkEquations pinned (← importModules (basis.map ({module := ·})) {} (level := .server))
