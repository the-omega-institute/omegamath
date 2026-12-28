import OmegaChecks.InitPort.StrictReplay

open Lean InitKernelPort OmegaChecks.InitPort

/-- Verify the four pinned decreasing_trivial handlers and their defining bodies in the
generated iterator module. Run this on a generated library after distributing Init. -/
def main (args : List String) : IO Unit := do
  let [library] := args | throw <| IO.userError "expected a generated library"
  initSearchPath (← findSysroot)
  let owner := `Init.Data.Iterators.Basic
  let source ← importModules #[{module := owner, importAll := true}] {}
  searchPathRef.set [library]
  let target := owner.replacePrefix `Init `OmegaInit
  let visible ← importModules #[{module := target}] {} (level := .exported)
  let full ← importModules #[{module := target, importAll := true}] {}
  let mut roots := #[]
  for i in [1:5] do
    let name := Name.str `Std s!"_aux_Init_Data_Iterators_Basic___macroRules_tacticDecreasing_trivial_{i}"
    let strictName := portName name
    let some original := source.find? name | throw <| IO.userError s!"missing official handler {name}"
    let some publicInfo := visible.find? strictName | throw <| IO.userError s!"missing exported {strictName}"
    let some restored := full.find? strictName | throw <| IO.userError s!"missing handler {strictName}"
    unless visible.getModuleIdxFor? strictName == visible.getModuleIdx? target &&
        Kernel.isDefEqGuarded visible {} (translate portName original.type) publicInfo.type do
      throw <| IO.userError s!"incorrect module or public type for {strictName}"
    let some body := original.value? true | throw <| IO.userError s!"missing official body {name}"
    let some restoredBody := restored.value? true | throw <| IO.userError s!"missing body {strictName}"
    unless Kernel.isDefEqGuarded full {} (translate portName body) restoredBody do
      throw <| IO.userError s!"incorrect handler body for {strictName}"
    roots := roots.push strictName
  let count ← replayStrict full.toKernelEnv roots
  IO.println s!"Checked four iterator tactic handlers and replayed {count} declarations without axioms."
