module
import Lean
meta import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.StrictReplay
open Lean InitKernelPort OmegaChecks.InitPort
public def main (args : List String) : IO Unit := do
  let [lib] := args | throw <| IO.userError "expected strict lib"
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Init.Data.Range.Polymorphic.PRange}] {} (level := .exported)
  searchPathRef.set [lib]
  let visible ← importModules #[{module := `OmegaInit.Data.Range.Polymorphic.PRange}] {} (level := .exported)
  let full ← importModules #[{module := `OmegaInit.Data.Range.Polymorphic.PRange}] {} (level := .private)
  let some idx := source.getModuleIdx? `Init.Data.Range.Polymorphic.PRange | throw <| IO.userError "pinned module missing"
  let mut roots := #[]
  for n in source.header.moduleData[idx.toNat]!.constNames do
    if isPrivateName n || n.isInternalOrNum || n.hasMacroScopes then continue
    let some src := source.find? n | continue
    let dst := portName n
    let some cmp := visible.find? dst | IO.println s!"MISSING {n}"; continue
    let ty := translate portName (src.type.instantiateLevelParams src.levelParams (cmp.levelParams.map Level.param))
    unless visible.getModuleIdxFor? dst == visible.getModuleIdx? `OmegaInit.Data.Range.Polymorphic.PRange &&
      (Kernel.check visible {} ty).isOk && Kernel.isDefEqGuarded visible {} ty cmp.type do
      throw <| IO.userError s!"wrong public signature {n}"
    roots := roots.push dst
  IO.println s!"{roots.size} checked physical sites, {← replayStrict full.toKernelEnv roots} declarations in empty kernel"
