module
meta import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitInventory.TakeFiniteness
import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitInventory.TakeFiniteness

open Lean OmegaChecks.InitPort InitKernelPort OmegaChecks.InitBoundaries.TakeFiniteness

/-- Check the finiteness decision demanded by the pinned public equation, the identical
compiled calls and the opposite Boolean outputs proved against the strict product. -/
public def main (args : List String) : IO Unit := do
  let [lib] := args | throw <| IO.userError "expected a strict product library"
  let owner := `Init.Data.Iterators.Combinators.Monadic.Take
  let target := owner.replacePrefix `Init `OmegaInit
  unless ← (modToFilePath lib target "olean").pathExists do return
  let name := `Std.Iterators.Types.Take.Rel.eq_1
  let proof := ``oppositeFiniteTags
  let pinned ← importModules #[{module := owner}] {} (level := .exported)
  let some rule := pinned.find? name | throw <| IO.userError s!"missing {name}"
  unless !rule.isUnsafe && !rule.isPartial &&
      pinned.getModuleIdxFor? name == pinned.getModuleIdx? owner && (Kernel.check pinned {} rule.type).isOk &&
      typeNeedsConstant pinned rule.type `Classical.propDecidable do
    throw <| IO.userError s!"invalid public equation for {name}"
  let source ← importModules #[{module := `OmegaChecks.InitInventory.TakeFiniteness, importAll := true}] {} (level := .private)
  unless (source.find? name).any (fun ci => ci.isTheorem && !ci.isUnsafe && !ci.isPartial &&
      ci.type.equal rule.type) do
    throw <| IO.userError s!"the saved theorem differs from its public type"
  ((checkEquation source).run').toIO' {fileName := "<Take equation>", fileMap := default} {env := source}
  let some witness := source.find? proof | throw <| IO.userError "missing opposite tags theorem"
  let expected := Expr.forallE `dec (mkConst ``FiniteDecision [0, 0])
    (mkApp3 (mkConst ``Ne [1]) (mkConst ``Bool)
      (mkApp (mkConst ``noEdgesTag) (.bvar 0)) (mkApp (mkConst ``selfLoopTag) (.bvar 0))) .default
  unless witness.isTheorem && Kernel.isDefEqGuarded source {} witness.type expected do
    throw <| IO.userError "the witness must distinguish both compiled clients for every selector"
  (checkTagIR source).toIO' {fileName := "<Take decision clients>", fileMap := default} {env := source}
  searchPathRef.set [lib]
  let strict ← importModules #[{module := target, importAll := true}] {} (level := .private)
  if strict.contains (portName name) then return
  unless !strict.contains (portName `Classical.propDecidable) &&
      !(Kernel.check strict {} (translate portName rule.type)).isOk do
    throw <| IO.userError s!"the strict equation no longer needs the excluded selector"
  let k ← restoreEvidence source strict.toKernelEnv proof
  let _ ← replayStrict k #[portName proof]
  IO.println (toJson #[owner.toString, name.toString, (portName proof).toString]).compress
