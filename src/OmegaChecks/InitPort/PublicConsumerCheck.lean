module
import OmegaChecks.InitInventory.FiniteSliceTypes
import OmegaChecks.InitInventory.FiniteStringFolds
import all OmegaChecks.InitInventory.OriginalType
import OmegaChecks.InitPort.CertifiedFunction
import OmegaChecks.InitPort.PublicTypeClient
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitInventory.OriginalType
meta import OmegaChecks.InitPort.PublicTypeClient
meta import OmegaChecks.InitPort.StrictReplay

open Lean InitKernelPort OmegaChecks.InitPort OmegaChecks.InitInventory

/-- Retain the input telescope and deliberately change the expected result. -/
private def falseResult : Expr → Expr
  | .forallE n type body bi => .forallE n type (falseResult body) bi
  | _ => mkConst `False

public unsafe def main (args : List String) : IO Unit := do
  let [lib, dir, category] := args | throw <| IO.userError "expected library, module directories and type check"
  unless ["finite", "projection"].contains category do throw <| IO.userError s!"unknown type check {category}"
  initSearchPath (← findSysroot)
  let officialPath ← searchPathRef.get
  for entry in (← (System.FilePath.mk dir).readDir) do
    let file := entry.path / "sites.txt"
    if !(← file.pathExists) then continue
    let owner := entry.fileName.toName
    let strictOwner := owner.replacePrefix `Init `OmegaInit
    searchPathRef.set officialPath
    let visible ← importModules #[{module := owner}] {} (level := .exported)
    enableInitializersExecution
    let official ← importModules #[{module := owner, importAll := true}] {} (loadExts := true)
    let reference ← importModules #[{module := `OmegaChecks.InitInventory.FiniteSliceTypes},
      {module := `OmegaChecks.InitInventory.FiniteStringFolds}, {module := `OmegaChecks.InitPort.LawfulLoop}] {}
    searchPathRef.set [lib]
    let strict ← importModules #[{module := strictOwner}] {} (level := .exported)
    let full ← importModules #[{module := strictOwner, importAll := true}] {}
    let mut clients := #[]
    for mod in [owner, strictOwner] do
      let header := s!"module\nprelude\nimport {mod}\nset_option autoImplicit false\nset_option linter.unusedVariables false\n"
      clients := clients ++ #[header, header]
    let mut roots := #[]
    let sites ← IO.FS.lines file
    for line in sites do
      let name := line.toName
      let some src := official.find? name | throw <| IO.userError s!"missing {name}"
      let some dst := strict.find? (portName name) | throw <| IO.userError s!"missing strict {name}"
      unless src.numLevelParams == dst.numLevelParams && full.getModuleIdxFor? dst.name == full.getModuleIdx? strictOwner do
        throw <| IO.userError s!"universe parameters or defining modules differ for {name}"
      let pinned := src.type.instantiateLevelParams src.levelParams (dst.levelParams.map Level.param)
      let missing := (translate portName pinned).getUsedConstants.filter fun d => !strict.contains d
      let mapped ← if category == "finite" then finiteInstanceType? official visible strict owner src pinned dst.type missing
        else pure none
      let mapped ← if category == "finite" && mapped.isNone then
        FiniteSliceTypes.specializedType? official visible strict owner src pinned dst.type missing else pure mapped
      let mapped := if category == "finite" && mapped.isNone then
        FiniteStringFolds.specializedType? visible strict owner src pinned dst.type missing else mapped
      if category == "finite" && mapped.isNone then
        let .checked ← checkFiniteConsumer official visible strict owner src pinned dst.type missing
          | throw <| IO.userError s!"unverified finite consumer at {name}"
      else if category == "projection" then
        let checked := match owner with
          | `Init.Data.String.Lemmas.Iterate => checkedSliceForIn visible strict owner src pinned dst.type missing
          | `Init.Classical => checkedDecisionProjection visible strict owner src pinned dst.type missing
          | `Init.Grind.Ring.Envelope | `Init.Grind.Ring.CommSemiringAdapter =>
            checkedEnvelopePowZero visible strict owner src pinned dst.type ||
            checkedOrderFields visible strict owner src pinned dst.type missing ||
            EnvelopePublicTypes.checked visible strict owner src pinned dst.type
          | `Init.Internal.Order.Basic =>
            let orders := [`Lean.Order.ImplicationOrder.instOrder, `Lean.Order.ReverseImplicationOrder.instOrder]
            missing.any (fun n => orders.contains (originalName n)) &&
              checkedOrderFields visible strict owner src pinned dst.type missing
          | _ => false
        unless src.isTheorem && checked do throw <| IO.userError s!"unverified public projection for {name}"
      let common := if mapped.isSome then pinned else translate originalName dst.type
      let lifted := mapped.getD (translate portName common)
      let wrong := falseResult common
      unless (Kernel.check visible {} common).isOk && Kernel.isDefEqGuarded visible {} common pinned &&
          (Kernel.check strict {} lifted).isOk && Kernel.isDefEqGuarded strict {} lifted dst.type &&
          (Kernel.check visible {} wrong).isOk && !Kernel.isDefEqGuarded visible {} common wrong do
        throw <| IO.userError s!"cannot certify the complete public type for {name}"
      if name == `Std.Slice.Internal.toListRev_eq_toListRev_iter then
        for (env, statement, reverse, forward) in [
            (visible, common, `Std.Iter.toListRev, `Std.Iter.toList),
            (strict, lifted, portName `Std.Iter.Total.toListRev, portName `Std.Iter.Total.toList)] do
          let changed := statement.replace fun
            | .const n ls => if n == reverse then some (.const forward ls) else none
            | _ => none
          unless (Kernel.check env {} changed).isOk && !Kernel.isDefEqGuarded env {} statement changed do
            throw <| IO.userError s!"reversing only one collector was not distinguished at {name}"
      if name == `Std.Iter.intercalateString_eq then
        for (env, statement, intercalate, empty) in [
            (visible, common, `String.intercalate, mkStrLit ""),
            (strict, lifted, portName `String.intercalate, OmegaChecks.InitCompiler.RootNames.stringTerm "")] do
          let changed := statement.replace fun call => do
            guard (call.isAppOfArity intercalate 2)
            return mkApp2 call.getAppFn empty call.getAppArgs[1]!
          unless (Kernel.check env {} changed).isOk && !Kernel.isDefEqGuarded env {} statement changed do
            throw <| IO.userError s!"replacing the separator with the empty string was not distinguished at {name}"
      roots := roots.push dst.name
      for rule in LawfulLoop.publicOperations do
        if lifted.getUsedConstants.contains (portName rule.helper) then roots := roots.push (portName rule.helper)
      for (helper, _, _) in FiniteSliceTypes.agreements ++ FiniteStringFolds.agreements do
        if lifted.getUsedConstants.contains (portName helper) then roots := roots.push (portName helper)
      let statements := #[(common, name), (wrong, name), (lifted, dst.name), (falseResult lifted, dst.name)]
      -- The pinned code generator exposes these elimination rules to logical clients only.
      let logical := (src matches .recInfo _) || (name.getString! == "recOn" &&
        (official.find? (name.getPrefix ++ `rec)).any (fun ci => ci matches .recInfo _))
      for (typ, term) in statements, i in [:4] do
        clients := clients.modify i (· ++ PublicTypeClient.client typ term dst.levelParams (!logical))
    for rule in LawfulLoop.publicOperations do
      if roots.contains (portName rule.helper) then
        discard <| checkCertifiedFunction full reference (translate originalName) rule.owner
          (portName rule.helper) rule.reference rule.agreement
    for (helper, ref, agreement) in FiniteSliceTypes.agreements do
      if roots.contains (portName helper) then
        discard <| checkCertifiedFunction full reference (translate originalName) FiniteSliceTypes.owner
          (portName helper) ref agreement
    for (helper, ref, agreement) in FiniteStringFolds.agreements do
      if roots.contains (portName helper) then
        discard <| checkCertifiedFunction full reference (translate originalName) (FiniteStringFolds.ownerFor helper)
          (portName helper) ref agreement
    let _ ← replayStrict full.toKernelEnv roots
    for body in clients, filename in ["Official", "OfficialChanged", "Strict", "StrictChanged"] do
      IO.FS.writeFile (entry.path / (filename ++ ".lean")) body
    for name in sites do IO.println (toJson #[owner.toString, name]).compress
