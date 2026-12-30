import Lean
import Lean.Replay
import OmegaChecks.InitPort.HostedProjection
import OmegaChecks.AuditCache
import OmegaChecks.AxiomDependencies
import OmegaChecks.Interface
import OmegaChecks.ModuleSurface
import OmegaChecks.InitPort.UnsafeRuntime

open Lean

private def isStrict (name : Name) : Bool :=
  [`OmegaInit, `OmegaMathlib, `OmegaMath].contains name.getRoot

/-- Check every import edge, including private and transitive imports of the selected roots. -/
private def checkLayers (env : Environment) : IO Unit := do
  for (owner, data) in env.header.moduleNames.zip env.header.moduleData do
    if isStrict owner then
      let allowed := if owner.getRoot == `OmegaInit then [`OmegaInit]
        else if owner.getRoot == `OmegaMathlib then [`OmegaInit, `OmegaMathlib]
        else [`OmegaInit, `OmegaMathlib, `OmegaMath]
      for dep in data.imports do
        unless allowed.contains dep.module.getRoot do
          throw <| IO.userError s!"forbidden strict import: {owner} imports {dep.module}"

private def restoreMathlibComparison (modules : Array Name) (targets : Array String) : IO Unit := do
  try
    let probe ← OmegaChecks.ModuleSurface.referenceLake
      (#["--no-cache", "--no-build", "build"] ++ targets)
    let status ← (← IO.Process.spawn probe).wait
    if status == 3 then
      IO.FS.withTempDir fun cache => do
        let get ← OmegaChecks.ModuleSurface.referenceLake
          (#["exe", "cache", "get"] ++ modules.map Name.toString)
        let status ← (← IO.Process.spawn { get with
          env := get.env.push ("MATHLIB_CACHE_DIR", some cache.toString) }).wait
        if status != 0 then
          IO.eprintln s!"Mathlib comparison cache exited {status}. Lake will build any missing interfaces."
    else if status != 0 then
      IO.eprintln s!"Mathlib comparison cache probe exited {status}. Continuing with the ordinary Lake build."
  catch e =>
    IO.eprintln s!"Mathlib comparison cache unavailable: {e}. Continuing with the ordinary Lake build."

/-- Compare public names and defining modules in a separate upstream environment. -/
private def checkUpstreamNames (strict publicStrict : Environment) : IO Unit := do
  let sysroot ← findSysroot
  let lib ← getLibDir sysroot
  let physical ← OmegaChecks.InitCompiler.naturalNames
  initSearchPath sysroot [lib]
  let mut owners ← OmegaChecks.ModuleSurface.officialModules strict lib
  let mathlib := owners.filter (·.getRoot == `Mathlib)
  let targets := mathlib.map fun name => s!"@mathlib/+{name}:olean"
  unless owners.isEmpty do
    if !mathlib.isEmpty && (← IO.getEnv "OMEGA_RESTORE_MATHLIB_COMPARISON") == some "1" then
      restoreMathlibComparison mathlib targets
    let support := #["+OmegaChecks.Interface.Equations", "+OmegaChecks.InitCompiler.ProofRules"]
    let build ← OmegaChecks.ModuleSurface.referenceLake (#["build"] ++ support ++ targets)
    let proc ← IO.Process.spawn build
    unless (← proc.wait) == 0 do throw <| IO.userError s!"failed to build upstream interfaces {owners}"
    let reference ← IO.Process.output (← OmegaChecks.ModuleSurface.referenceLake #["env", "printenv", "LEAN_PATH"])
    unless reference.exitCode == 0 do
      throw <| IO.userError s!"failed to locate upstream artifacts: {reference.stderr}"
    searchPathRef.set (lib :: System.SearchPath.parse reference.stdout.trimAscii.toString)
  let syntaxSupport ← OmegaChecks.InitCompiler.AutoParam.checkedNames strict
  let mut bindings := #[]
  for (name, _) in strict.constants.toList do
    let some idx := strict.getModuleIdxFor? name | continue
    let owner := strict.header.moduleNames[idx]!
    if !isStrict owner || isPrivateName name || name.isInternal then continue
    if syntaxSupport.contains name || OmegaChecks.InitPort.NativeQuot.isSupport owner name then continue
    unless name.getRoot == `Omega || OmegaChecks.InitCompiler.RootNames.isPrimitive owner name ||
        (owner == `OmegaInit.Prelude && physical.contains name) do
      throw <| IO.userError s!"public name outside Omega: {name} in {owner}"
    if owner.getRoot == `OmegaMath then continue
    let upstream := if owner.getRoot == `OmegaInit then `Init else `Mathlib
    let official := owner.replacePrefix owner.getRoot upstream
    bindings := bindings.push (name, official)
    if !owners.contains official then owners := owners.push official
  if owners.isEmpty then
    initSearchPath sysroot [lib]
    discard <| OmegaChecks.ModuleSurface.check publicStrict (some strict)
    return
  owners := owners.push `OmegaChecks.Interface.Equations
  let reference ← importModules (owners.map fun moduleName => {module := moduleName}) {}
  for owner in reference.allImportedModuleNames do
    if isStrict owner then
      throw <| IO.userError s!"standard interface evidence imports a strict implementation: {owner}"
  for (name, owner) in bindings do
    let counterpart := name.replacePrefix `Omega Name.anonymous
    let some idx := reference.getModuleIdxFor? counterpart
      | throw <| IO.userError s!"missing official declaration {counterpart} in {owner} for {name}"
    let actual := reference.header.moduleNames[idx]!
    unless OmegaChecks.Interface.declaredIn reference counterpart owner do
      if actual == owner then
        throw <| IO.userError s!"the active official declaration {counterpart} differs from the entry stored in {owner}"
      throw <| IO.userError s!"official owner of {counterpart} is {actual}, expected {owner}"
  let reexports ← OmegaChecks.ModuleSurface.check publicStrict (some strict)
  let support := OmegaChecks.InitPort.LawfulLoop.publicOperations.toArray.filterMap fun rule =>
    let name := InitKernelPort.portName rule.helper
    if strict.contains name then some (name, rule.owner) else none
  let slices := OmegaChecks.InitInventory.FiniteSliceTypes.agreements.filterMap fun (h, _, _) =>
    let n := InitKernelPort.portName h
    if strict.contains n then some (n, OmegaChecks.InitInventory.FiniteSliceTypes.owner) else none
  let folds := OmegaChecks.InitInventory.FiniteStringFolds.agreements.filterMap fun (h, _, _) =>
    let n := InitKernelPort.portName h
    if strict.contains n then some (n, OmegaChecks.InitInventory.FiniteStringFolds.ownerFor h) else none
  OmegaChecks.Interface.check strict publicStrict reference (bindings ++ reexports ++ support ++ slices ++ folds)
  IO.println s!"Upstream names and owning modules matched for {bindings.size} declarations in {owners}."

private def replayStrict (env : Environment) : IO Unit := do
  let constants := env.constants.toList
  let axioms := OmegaChecks.axiomDependencies env (constants.toArray.map (·.1))
  for (name, info) in constants do
    if (info.isUnsafe && !OmegaChecks.InitPort.UnsafeRuntime.isOriginal info true) || info.isPartial || info.isAxiom then
      throw <| IO.userError s!"inadmissible declaration {name}"
    if let some found := axioms[name]? then
      throw <| IO.userError s!"{name} depends on {found}"
  discard <| OmegaChecks.InitPort.UnsafeRuntime.replay env.constants.map₁

/-- Replay the imported artifacts in an empty kernel environment. -/
private def audit (roots : List String) (path label : String)
    (expected : Option (List String)) (cacheArgs : Option (Array String) := none) : IO (List String) := do
  searchPathRef.set (System.SearchPath.parse path)
  let imports := roots.toArray.map fun name => { module := name.toName : Import }
  let env ← importModules imports {}
  -- Each basis module is independently importable, including privately imported dependencies.
  let basis := env.allImportedModuleNames.filter OmegaChecks.ModuleSurface.isBasis
  -- Server imports also load the separately persisted editor extension entries.
  let publicStrict ← importModules (basis.map fun name => {module := name}) {} (level := .server)
  checkLayers env
  OmegaChecks.InitPort.NativeQuot.checkSupport env
  OmegaChecks.InitPort.NativeQuot.checkSupport publicStrict .exported
  let actual := env.allImportedModuleNames.toList.map Name.toString
  if let some modules := expected then
    unless actual.mergeSort == modules.mergeSort do
      throw <| IO.userError s!"module closure differs: found {actual}, expected {modules}"
  else
    for name in actual do
      unless isStrict name.toName do
        throw <| IO.userError s!"unexpected strict library import {name}"
  if let some args := cacheArgs then
    OmegaChecks.AuditCache.withResult "strict-kernel" args (← OmegaChecks.AuditCache.artifacts env)
      (replayStrict env)
  else
    replayStrict env
  checkUpstreamNames env publicStrict
  let count := env.constants.map₂.foldl (fun n _ _ => n + 1) env.constants.map₁.size
  IO.println s!"{label}: {actual.length} modules, {count} declarations, zero axioms, kernel replay verified"
  return actual

/-- Pin the expected closure before import so the cache and kernel read the same files. -/
private def stageStrict (stage : System.FilePath) (modules : List String) : IO Unit := do
  for m in modules.eraseDups do
    -- Imported names must map beneath this private directory.
    unless (m.splitOn ".").all (fun s => !s.isEmpty && s.toList.all
        (fun c => c.isAlphanum || c == '_' || c == '\'')) do
      throw <| IO.userError s!"unsupported module path {m}"
    let source ← findOLean m.toName
    let target := modToFilePath stage m.toName "olean"
    IO.FS.createDirAll target.parent.get!
    for ext in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] do
      let part := source.withExtension ext
      if ext == "olean" || (← part.pathExists) then
        IO.FS.writeBinFile (target.withExtension ext) (← IO.FS.readBinFile part)

private def auditExactRoots (roots : List String) (path : String) (expected : List String) : IO Unit := do
  unless (← IO.getEnv "OMEGA_AUDIT_CACHE").isSome do
    discard <| audit roots path "Omega" (some expected)
    return
  IO.FS.withTempDir fun stage => do
    searchPathRef.set (System.SearchPath.parse path)
    try stageStrict stage expected catch _ =>
      discard <| audit roots path "Omega" (some expected)
      return
    let args := (["--exact-roots"] ++ roots ++ ["--"] ++ expected).toArray
    discard <| audit roots stage.toString "Omega" (some expected) (some args)

/-- Measure the published declarations in the official environment, including proof dependencies. -/
private def reportOfficialAxioms (strict official : Environment) (modules : Array Name) (path : String) : IO Unit := do
  let mut names : NameSet := {}
  for owner in official.header.modules, data in official.header.moduleData do
    if modules.contains owner.module then
      for n in data.constNames do
        unless n.isInternal || isPrivateName n do names := names.insert n
  for owner in strict.header.modules, data in strict.header.moduleData do
    if [`OmegaInit, `OmegaMathlib].contains owner.module.getRoot then
      for n in data.constNames do
        unless n.isInternal || isPrivateName n do names := names.insert (n.replacePrefix `Omega .anonymous)
  let axioms := OmegaChecks.axiomDependencies official names.toArray
  let mut rows := #[]
  for name in names.toList.mergeSort Name.lt do
    let some idx := official.getModuleIdxFor? name | throw <| IO.userError s!"missing official declaration {name}"
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson official.header.moduleNames[idx]!.toString),
      ("axioms", toJson ((axioms.getD name #[]).map Name.toString))]
  let report := Json.mkObj [("backend", "mathlib"), ("consumerModules", toJson (modules.map Name.toString)),
    ("declarations", toJson rows)]
  IO.FS.writeFile path (report.compress ++ "\n")
  IO.println s!"Measured official axiom dependencies for {names.size} declarations."

private def testLibrary (selected : List String) : IO Unit := do
  let args := #["check", "--library"] ++ selected.toArray
  let restore := (← IO.getEnv "CHRONO_CHECK_SOURCE") == some "ci"
  let env := #[("OMEGA_RESTORE_MATHLIB_COMPARISON", if restore then some "1" else none)]
  unless (← OmegaChecks.ModuleSurface.auditDriver args env) == 0 do
    throw <| IO.userError "Omega library test failed"

def main (args : List String) : IO Unit := do
  let (projection?, args) := match args with
    | "--hosted-consumer" :: raw :: view :: rest => (some (raw, view), "--consumer" :: rest)
    | _ => (none, args)
  if let "--consumer" :: strictPath :: officialPath :: names := args then
    let clients := names.takeWhile (· != "--basis")
    let modules := clients.toArray.map String.toName
    let ports := (names.drop (clients.length + 1)).toArray.map String.toName
    if modules.isEmpty && ports.isEmpty then
      throw <| IO.userError "consumer comparison requires at least one module or standard port"
    unless ports.all OmegaChecks.ModuleSurface.isBasis do throw <| IO.userError "invalid standard port"
    let imports := (modules ++ ports).map fun moduleName => { module := moduleName : Import }
    let strictSearchPath := System.SearchPath.parse strictPath
    searchPathRef.set strictSearchPath
    let strict ← importModules imports {}
    let mode ← IO.getEnv "OMEGA_CACHE_CONSUMER_MODE"
    let report := (← IO.getEnv "OMEGA_OFFICIAL_AXIOM_REPORT").map System.FilePath.mk
    let cacheable := (← IO.getEnv "OMEGA_AUDIT_CACHE").isSome &&
      (← IO.getEnv "OMEGA_FROZEN_INVENTORY").isNone && (← IO.getEnv "OMEGA_FROZEN_CERTIFICATE").isNone &&
      ((mode == some "common-interface" && report.isNone) || (mode == some "official-interface" && report.isSome))
    -- Resolve hosted modules while the path still includes their official Init dependencies.
    let strictFiles ← if cacheable then OmegaChecks.AuditCache.artifacts strict else pure #[]
    -- Public visibility is needed for the foundation equations. Consumers may also
    -- use Lean's legacy format, which cannot be imported in an exported context.
    let basis := strict.allImportedModuleNames.filter fun name =>
      name.getRoot == `OmegaInit || name.getRoot == `OmegaMathlib
    let isolated ← if let some (raw, view) := projection? then do
      let foundations := strict.allImportedModuleNames.filter isStrict
      unless strictSearchPath.head? == some (System.FilePath.mk view) do
        throw <| IO.userError "expected the verified projection first on the hosted import path"
      OmegaChecks.HostedProjection.verify raw view foundations (System.SearchPath.parse officialPath)
      searchPathRef.set [raw]
      let isolated ← importModules (foundations.map fun name => {module := name}) {}
      checkLayers isolated
      pure isolated
    else pure strict
    let publicStrict ← importModules (basis.map fun name => {module := name}) {} (level := .server)
    let basisFiles ← if cacheable && projection?.isSome then OmegaChecks.AuditCache.artifacts isolated else pure #[]
    searchPathRef.set (System.SearchPath.parse officialPath)
    let official ← importModules (imports.push { module := `OmegaChecks.Interface.Equations }) {}
    let compare : IO Unit := do
      for (owner, data) in official.header.moduleNames.zip official.header.moduleData do
        if owner.getRoot == `OmegaInit || owner.getRoot == `OmegaMathlib then
          unless data.constants.isEmpty do
            throw <| IO.userError s!"official import adapter {owner} contains declarations"
      let inventory : Array OmegaChecks.Interface.FrozenInventory ←
        if let some path ← IO.getEnv "OMEGA_FROZEN_INVENTORY" then
          -- Strict foundation modules may not be official alias facades.
          checkLayers isolated
          IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
        else pure #[]
      let certified ← OmegaChecks.Interface.checkConsumers strict publicStrict official modules strictSearchPath inventory (some isolated)
      if let some path ← IO.getEnv "OMEGA_FROZEN_CERTIFICATE" then
        IO.FS.writeFile path ((toJson certified).compress ++ "\n")
      if let some report := report then
        reportOfficialAxioms isolated official modules report.toString
    if cacheable then
      let officialFiles ← OmegaChecks.AuditCache.artifacts official
      let files := basisFiles.map (fun (name, file) => ("basis/" ++ name, file)) ++
        strictFiles.map (fun (name, file) => ("strict/" ++ name, file)) ++
        officialFiles.map (fun (name, file) => ("reference/" ++ name, file))
      OmegaChecks.AuditCache.withResult mode.get! names.toArray files compare report
    else compare
  else if let "--exact-roots" :: path :: names := args then
    let roots := names.takeWhile (· != "--")
    let "--" :: expected := names.drop roots.length | throw <| IO.userError "missing expected module closure"
    if roots.isEmpty then throw <| IO.userError "expected at least one audit root"
    auditExactRoots roots path expected
  else if let "--exact" :: root :: path :: expected := args then
    discard <| audit [root] path root (some expected)
  else
    testLibrary args
