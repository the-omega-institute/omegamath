import Lean
import Lean.Elab.ParseImportsFast

open Lean

namespace OmegaChecks.ModuleSurface

def isBasis (owner : Name) : Bool :=
  owner.getRoot == `OmegaInit || owner.getRoot == `OmegaMathlib

private def counterpart (owner : Name) : Name :=
  owner.replacePrefix owner.getRoot (if owner.getRoot == `OmegaInit then `Init else `Mathlib)

private partial def findCheckout (dir : System.FilePath) : IO (Option System.FilePath) := do
  if ← (dir / "src/OmegaChecks/check.py").pathExists then return some dir
  match dir.parent with
  | some parent => findCheckout parent
  | none => return none

/-- Find the checkout from the audit executable or a Lean script run inside it. -/
def checkoutRoot : IO System.FilePath := do
  let app ← IO.FS.realPath (← IO.appPath)
  if let some dir := app.parent then
    if let some root ← findCheckout dir then return root
  let cwd ← IO.currentDir
  if let some root ← findCheckout cwd then return root
  throw <| IO.userError s!"could not locate OmegaChecks from {app} or {cwd}"

/-- Run a reference workspace command with its own search path. -/
def referenceLake (args : Array String) : IO IO.Process.SpawnArgs := do
  let cwd := (← checkoutRoot) / "checks/mathlib"
  return {
    cmd := "lake"
    args := args
    cwd := some cwd
    env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]
  }

/-- Resolve the Mathlib import index through the pinned Lake dependency. -/
private def mathlibIndex : IO System.FilePath := do
  let result ← IO.Process.output (← referenceLake #["query", "@mathlib/+Mathlib:lean"])
  unless result.exitCode == 0 do
    throw <| IO.userError s!"could not locate the pinned Mathlib sources: {result.stderr}"
  return result.stdout.trimAscii.toString

/-- Include modules independently of the presence of local mathematical declarations. -/
def officialModules (strict : Environment) (lib : System.FilePath) : IO (Array Name) := do
  let mut modules := #[]
  let mut mathlibDir := none
  for owner in strict.allImportedModuleNames do
    if !isBasis owner || owner == `OmegaMathlib then continue
    let official := counterpart owner
    let file ← if owner.getRoot == `OmegaInit then pure (modToFilePath lib official "olean")
      else
        let dir ← match mathlibDir with
          | some dir => pure dir
          | none =>
            let some dir := (← mathlibIndex).parent
              | throw <| IO.userError "missing directory for the pinned Mathlib index"
            pure dir
        mathlibDir := some dir
        pure (modToFilePath dir official "lean")
    unless ← file.pathExists do
      throw <| IO.userError s!"no official module {official} for {owner}"
    modules := modules.push official
  return modules

/-- The modules exposed when a consumer imports this root alone. -/
def publicClosure (env : Environment) (root : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while let some owner := pending.back? do
    pending := pending.pop
    unless seen.contains owner do
      seen := seen.insert owner
      let some idx := env.getModuleIdx? owner | throw <| IO.userError s!"missing module {owner}"
      for dep in env.header.moduleData[idx]!.imports do
        if dep.isExported then pending := pending.push dep.module
  return seen

/-- Read the Mathlib import index without requiring a full Mathlib build. Init's
compiled umbrella is shipped with Lean and its public imports can be followed directly. -/
private def checkUmbrella (env : Environment) (port : Name) (idx : ModuleIdx) : IO Unit := do
  let exports ← if port == `OmegaMathlib then do
    let path ← mathlibIndex
    let header ← Lean.parseImports' (← IO.FS.readFile path) path.toString
    pure <| NameSet.ofList ((header.imports.filter (·.isExported)).map (·.module)).toList
  else do
    let reference ← importModules #[{module := `Init}] {} (level := .exported)
    publicClosure reference `Init
  let data := env.header.moduleData[idx]!
  unless data.constNames.isEmpty do
    throw <| IO.userError s!"the {port} umbrella must contain only public imports of checked ports"
  for dep in data.imports do
    unless dep.isExported && !dep.importAll && dep.module.getRoot == port && exports.contains (counterpart dep.module) do
      throw <| IO.userError s!"unmatched {port} umbrella import {dep.module}"
  unless (aliasExtension.getModuleEntries env idx).isEmpty do
    throw <| IO.userError s!"unmatched export alias in the {port} umbrella"
  unless (classExtension.getModuleEntries env idx).isEmpty do
    throw <| IO.userError s!"unmatched class registration in the {port} umbrella"

/-- The opaque .olean payload can be decoded only by its registered extension. Unknown
extension kinds therefore require a correspondence before a port can expose them. -/
private def supportedExtension (name : Name) : Bool :=
  [-- Compiled interface registrations checked by the port and kernel-interface audits.
   aliasExtension.name, classExtension.name, Meta.simpExtension.ext.name, auxRecExt.name,
   protectedExt.name, matchPatternAttr.ext.name, Elab.Term.elabAsElim.ext.name, reducibilityCoreExt.name,
   -- Module provenance, compiled representation and kernel bookkeeping in the pinned toolchain.
   `Lean.namespacesExt, `Lean.noncomputableExt, `Lean.Compiler.inlineAttrs, `Lean.exportedAxiomsExt,
   `Lean.privateConstKindsExt, `Lean.modPkgExt, `Lean.IR.declMapExt, `Lean.Compiler.LCNF.baseExt,
   `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.trivialStructureInfoExt,
   `Lean.Compiler.LCNF.monoTypeExt, `Lean.Compiler.LCNF.impureTypeExt,
   `Lean.Compiler.LCNF.impureTrivialStructureInfoExt, `Lean.Compiler.LCNF.ctorLayoutExt,
   `Lean.indirectModUseExt, `Lean.deprecatedModuleExt].contains (privateToUserName name)

private def checkElaboration (env : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  for entry in reducibilityExtraExt.ext.getModuleEntries env idx do
    let (name, _) := match entry with
      | .global value | .scoped _ value => value
    throw <| IO.userError s!"unverified public reducibility override for {name} in {owner}"
  let extensions := #[
    ("parser", (Parser.parserExtension.ext.getModuleEntries env idx).size),
    ("macro", (Elab.macroAttribute.ext.ext.getModuleEntries env idx).size),
    ("term elaborator", (Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx).size),
    ("instance", (Meta.instanceExtension.ext.getModuleEntries env idx).size)]
  for (kind, count) in extensions do
    if count != 0 then
      throw <| IO.userError s!"no elaboration correspondence for public {kind} entries in {owner}"
  for (ext, entries) in env.header.moduleData[idx]!.entries do
    unless entries.isEmpty || supportedExtension ext do
      throw <| IO.userError s!"no elaboration correspondence for public environment extension {ext} in {owner}"

private abbrev ClassParameters := Array Nat × Array Nat

private def classParameters (env : Environment) (modules : Array ModuleIdx) : NameMap ClassParameters :=
  modules.foldl (init := {}) fun classes idx =>
    (classExtension.getModuleEntries env idx).foldl (init := classes) fun m entry =>
      m.insert entry.name (entry.outParams, entry.outLevelParams)

private def checkClasses (strict reference : Environment) (owner : Name) (idx : ModuleIdx)
    (strictClasses officialClasses : NameMap ClassParameters) : IO Unit := do
  -- Registrations can target an imported declaration, including a universe-output override.
  let registered := (classExtension.getModuleEntries strict idx).map (·.name)
  for name in registered ++ strict.header.moduleData[idx]!.constNames do
    if isPrivateName name || name.isInternal then continue
    let upstream := name.replacePrefix `Omega .anonymous
    if (registered.contains name && !reference.contains upstream) ||
        strictClasses.get? name != officialClasses.get? upstream then
      throw <| IO.userError s!"public class registration mismatch for {name} in {owner}"

private def checkSimp (strict reference : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  for entry in Meta.simpExtension.ext.getModuleEntries strict idx do
    -- Unfolding a public definition needs the same upstream instruction and the
    -- definition-level body check. The public rule must not reveal a sealed implementation.
    let .global (.toUnfold name) := entry
      | throw <| IO.userError s!"no correspondence for public simp rewrite or scoped entry in {owner}"
    let upstream := name.replacePrefix `Omega .anonymous
    let isExposed := (strict.find? name).any (· matches .defnInfo _)
    let equivalent := reference.allImportedModuleNames.any fun moduleName => Id.run do
      let some i := reference.getModuleIdx? moduleName | return false
      return (Meta.simpExtension.ext.getModuleEntries reference i).any fun
        | .global (.toUnfold n) => n == upstream
        | _ => false
    unless isExposed && equivalent do
      throw <| IO.userError s!"unmatched public simp unfolding for {name} in {owner}"

/-- Check a port as seen by a consumer importing it alone. Re-exported foundation
declarations and alias targets are mathematical roots, even in a declaration-free module. -/
def check (strict : Environment) : IO (Array (Name × Name)) := do
  let mut roots : NameMap Name := {}
  for port in strict.allImportedModuleNames do
    if !isBasis port then continue
    let some idx := strict.getModuleIdx? port | throw <| IO.userError s!"missing module {port}"
    checkElaboration strict port idx
    if port == port.getRoot then
      unless (Meta.simpExtension.ext.getModuleEntries strict idx).isEmpty do
        throw <| IO.userError s!"unmatched simp registration in the {port} umbrella"
      checkUmbrella strict port idx
      continue
    let official := counterpart port
    let reference ← importModules #[{module := official}] {} (level := .exported)
    let officialClasses := classParameters reference (Array.range reference.header.modules.size)
    let visible ← publicClosure strict port
    let visibleIndices := (Array.range strict.header.modules.size).filter fun i =>
      visible.contains strict.header.moduleNames[i]!
    let strictClasses := classParameters strict visibleIndices
    for owner in visible do
      let some idx := strict.getModuleIdx? owner | throw <| IO.userError s!"missing module {owner}"
      if owner != port then checkElaboration strict owner idx
      let data := strict.header.moduleData[idx]!
      checkClasses strict reference owner idx strictClasses officialClasses
      checkSimp strict reference owner idx
      if data.imports.any (fun dep => dep.isExported && dep.importAll) then
        throw <| IO.userError s!"unverified public import all exposed by {owner}"
      for name in data.constNames do
        if isPrivateName name || name.isInternal then continue
        let expected := counterpart owner
        let translated := name.replacePrefix `Omega .anonymous
        unless reference.contains translated do
          throw <| IO.userError s!"{official} does not publicly expose {translated} for {name} in {port}"
        unless isProtected strict name == isProtected reference translated do
          throw <| IO.userError s!"protected modifier mismatch for {name} in {official}"
        if hasMatchPatternAttribute strict name && !hasMatchPatternAttribute reference translated then
          throw <| IO.userError s!"unmatched match_pattern attribute for {name} in {official}"
        if Elab.Term.elabAsElim.hasTag strict name && !Elab.Term.elabAsElim.hasTag reference translated then
          throw <| IO.userError s!"unmatched elab_as_elim attribute for {name} in {official}"
        roots := roots.insert name expected
      for (alias, target) in aliasExtension.getModuleEntries strict idx do
        let officialAlias := alias.replacePrefix `Omega .anonymous
        let officialTarget := target.replacePrefix `Omega .anonymous
        let resolved := ResolveName.resolveGlobalName reference {} .anonymous [] officialAlias
        unless resolved == [(officialTarget, [])] do
          throw <| IO.userError s!"unmatched public alias {alias} for {target} exposed by {port} in {official}"
        let some home := strict.getModuleIdxFor? target | throw <| IO.userError s!"unknown alias target {target}"
        roots := roots.insert target (counterpart strict.header.moduleNames[home]!)
  return roots.toList.toArray

end OmegaChecks.ModuleSurface
