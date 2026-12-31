module
public import Lean
import OmegaChecks.InitPort.ReferenceSpecialization
meta import OmegaChecks.InitPort.ReferenceSpecialization
import OmegaChecks.InitPort.LawfulLoop
meta import OmegaChecks.InitPort.LawfulLoop
import OmegaChecks.InitPort.PatternMatch
meta import OmegaChecks.InitPort.PatternMatch
import OmegaChecks.InitPort.LogicalHandle
meta import OmegaChecks.InitPort.LogicalHandle
import OmegaChecks.InitCompiler.GrindHom
meta import OmegaChecks.InitCompiler.GrindHom
import OmegaChecks.InitCompiler.GrindPatterns
meta import OmegaChecks.InitCompiler.GrindPatterns
import OmegaChecks.InitCompiler.RootNames
meta import OmegaChecks.InitCompiler.RootNames
import OmegaChecks.InitCompiler.AutoParam
meta import OmegaChecks.InitCompiler.AutoParam
import OmegaChecks.InitPort.TypeName
meta import OmegaChecks.InitPort.TypeName
import OmegaChecks.InitPort.NativeState
meta import OmegaChecks.InitPort.NativeState
import all Lean.Compiler.MetaAttr
import all Lean.Structure
import all Lean.Meta.MethodSpecs

public section
open Lean

def officialModuleName (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  return env.header.moduleNames[i]!

def renamed (n : Name) : Name :=
  if OmegaChecks.InitCompiler.RootNames.usesRoot n then n
  else if let some user := privateToUserName? n then
    if let some lexical := privatePrefix? n then
      if (`_private.Init).isPrefixOf lexical && isPrivatePrefix lexical then
        lexical.replacePrefix `_private.Init `_private.OmegaInit ++ (`Omega ++ user)
      else `Omega ++ n
    else `Omega ++ n
  else `Omega ++ n

def declarationDependencies (ci : ConstantInfo) : NameSet := Id.run do
  let mut deps := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo i =>
    for n in i.all do deps := (deps.insert n).insert (n ++ `rec)
  | .ctorInfo c => deps := deps.insert c.induct
  | .recInfo r =>
    for caseRule in r.rules do deps := (deps.insert caseRule.ctor) ++ caseRule.rhs.getUsedConstantsAsSet
  | _ => pure ()
  return deps

def readLevels (f : System.FilePath) : IO (Array ModuleData) := do
  if !(← f.pathExists) then return Array.replicate 3 default
  let xs ← readModuleDataParts #[f, f.addExtension "server", f.addExtension "private"]
  return xs.map (·.1)

def mergeImports (a b : Array Import) : Array Import := Id.run do
  let mut out := a
  for i in b do
    if !(out.contains i) then out := out.push i
  return out

private def rewriteAttributeEntries (source : Environment) (idx : ModuleIdx) (owner : Name)
    (available : NameSet) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let mut env := (← mkEmptyEnvironment).setMainModule owner
  for tag in #[defeqAttr, backwardDefeqAttr] do
    for n in tag.ext.getModuleEntries source idx (level := level) do
      let name := renamed n
      if available.contains name then env := tag.ext.addEntry (asyncDecl := name) env name
  let ext := methodSpecsSimpExtension
  for entry in ext.ext.getModuleEntries source idx (level := level) do
    let .global (.thm rule) := entry | throw <| IO.userError "expected a pinned global method specification rule"
    let .decl n post inv := rule.origin | throw <| IO.userError "expected a named method specification rule"
    let name := renamed n
    if available.contains name then
      env := ext.addEntry env (.thm (InitKernelPort.translateSimpRule rule name post inv))
  let simp := if owner == `OmegaInit.BinderNameHint then Meta.simpExtension else ext
  if owner == `OmegaInit.BinderNameHint then
    -- The rewriter recognizes both declarations by their literal names.
    for entry in OmegaChecks.InitCompiler.RootNames.binderHintSimpEntries source idx level available.contains do
      env := simp.ext.addEntry env entry
  let data ← mkModuleData env .private
  return data.entries.filter fun e =>
    #[simp.ext.name, defeqAttr.ext.name, backwardDefeqAttr.ext.name].contains e.1

/-- Rebuild the direct simp table after the generator adds declarations to a strict module. -/
private def directSimpEntries (source seed : Environment) (idx : ModuleIdx) (owner : Name)
    (available : NameSet) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let simp := Meta.simpExtension.ext
  let mut env := (← mkEmptyEnvironment).setMainModule owner
  let mut seedKeys : Std.HashMap (Name × Bool × Bool) (Array Meta.SimpTheoremKey) := {}
  if let some old := seed.getModuleIdx? owner then
    for entry in simp.getModuleEntries seed old (level := level) do
      if let .global (.thm rule) := entry then
        if let .decl n post inv := rule.origin then
          seedKeys := seedKeys.insert (n, post, inv) rule.keys
  for entry in simp.getModuleEntries source idx (level := level) do
    if owner == `OmegaInit.Data.Range.Basic || owner == `OmegaInit.Data.Array.Basic then
      match entry with
      | .global (.toUnfold n) =>
        if available.contains (renamed n) then env := simp.addEntry env (.global (.toUnfold (renamed n)))
      | .global (.toUnfoldThms n eqs) =>
        let eqs := eqs.map renamed
        if available.contains (renamed n) && eqs.all available.contains then
          env := simp.addEntry env (.global (.toUnfoldThms (renamed n) eqs))
      | _ => pure ()
    let .global (.thm rule) := entry | continue
    let .decl original post inv := rule.origin | continue
    let name := renamed original
    unless InitKernelPort.hasPortedSimpProof rule available.contains do continue
    let port := InitKernelPort.translateSimpRule rule name post inv
    -- Existing proofs can index a terminating specialization of the upstream collector.
    -- Use its compiled keys and preserve the official order alongside new rules.
    let keys := (seedKeys[(name, post, inv)]?).getD port.keys
    env := simp.addEntry env (.global (.thm {port with keys}))
  let data ← mkModuleData env .private
  return data.entries.filter fun e => e.1 == simp.name

/-- A generated theorem can make a pinned E-matching rule available after the seed is built.
Restore the published rules in their original order at each visibility level. -/
private def grindEntries (source seed : Environment) (idx : ModuleIdx) (owner : Name)
    (available : NameSet) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let ext := Meta.Grind.grindExt.ext
  -- A module may register an imported theorem or constructor at its own site.
  -- Its seed records which of these imported declarations were available here.
  let mut registered := available
  if let some old := seed.getModuleIdx? owner then
    for entry in ext.getModuleEntries seed old (level := level) do
      match entry with
      | .global (.ematch rule) =>
        if let some n := rule.proof.constName? then registered := registered.insert n
      | .global (.ext n) => registered := registered.insert n
      | _ => pure ()
  let mut env := (← mkEmptyEnvironment).setMainModule owner
  for entry in ext.getModuleEntries source idx (level := level) do
    match entry with
    | .global (.ematch rule) =>
      let some n := rule.proof.constName? | throw <| IO.userError s!"unnamed grind rule in {owner}"
      if registered.contains (renamed n) then
        let translated ← IO.ofExcept (OmegaChecks.InitCompiler.GrindPatterns.translate rule)
        env := ext.addEntry env (.global (.ematch translated))
    | .global (.ext n) =>
      if registered.contains (renamed n) then env := ext.addEntry env (.global (.ext (renamed n)))
    | _ => throw <| IO.userError s!"unexpected grind rule in {owner}"
  let data ← mkModuleData env .private
  return data.entries.filter fun e => e.1 == ext.name

/-- Copy the elaborator's declaration tags from the same visibility level as the constants. -/
private def elaboratorEntries (source visible seed : Environment) (idx : ModuleIdx) (owner : Name)
    (available : NameSet) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let mut env := (← mkEmptyEnvironment).setMainModule owner
  let names (original inherited : Array Name) :=
    NameSet.ofList (inherited ++ (original.map renamed).filter available.contains).toList
  for attr in #[matchPatternAttr, Elab.Term.elabAsElim, Meta.coeDeclAttr, neverExtractAttr] do
    let inherited := (seed.getModuleIdx? owner).map (fun old => attr.ext.getModuleEntries seed old (level := level))
    for name in names (attr.ext.getModuleEntries source idx (level := level)) (inherited.getD #[]) do
      env := attr.ext.addEntry (asyncDecl := name) env name
  let coercions := Meta.coeExt
  for entry in coercions.ext.getModuleEntries source idx (level := level) do
    match entry with
    | .global (n, info) =>
      if available.contains (renamed n) then env := coercions.addEntry env (renamed n, info)
    | .scoped scope (n, info) =>
      if available.contains (renamed n) then env := coercions.addScopedEntry env (renamed scope) (renamed n, info)
  let inherited := (seed.getModuleIdx? owner).map (fun old => auxRecExt.getModuleEntries seed old (level := level))
  -- Lean recognizes these auxiliary recursors by their root names as well as by tags.
  let builtin := #[`Eq.ndrec, `Eq.ndrec_symm, `Eq.ndrecOn].filter fun n =>
    source.getModuleIdxFor? n == some idx && isAuxRecursor source n
  let aux := auxRecExt.getModuleEntries source idx (level := level) ++ builtin
  for name in names aux (inherited.getD #[]) do
    env := markAuxRecursor env name
  let forOwner := fun t => source.getModuleIdxFor? t == some idx
  let mut aliases := #[]
  for target in source.header.moduleData[idx]!.constNames do
    if let some entry := OmegaChecks.InitCompiler.RootNames.aliasFor? target then
      if available.contains entry.2 then aliases := aliases.push entry
  for (alias, target) in aliasExtension.getModuleEntries source idx (level := level) do
    let port := renamed target
    if available.contains port || (!forOwner target && seed.contains port) then
      aliases := aliases.push (renamed alias, port)
  if let some old := seed.getModuleIdx? owner then
    for entry in aliasExtension.getModuleEntries seed old (level := level) do
      unless aliases.contains entry do aliases := aliases.push entry
  for entry in aliases do env := aliasExtension.addEntry env entry
  let matchers := Meta.Match.Extension.extension
  let mut inherited : NameSet := {}
  if let some old := seed.getModuleIdx? owner then
    for entry in matchers.getModuleEntries seed old (level := level) do
      unless available.contains entry.name do continue
      inherited := inherited.insert entry.name
      env := Meta.Match.Extension.addMatcherInfo env entry.name entry.info
  -- MatcherInfo exports the same entries to ordinary and server imports.
  let matcherEnv := if level == .private then source else visible
  let matcherIdx := (matcherEnv.getModuleIdx? source.header.moduleNames[idx]!).get!
  for entry in matchers.getModuleEntries matcherEnv matcherIdx do
    let installed := renamed entry.name
    if !inherited.contains installed && available.contains installed && InitKernelPort.exactDefinition source seed.toKernelEnv entry.name then
      env := Meta.Match.Extension.addMatcherInfo env installed entry.info
  -- The empty encoder has no declarations. The two input entry arrays have already
  -- been filtered to this level, so export the assembled tags without filtering again.
  let data ← mkModuleData env .private
  return data.entries.filter fun e =>
    #[matchPatternAttr.ext.name, Elab.Term.elabAsElim.ext.name, Meta.coeDeclAttr.ext.name, Meta.coeExt.ext.name, neverExtractAttr.ext.name, auxRecExt.name, aliasExtension.name, matchers.name].contains e.1

/-- A structure literal needs its field order, inherited projections and binder information. -/
private def structureEntries (source port : Environment) (idx : ModuleIdx) (owner : Name)
    (available : NameSet) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let mut env := port.setMainModule owner
  if let some old := port.getModuleIdx? owner then
    for info in structureExt.getModuleEntries port old (level := level) do
      env := structureExt.addEntry env info
    for (name, info) in projectionFnInfoExt.getModuleEntries port old (level := level) do
      env := projectionFnInfoExt.addEntry (asyncDecl := name) env (name, info)
  for info in structureExt.getModuleEntries source idx (level := level) do
    let name := renamed info.structName
    unless available.contains name do continue
    let fields ← info.fieldInfo.mapM fun field => do
      if field.autoParam?.isSome then
        throw <| IO.userError s!"unexpected autoParam on {info.structName}.{field.fieldName}"
      return {field with projFn := renamed field.projFn, subobject? := field.subobject?.map renamed}
    let parents := info.parentInfo.map fun p =>
      {p with structName := renamed p.structName, projFn := renamed p.projFn}
    env := structureExt.addEntry env {info with structName := name, fieldInfo := fields, parentInfo := parents}
  for (name, info) in projectionFnInfoExt.getModuleEntries source idx (level := level) do
    if available.contains (renamed name) then
      let proj := renamed name
      env := projectionFnInfoExt.addEntry (asyncDecl := proj) env (proj, {info with ctorName := renamed info.ctorName})
  let mut entries := #[]
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name == structureExt.name || ext.name == projectionFnInfoExt.name then
      -- Structure registrations live in the main environment. Read the extension
      -- using its own mode so its local state survives distribution.
      let data := (ext.exportEntriesFn env (ext.getState env)).get level
      unless data.isEmpty do entries := entries.push (ext.name, data)
  return entries

private def renameKey : Meta.DiscrTree.Key → Meta.DiscrTree.Key
  | .const n arity => .const (renamed n) arity
  | .proj n field arity => .proj (renamed n) field arity
  | key => key

/-- Replay the official candidate order, including scoped instances and priority ties.
Only publish entries whose implementation is available at this definition site. -/
private def instanceEntries (source seed : Environment) (idx : ModuleIdx) (available : NameSet)
    (owner : Name) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let mut env := (← mkEmptyEnvironment).setMainModule owner
  let ext := Meta.instanceExtension
  for entry in ext.ext.getModuleEntries source idx (level := level) do
    let (scope, v) := match entry with
      | .global v => (none, v)
      | .scoped ns v => (some ns, v)
    let some n := v.globalName? | throw <| IO.userError s!"unnamed exported instance in {owner}"
    let port := renamed n
    unless available.contains port do continue
    let .const decl us := v.val | throw <| IO.userError s!"invalid instance {n}"
    unless decl == n do throw <| IO.userError s!"inconsistent instance name {n}"
    let keys := v.keys.flatMap fun k => match k with
      | .lit (.strVal value) => Id.run do
        let mut path := #[.const (renamed `String.ofList) 1]
        for c in value.toList do
          path := path ++ #[.const (renamed `List.cons) 3, .const (renamed `Char) 0,
            .const (renamed `Char.ofNat) 1, .lit (.natVal c.toNat)]
        return path ++ #[.const (renamed `List.nil) 1, .const (renamed `Char) 0]
      | k => #[renameKey k]
    let translated := {v with val := .const port us, keys, globalName? := some port}
    env := match scope with
      | some ns => ext.addScopedEntry env (renamed ns) translated
      | none => ext.addEntry env translated
  -- Copy the finite loop instances that the strict owner exports at this level.
  let finite := OmegaChecks.InitPort.LawfulLoop.finiteInstances.filterMap fun rule =>
    if owner == rule.owner.replacePrefix `Init `OmegaInit then some (renamed rule.helper) else none
  if !finite.isEmpty then
    if let some seedIdx := seed.getModuleIdx? owner then
      for entry in ext.ext.getModuleEntries seed seedIdx (level := level) do
        if let .global v := entry then
          if v.globalName?.any (fun n => finite.contains n && available.contains n) then
            env := ext.addEntry env v
  let defaults := Meta.defaultInstanceExtension
  for entry in defaults.getModuleEntries source idx (level := level) do
    if available.contains (renamed entry.instanceName) then
      env := defaults.addEntry env {entry with
        className := renamed entry.className, instanceName := renamed entry.instanceName}
  -- The two source registries already supplied only entries visible at this level.
  -- The scratch environment contains no declarations for a second visibility filter.
  return (← mkModuleData env .private).entries.filter fun e => e.1 == ext.ext.name || e.1 == defaults.name

/-- Definitions with pointwise computation equations checked by the interface audit. -/
private def sealedImplementation (n : Name) : Bool :=
  [`Fin.natAdd, `Option.isNone, `Array.modifyMUnsafe, `Lean.Grind.CommRing.Expr.denoteSAsRing,
    `Quot.hrecOn, `String.utf8EncodeCharFast, `Char.succ?, `Std.Iter.Total.atIdxSlow?, `Std.IterM.Total.toArray, `Std.IterM.Total.toListRev, `Std.Iterators.Types.Take.Rel,
    `instSliceSizeListSliceData, `List.instAppendListSlice,
    `List.instToStringListSlice, `instIteratorLoopSubarrayIteratorIdOfMonad,
    `Std.Iterators.Types.ListIterator.instIteratorLoop,
    `String.Slice.ByteIterator.instIteratorLoopUInt8OfMonad,
    `String.Slice.Pattern.ForwardSliceSearcher.instIteratorLoopIdSearchStep,
    `String.Slice.PosIterator.instIteratorLoopSubtypePosNeEndPosOfMonad,
    `Std.Rxo.Iterator.instIteratorLoop,
    `List.appendTR, `List.lengthTR, `List.mapTR, `List.filterTR, `List.filterMapTR, `List.replicateTR, `List.leftpadTR, `List.range'TR, `List.intersperseTR,
    `Array.instDecidableEq, `Lean.RArray.getImpl,
    `String.Slice.RevByteIterator.instIteratorLoopUInt8OfMonad,
    `String.Slice.RevPosIterator.instIteratorLoopSubtypePosNeEndPosOfMonad].contains n

/-- Inline a later proof dependency locally, so module cycles do not discard checked
theorems. Types, owners and computational declarations stay as translated by the kernel. -/
private def localizeProof (env : Environment) (later : Name → Bool) (ci : ConstantInfo) :
    IO ConstantInfo := do
  let .thmInfo thm := ci | return ci
  unless thm.value.getUsedConstantsAsSet.any later do return ci
  if thm.type.getUsedConstantsAsSet.any later then return ci
  let expand := fun n => later n && (env.find? n).any (fun c => c.isTheorem || c matches .defnInfo _)
  let work := Meta.deltaExpand thm.value expand (allowOpaque := true)
  let context : Core.Context := { fileName := "<module-local proof>", fileMap := default }
  match ← (work.toIO {context with options := maxHeartbeats.set context.options 20000} {env}).toBaseIO with
  | .ok (body, _) =>
    if body.getUsedConstantsAsSet.any later then return ci
    return .thmInfo {thm with value := body}
  | .error _ => return ci

unsafe def main (args : List String) : IO Unit := do
  let (order, args) ← match args with
    | "--order" :: path :: rest => do
      let names : Array String ← IO.ofExcept <| fromJson? (← IO.ofExcept <| Json.parse (← IO.FS.readFile path))
      let mut order : NameMap Nat := {}
      for n in names, i in [:names.size] do order := order.insert n.toName i
      pure (order, rest)
    | _ => pure ({}, args)
  let lib :: seed :: out :: roots := args | throw <| IO.userError "expected transfer, seed, output and official roots"
  let lib := System.FilePath.mk lib
  let seed := System.FilePath.mk seed
  let out := System.FilePath.mk out
  let toolchain ← getLibDir (← findSysroot)
  let mods := roots.toArray.map String.toName
  searchPathRef.set [toolchain]
  let imports := mods.map fun n => {module := n : Import}
  let source ← importModules imports {} (level := .private)
  let owners := source.header.moduleNames.filter (fun m => m.getRoot == `Init)
  let surface ← importModules (owners.map fun n => {module := n}) {} (level := .exported)
  searchPathRef.set [lib, seed]
  let monolith ← importModules #[{module := `OmegaImported}] {}
  let newDecls := monolith.header.moduleData[(monolith.getModuleIdx? `OmegaImported).get!]!
  let mut reverseNames : Std.HashMap Name Name := {}
  for (n, _) in source.constants.toList do reverseNames := reverseNames.insert (renamed n) n
  let tokens := OmegaChecks.InitPort.LogicalHandle.apis.map (fun api => (api.tokenName, api.owner))
  let loopHelpers := OmegaChecks.InitPort.LawfulLoop.rules.map fun rule => (rule.helper, rule.owner)
  let matchHelpers := OmegaChecks.InitPort.PatternMatch.rules.map (fun rule => (rule.helper, rule.owner))
  let exposedHelpers := loopHelpers ++ matchHelpers
  let localHelpers := exposedHelpers ++ tokens ++ OmegaChecks.InitPort.ReferenceSpecialization.supportOwners
  let mut groups : NameMap (Array (Name × ConstantInfo)) := {}
  let mut generatedOwners : NameMap Name := {}
  for ci in newDecls.constants do
    let (upstream, owner) ← if let some entry := localHelpers.find? (fun (n, _) => ci.name == renamed n) then
      pure entry
    else do
      let some upstream := reverseNames[ci.name]? | throw <| IO.userError s!"no official name for {ci.name}"
      pure (upstream, (officialModuleName source upstream).get!)
    generatedOwners := generatedOwners.insert ci.name (owner.replacePrefix `Init `OmegaInit)
    groups := groups.insert owner ((groups.getD owner #[]).push (upstream,ci))
  -- A localized proof can mention a private helper from the strict seed that has no
  -- official name. Use its physical owner when building each module's dependency graph.
  let dependencyOwner := fun (name : Name) => generatedOwners.find? name <|> do
    let i ← monolith.getModuleIdxFor? name
    let home := monolith.header.moduleNames[i]!
    guard (home.getRoot == `OmegaInit)
    return home
  IO.FS.createDirAll out
  let mut graph := #[]
  let edgeInfo ← IO.FS.Handle.mk (out.parent.get!.parent.get! / "candidate-edges.jsonl") .write
  let mut count := 0
  let mut kept := 0
  let mut keptOwners := 0
  for official in owners do
    let owner := official.replacePrefix `Init `OmegaInit
    let srcPath := modToFilePath seed owner "olean"
    let orig ← readLevels srcPath
    let idx := (source.getModuleIdx? official).get!
    -- Compiled syntax rendering and line readers use these private imports in their executable bodies.
    let retained := source.header.moduleData[idx]!.imports.filter fun i =>
      i.isExported || (official == `Init.Data.Format.Syntax && i.module == `Init.Data.ToString.Name) ||
        (official == `Init.System.IO && i.module == `Init.Data.String.TakeDrop)
    let mut mappedImports := retained.map fun i =>
      { i with module := i.module.replacePrefix `Init `OmegaInit }
    let baseImports := mergeImports orig[2]!.imports mappedImports
    let mut provided := NameSet.ofList (baseImports.toList.map (·.module))
    if owner == `OmegaInit.Grind.Norm then
      -- This module preserves the pinned direct imports. The proof bodies can
      -- use declarations in their transitive closure without another import.
      let mut pending := baseImports.map (·.module)
      while let some name := pending.back? do
        pending := pending.pop
        if let some old := monolith.getModuleIdx? name then
          for dependency in monolith.header.moduleData[old]!.imports do
            unless provided.contains dependency.module do
              provided := provided.insert dependency.module
              pending := pending.push dependency.module
    let officialImports := source.header.moduleData[idx]!.imports.map fun i =>
      (i.module.replacePrefix `Init `OmegaInit).toString
    edgeInfo.putStrLn (toJson #[owner.toString, "", (toJson (baseImports.map (·.module.toString))).compress,
      (toJson officialImports).compress]).compress
    let exported := surface.header.moduleData[(surface.getModuleIdx? official).get!]!
    let publiclyDeclared : NameMap ConstantInfo := exported.constants.foldl (fun acc ci => acc.insert ci.name ci) {}
    let mut group := groups.getD official #[]
    if let some rank := order.find? owner then
      let later := fun n => (dependencyOwner n >>= order.find?).any (· > rank)
      group ← group.mapM fun (n, ci) => return (n, ← localizeProof monolith later ci)
    kept := kept + group.size
    if !group.isEmpty then keptOwners := keptOwners + 1
    for (originalName, ci) in group do
      let mut edges := #[]
      let deps := (declarationDependencies ci).toArray
      for dep in deps do
        if let some target := dependencyOwner dep then
          if target != owner && !provided.contains target then
            if !edges.contains target then edges := edges.push target
            if !(mappedImports.any (·.module == target)) then
              mappedImports := mappedImports.push {module := target, isExported := false}
      if !edges.isEmpty then edgeInfo.putStrLn (toJson #[owner.toString, originalName.toString, (toJson (edges.map Name.toString)).compress]).compress
    for i in mappedImports do
      unless i.module.getRoot == `OmegaInit do throw <| IO.userError s!"{owner} import {i.module}"
    let path := modToFilePath out owner "olean"
    IO.FS.createDirAll path.parent.get!
    let mut parts := #[]
    let mut metadata := (← mkEmptyEnvironment).setMainModule owner
    if let some old := monolith.getModuleIdx? owner then
      for cls in classExtension.getModuleEntries monolith old do metadata := classExtension.addEntry metadata cls
      for key in protectedExt.getModuleEntries monolith old do metadata := addProtected metadata key
      for e in reducibilityCoreExt.getModuleEntries monolith old do metadata := reducibilityCoreExt.addEntry (asyncDecl := e.1) metadata e
    let sourceNames := NameSet.ofList (group.toList.map Prod.fst)
    let nameCode ← if owner == `OmegaInit.Dynamic && ([`TypeName.mk, OmegaChecks.InitPort.TypeName.reader].any sourceNames.contains) then
      some <$> OmegaChecks.InitPort.TypeName.nativeEntries source monolith owner renamed sourceNames.contains
      else pure none
    for cls in classExtension.getModuleEntries surface (surface.getModuleIdx? official).get! do
      if sourceNames.contains cls.name then metadata := classExtension.addEntry metadata {cls with name := renamed cls.name}
    for (n, ci) in group do
      if isProtected source n then metadata := addProtected metadata ci.name
      let status := if ((publiclyDeclared.find? n).any (·.isAxiom) || sealedImplementation n) && ci matches .defnInfo _ then .irreducible else getReducibilityStatusCore source n
      if status != .semireducible then metadata := reducibilityCoreExt.addEntry (asyncDecl := ci.name) metadata (ci.name, status)
    let withMetadata ← mkModuleData metadata
    let selected := #[classExtension.name, protectedExt.name, reducibilityCoreExt.name]
    let replacement := withMetadata.entries.filter (fun e => selected.contains e.1 && !e.2.isEmpty)
    -- A terminating loop or matcher may already come from the seed. Its public
    -- clients need the same definition for conversion regardless of its origin.
    let seedHelpers := orig[2]!.constants.filter fun ci =>
      exposedHelpers.any fun (n, home) => home == official && renamed n == ci.name
    -- The public meta table can name private workers whose declarations live only in .olean.private.
    let ownerNames := group.foldl (init := NameSet.ofList orig[2]!.constNames.toList)
      fun names (_, ci) => names.insert ci.name
    for i in [:3] do
      let previous := orig[i]!
      let mut cs := previous.constants
      for helper in seedHelpers do
        unless cs.any (·.name == helper.name) do cs := cs.push helper
      for (n,new) in group do
        if i == 2 || exposedHelpers.any (·.1 == n) then cs := cs.push new
        else if let some exposed := publiclyDeclared.find? n then
          if (exposed.isAxiom || sealedImplementation n) && !new.isAxiom then
            let hidden := ConstantInfo.axiomInfo {new.toConstantVal with isUnsafe := new.isUnsafe}
            cs := cs.push hidden
          else cs := cs.push new
      cs := cs.qsort fun a b => a.name.quickCmp b.name == .lt
      let level : OLeanLevel := match i with | 0 => .exported | 1 => .server | _ => .private
      let declared := NameSet.ofList (cs.toList.map (·.name))
      let mut available := declared
      if let some old := monolith.getModuleIdx? owner then
        for e in Meta.instanceExtension.ext.getModuleEntries monolith old (level := level) do
          let v := match e with | .global v | .scoped _ v => v
          if let some n := v.globalName? then available := available.insert n
      -- Lean exports the same instance tables to ordinary and server clients.
      -- Using the private import here also exposes rules for hidden implementations.
      let instanceSource := if level == .private then source else surface
      let instances ← instanceEntries instanceSource monolith (instanceSource.getModuleIdx? official).get! available owner level
      let structures ← structureEntries source monolith idx owner available level
      let congruences ← InitKernelPort.congruenceEntries source monolith idx owner available level
      let tags ← elaboratorEntries source surface monolith idx owner available level
      let entries := (previous.entries.filter (fun e =>
        !selected.contains e.1 && e.1 != Meta.instanceExtension.ext.name && e.1 != Meta.defaultInstanceExtension.name &&
        e.1 != structureExt.name && e.1 != projectionFnInfoExt.name &&
        e.1 != matchPatternAttr.ext.name && e.1 != Elab.Term.elabAsElim.ext.name &&
        e.1 != Meta.coeDeclAttr.ext.name && e.1 != Meta.coeExt.ext.name && e.1 != neverExtractAttr.ext.name && e.1 != auxRecExt.name && e.1 != aliasExtension.name &&
        e.1 != Meta.Match.Extension.extension.name && e.1 != Meta.congrKindsExt.name)) ++ replacement ++ instances ++ structures ++ congruences ++ tags
      let mut entries := entries
      if owner == `OmegaInit.Notation || owner == `OmegaInit.Core ||
          owner == `OmegaInit.System.IO || owner == `OmegaInit.Internal.Order.Basic ||
          OmegaChecks.InitCompiler.RootNames.pinnedGrammarModule owner ||
          OmegaChecks.InitCompiler.RootNames.rangeGrammarModule owner then
        let mut marked := (← mkEmptyEnvironment).setMainModule owner
        for name in metaExt.getModuleEntries source idx (level := level) do
          let target := renamed name
          if ownerNames.contains target then marked := markMeta marked target
          -- Standalone syntax also needs the original parser in its seed owner.
          if OmegaChecks.InitCompiler.AutoParam.parserModule name == some owner &&
              ownerNames.contains name then
            marked := markMeta marked name
        let tags ← mkModuleData marked .private
        entries := entries.filter (fun e => e.1 != metaExt.name) ++
          tags.entries.filter (fun e => e.1 == metaExt.name && !e.2.isEmpty)
      -- The seed only registers monotonicity proofs it already contains. Rebuild in
      -- pinned order from declarations at this level, before imported instance names.
      if owner == `OmegaInit.Internal.Order.Basic then
        let ext := Meta.Monotonicity.monotoneExt.ext
        let mut rules ← mkEmptyEnvironment
        for entry in ext.getModuleEntries source idx (level := level) do
          let .global (n, keys) := entry | throw <| IO.userError "expected a global monotonicity theorem"
          let name := renamed n
          if declared.contains name then rules := ext.addEntry rules (.global (name, keys.map renameKey))
        let data ← mkModuleData rules .private
        entries := entries.filter (·.1 != ext.name) ++ data.entries.filter (·.1 == ext.name)
      if OmegaChecks.InitCompiler.RootNames.defeqTagModule owner then
        let mut replaced := #[defeqAttr.ext.name, backwardDefeqAttr.ext.name]
        if owner == `OmegaInit.BinderNameHint then replaced := replaced.push Meta.simpExtension.ext.name
        if owner == `OmegaInit.MethodSpecsSimp then replaced := replaced.push methodSpecsSimpExtension.ext.name
        let attributes ← rewriteAttributeEntries source idx owner available level
        entries := entries.filter (fun e => !replaced.contains e.1) ++ attributes.filter (fun e => replaced.contains e.1)
      if OmegaChecks.InitCompiler.RootNames.directSimpModule owner then
        entries := entries.filter (fun e => e.1 != Meta.simpExtension.ext.name) ++
          (← directSimpEntries source monolith idx owner available level)
      if #[`OmegaInit.Data.Fin.Lemmas, `OmegaInit.Data.Option.Lemmas, `OmegaInit.Data.BitVec.Lemmas,
          `OmegaInit.Data.Array.Lemmas, `OmegaInit.Data.List.Control, `OmegaInit.Data.List.FinRange,
          `OmegaInit.Data.List.Lemmas, `OmegaInit.Data.List.Sublist,
          `OmegaInit.Data.Array.Attach, `OmegaInit.Data.ByteArray.Basic, `OmegaInit.Data.ByteArray.Lemmas,
          `OmegaInit.Data.List.Erase, `OmegaInit.Data.List.Nat.TakeDrop, `OmegaInit.Data.List.Perm,
          `OmegaInit.Data.Option.Attach, `OmegaInit.Data.String.Slice].contains owner then
        entries := entries.filter (fun e => e.1 != Meta.Grind.grindExt.ext.name) ++
          (← grindEntries source monolith idx owner available level)
      if OmegaChecks.InitCompiler.GrindHom.isModule owner then
        let action := OmegaChecks.InitCompiler.GrindHom.install monolith source idx level
        let initial := (← mkEmptyEnvironment).setMainModule owner
        let (_, state) ← action.toIO {fileName := "<generated grind module>", fileMap := default} {env := initial}
        let restored ← mkModuleData state.env .private
        let isHom := OmegaChecks.InitCompiler.GrindHom.extension
        entries := entries.filter (fun e => !isHom e.1) ++ restored.entries.filter (fun e => isHom e.1)
      if let some compiled := nameCode then
        let generated ← OmegaChecks.InitPort.TypeName.publicCompilerEntries compiled
        for (key, extra) in generated do
          let old := ((entries.find? (·.1 == key)).map Prod.snd).getD #[]
          let name (v : EnvExtensionEntry) := (unsafeCast v : Name × Unit).1
          let merged := old.foldl (init := extra) fun a v => if a.any (fun e => name e == name v) then a else a.push v
          entries := (entries.filter (·.1 != key)).push (key, merged.qsort (fun a b => (name a).quickLt (name b)))
      let hidden := tokens.filter fun (n, o) => i == 2 && o == official && cs.any (·.name == renamed n)
      unless hidden.isEmpty do
        let tags := hidden.foldl (init := (← mkEmptyEnvironment).setMainModule owner)
          (fun env (n, _) => addNoncomputable env (renamed n))
        let tagged ← mkModuleData tags .private
        entries := entries ++ tagged.entries.filter (fun e => e.1 == noncomputableExt.name && !e.2.isEmpty)
      let extraConstNames := if nameCode.isSome then
          (exported.extraConstNames.filter sourceNames.contains |>.map renamed).foldl
            (fun acc name => if acc.contains name then acc else acc.push name) previous.extraConstNames
        else previous.extraConstNames
      let data : ModuleData := { previous with entries, extraConstNames, isModule := true, imports := mergeImports previous.imports mappedImports, constants := cs, constNames := cs.map (·.name) }
      parts := parts.push (#[path,path.addExtension "server",path.addExtension "private"][i]!,data)
    graph := graph.push (owner.toString, (mergeImports orig[2]!.imports mappedImports).map (·.module.toString))
    saveModuleDataParts owner parts
    let iseed := srcPath.withExtension "ir"
    if ← iseed.pathExists then
      IO.FS.writeBinFile (path.withExtension "ir") (← IO.FS.readBinFile iseed)
      IO.FS.writeBinFile (path.withExtension "ir.sig") (← IO.FS.readBinFile (iseed.addExtension "sig"))
    else
      let ir : ModuleData := { (default : ModuleData) with isModule := true, imports := mappedImports }
      saveModuleDataParts (owner ++ `ir) #[(path.withExtension "ir.sig", default),(path.withExtension "ir",ir)]
    if let some compiled := nameCode then
      OmegaChecks.InitPort.NativeState.writeCode out owner compiled OmegaChecks.InitPort.NativeState.codeExtensions
    count := count + 1
  let mut copied := NameSet.ofList (owners.toList.map (fun n => n.replacePrefix `Init `OmegaInit))
  let mut pending := graph.flatMap Prod.snd
  while let some dep := pending.back? do
    pending := pending.pop
    let name := dep.toName
    unless copied.contains name do
      let path := modToFilePath seed name "olean"
      unless ← path.pathExists do throw <| IO.userError s!"missing seed dependency {name}"
      let original ← readLevels path
      let imports := original[2]!.imports.map (·.module.toString)
      graph := graph.push (dep, imports)
      let dependencies := (toJson imports).compress
      edgeInfo.putStrLn (toJson #[dep, "", dependencies, dependencies]).compress
      pending := pending ++ imports
      for ext in #["olean", "olean.server", "olean.private", "ir", "ir.sig"] do
        let to := modToFilePath out name ext
        IO.FS.createDirAll to.parent.get!
        IO.FS.writeBinFile to (← IO.FS.readBinFile (modToFilePath seed name ext))
      copied := copied.insert name
  IO.FS.writeFile (out.parent.get! / "modules.json") (toJson graph).compress
  IO.println s!"Wrote {count} modules and {kept} additions in {keptOwners} owners."
