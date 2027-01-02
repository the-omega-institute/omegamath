module
import OmegaChecks.InitInventory.FiniteStringFolds
public import Lean
public import OmegaChecks.InitCompiler.RootNames
import OmegaChecks.InitPort.Translation
import OmegaChecks.DeclarationSite
import OmegaChecks.InitCompiler.GrindHom
import OmegaChecks.InitCompiler.IntToBitVec
import OmegaChecks.InitCompiler.GrindPatterns
import OmegaChecks.InitCompiler.Proofs
import OmegaChecks.InitPort.UnsafeRuntime
import OmegaChecks.InitPort.IONative
import OmegaChecks.InitPort.PathIO
import OmegaChecks.InitPort.WordNative
import OmegaChecks.InitPort.LawfulLoop
import OmegaChecks.InitPort.PatternMatch
import OmegaChecks.InitPort.FloatArrayNative
import OmegaChecks.InitPort.BufferReference
import OmegaChecks.InitPort.StateRunner
import OmegaChecks.InitPort.ReferenceModify
import OmegaChecks.InitPort.RandomState
import Lean.Elab.ParseImportsFast
import Lean.Compiler.IR.UnboxResult
import Lean.Meta.Tactic.Cbv.Opaque
import Lean.Meta.Tactic.Cbv.CbvEvalExt
import Lean.Compiler.LCNF.SpecInfo
import all Lean.Meta.Tactic.Grind.EMatchTheorem
import all Lean.Compiler.MetaAttr
import all Lean.Meta.MethodSpecs
import OmegaChecks.InitCompiler.AutoParam
import all Lean.Structure
import all Lean.AuxRecursor

public section

open Lean

namespace OmegaChecks.ModuleSurface

/-- Restore name resolution from the alias entries of an isolated compiled environment. -/
def withImportedAliases (env : Environment) : Environment := Id.run do
  let mut aliases : AliasState := {}
  for idx in [:env.header.modules.size] do
    aliases := (aliasExtension.getModuleEntries env idx).foldl addAliasEntry aliases
  return aliasExtension.setState env aliases.switch

def isBasis (owner : Name) : Bool :=
  owner.getRoot == `OmegaInit || owner.getRoot == `OmegaMathlib

private def counterpart (owner : Name) : Name :=
  owner.replacePrefix owner.getRoot (if owner.getRoot == `OmegaInit then `Init else `Mathlib)

private partial def findCheckout (dir : System.FilePath) : IO (Option System.FilePath) := do
  if ← (dir / "tools/audit/Cargo.toml").pathExists then return some dir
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

/-- Run the locked driver even when Lake invoked us from another workspace. -/
def auditDriver (args : Array String) : IO UInt32 := do
  let manifest := (← checkoutRoot) / "tools/audit/Cargo.toml"
  -- Lake adds Lean's LLVM to the macOS library path. Cargo must use Rust's LLVM.
  let proc ← IO.Process.spawn {
    cmd := "cargo"
    args := #["run", "--quiet", "--locked", "--manifest-path", manifest.toString, "--"] ++ args
    env := if System.Platform.isOSX then #[("DYLD_LIBRARY_PATH", none)] else #[]
  }
  proc.wait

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
  unless (Meta.coeExt.ext.getModuleEntries env idx).isEmpty do
    throw <| IO.userError s!"unmatched coe registration in the {port} umbrella"
  unless (Meta.coeDeclAttr.ext.getModuleEntries env idx).isEmpty do
    throw <| IO.userError s!"unmatched coe_decl registration in the {port} umbrella"
  unless (classExtension.getModuleEntries env idx).isEmpty do
    throw <| IO.userError s!"unmatched class registration in the {port} umbrella"

private def hasPartialLexicographicOrder (owner : Name) : Bool :=
  owner == `OmegaInit.Data.Array.Lex.Lemmas || owner == `OmegaInit.Data.Vector.Lex

private def hasPinnedUnbox (owner : Name) : Bool :=
  #[`OmegaInit.Data.Iterators.Combinators.Monadic.Attach, `OmegaInit.Data.Iterators.Combinators.Monadic.Take,
    `OmegaInit.Data.Range.Polymorphic.RangeIterator, `OmegaInit.Data.Slice.Array.Iterator].contains owner

private def finitePatternFind (owner : Name) : Bool :=
  owner == `OmegaInit.Data.String.Lemmas.Pattern.Find.Pred ||
    owner == `OmegaInit.Data.String.Lemmas.Pattern.Find.Char

private def hasPinnedGrindPatterns (owner : Name) : Bool :=
  #[`OmegaInit.SizeOf,
    `OmegaInit.GetElem,
    `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop,
    `OmegaInit.Data.BitVec.Bitblast,
    `OmegaInit.Data.String.Decode,
    `OmegaInit.Data.List.Nat.TakeDrop,
    `OmegaInit.Data.SInt.Basic,
    `OmegaInit.Grind.Ring.CommSolver,
    `OmegaInit.WF,
    `OmegaInit.Data.List.Impl,
    `OmegaInit.Data.List.MinMax,
    `OmegaInit.Data.String.Pattern.Basic,
    `OmegaInit.Data.ByteArray.Lemmas,
    `OmegaInit.Data.Float.Float32,
    `OmegaInit.Data.Float.Float,
    `OmegaInit.System.IO,
    `OmegaInit.Internal.Order.Basic,
    `OmegaInit.Data.Order.Ord,
    `OmegaInit.Data.Nat.Basic,
    `OmegaInit.Data.ByteArray.Basic,
    `OmegaInit.Prelude,
    `OmegaInit.Core,
    `OmegaInit.System.IOError,
    `OmegaInit.Data.List.Sublist,
    `OmegaInit.Data.List.FinRange,
    `OmegaInit.Data.Array.Basic, `OmegaInit.Data.Array.Lemmas,
    `OmegaInit.Data.Array.DecidableEq,
    `OmegaInit.Data.Int.Basic,
    `OmegaInit.Data.List.Basic,
    `OmegaInit.Data.Bool,
    `OmegaInit.Data.Ord.Basic,
    `OmegaInit.Data.Format.Basic,
    `OmegaInit.Data.BitVec.Bootstrap,
    `OmegaInit.Data.BitVec.Lemmas,
    `OmegaInit.Data.String.Defs,
    `OmegaInit.Data.String.Basic,
    `OmegaInit.Data.String.Slice,
    `OmegaInit.Data.Slice.Array.Lemmas,
    `OmegaInit.Data.List.Find,
    `OmegaInit.Data.List.Attach,
    `OmegaInit.Data.List.Monadic,
    `OmegaInit.Data.List.Perm,
    `OmegaInit.Data.List.TakeDrop, `OmegaInit.Data.List.Scan.Lemmas, `OmegaInit.Data.List.ToArray, `OmegaInit.Data.Array.Bootstrap,
    `OmegaInit.Data.List.Erase,
    `OmegaInit.Data.Array.Attach,
    `OmegaInit.Data.List.Control, `OmegaInit.Data.Option.Attach,
    `OmegaInit.Data.String.Termination,
    `OmegaInit.Data.Vector.Basic,
    `OmegaInit.Data.Vector.Lemmas,
    `OmegaInit.Data.Range.Polymorphic.RangeIterator,
    `OmegaInit.Data.Int.Linear,
    `OmegaInit.Data.Nat.Internal.Linear,
    `OmegaInit.Data.Option.Lemmas,
    `OmegaInit.Data.Fin.Lemmas,
    `OmegaInit.Data.Vector.Algebra,
    `OmegaInit.Data.Vector.Count, `OmegaInit.Data.Vector.Find, `OmegaInit.Data.Vector.Monadic,
    `OmegaInit.Data.Vector.Attach, `OmegaInit.Data.Vector.MapIdx, `OmegaInit.Data.Vector.Range, `OmegaInit.Data.Vector.Zip,
    `OmegaInit.Data.Array.Count, `OmegaInit.Data.Array.Find, `OmegaInit.Data.Array.Range,
    `OmegaInit.Data.Dyadic.Basic, `OmegaInit.Data.Array.Sort.Lemmas, `OmegaInit.Data.Rat.Lemmas, `OmegaInit.Data.Array.MapIdx, `OmegaInit.Data.List.MapIdx,
    `OmegaInit.Data.Array.Zip, `OmegaInit.Data.List.Nat.Range, `OmegaInit.Data.List.Nat.Sublist,
    `OmegaInit.Data.List.Range, `OmegaInit.Data.List.Zip,
    `OmegaInit.Grind.Ordered.Linarith, `OmegaInit.Data.Array.MinMax, `OmegaInit.Data.Nat.ToString,
    `OmegaInit.Data.Array.Erase, `OmegaInit.Data.Array.InsertIdx, `OmegaInit.Data.Vector.Erase, `OmegaInit.Data.Vector.Extract, `OmegaInit.Data.Vector.InsertIdx,
    `OmegaInit.Data.List.Nat.Basic, `OmegaInit.Data.List.Nat.Count, `OmegaInit.Data.List.Nat.Erase,
    `OmegaInit.Data.List.Nat.InsertIdx, `OmegaInit.Data.List.Lemmas, `OmegaInit.Data.List.Pairwise,
    `OmegaInit.Data.Char.Ordinal, `OmegaInit.Data.FloatArray.Basic, `OmegaInit.Data.Range.Basic,
    `OmegaInit.Data.Slice.Array.Iterator, `OmegaInit.Data.Slice.List.Basic, `OmegaInit.Data.Slice.List.Lemmas].contains owner

private def finitePatternSplit (owner : Name) : Bool :=
  [`OmegaInit.Data.String.Lemmas.Pattern.Split.Pred, `OmegaInit.Data.String.Lemmas.Pattern.Split.Char].contains owner

private def hasPinnedDeprecations (owner : Name) : Bool :=
  hasPartialLexicographicOrder owner ||
    #[`OmegaInit.Data.Iterators.Lemmas.Combinators.Attach, `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift,
      `OmegaInit.Data.Nat.Div.Basic,
      `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop, `OmegaInit.Data.Nat.ToString, `OmegaInit.Core, `OmegaInit.Data.Char.Lemmas, `OmegaInit.Data.List.Pairwise, `OmegaInit.Data.Int.Gcd, `OmegaInit.Data.Int.ToString, `OmegaInit.Data.Order.MinMaxOn, `OmegaInit.Data.Order.LemmasExtra, `OmegaInit.Data.List.SplitOn.Basic, `OmegaInit.Data.List.SplitOn.Lemmas,
      `OmegaInit.Data.String.Iterator, `OmegaInit.Data.String.Lemmas.Slice,
      `OmegaInit.Data.Iterators.Consumers.Monadic.Partial, `OmegaInit.Data.Stream, `OmegaInit.Omega.IntList].contains owner

private def listProducerLemmas (owner : Name) : Bool :=
  owner == `OmegaInit.Data.Iterators.Lemmas.Producers.List ||
    owner == `OmegaInit.Data.Iterators.Lemmas.Producers.Monadic.List

private def hasPinnedFunIndInfo (owner : Name) : Bool :=
  #[`OmegaInit.Data.ByteArray.Bootstrap, `OmegaInit.Data.Float.Model.Unpacked.Pack.Lemmas].contains owner

/-- The opaque .olean payload can be decoded only by its registered extension. Unknown
extension kinds therefore require a correspondence before a port can expose them. -/
private def supportedExtension (name : Name) : Bool :=
  [-- Compiled interface registrations checked by the port and kernel-interface audits.
   externAttr.ext.name, aliasExtension.name, classExtension.name, Meta.instanceExtension.ext.name, Meta.defaultInstanceExtension.name,
   Meta.simpExtension.ext.name, auxRecExt.name, noConfusionExt.name, privateToUserName sparseCasesOnExt.name, Meta.completionBlackListExt.name,
   protectedExt.name, Meta.coeDeclAttr.ext.name, Meta.coeExt.ext.name, matchPatternAttr.ext.name, Elab.Term.elabAsElim.ext.name, neverExtractAttr.ext.name, reducibilityCoreExt.name,
   privateToUserName structureExt.name, projectionFnInfoExt.name, Meta.Match.Extension.extension.name, Meta.congrKindsExt.name,
   -- Module provenance, compiled representation and kernel bookkeeping in the pinned toolchain.
   `Lean.namespacesExt, `Lean.noncomputableExt, `Lean.Compiler.inlineAttrs, `Lean.exportedAxiomsExt,
   `Lean.privateConstKindsExt, `Lean.modPkgExt, `Lean.IR.declMapExt, `Lean.Compiler.LCNF.baseExt,
   `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.impureSigExt, `Lean.Compiler.LCNF.trivialStructureInfoExt,
   Compiler.LCNF.specExtension.name, Compiler.implementedByAttr.ext.name,
   `Lean.Compiler.LCNF.monoTypeExt, `Lean.Compiler.LCNF.impureTypeExt,
   `Lean.Compiler.LCNF.impureTrivialStructureInfoExt, `Lean.Compiler.LCNF.ctorLayoutExt,
   `Lean.indirectModUseExt, `Lean.deprecatedModuleExt].contains (privateToUserName name)

/-- Compare scope, precedence, token order and dispatch targets for the pinned literal forms. -/
private def checkLiteralNotation (env reference : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let bitvec := owner == `OmegaInit.Data.BitVec.Basic
  let some src := reference.getModuleIdx? (counterpart owner)
    | throw <| IO.userError s!"missing literal notation source for {owner}"
  let parsers := Parser.parserExtension.ext
  let parserKey (isPort : Bool) (entry : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) := Id.run do
    let (scope, data) := match entry with
      | .global v => (Name.anonymous, v)
      | .scoped n v => (if isPort then n else `Omega ++ n, v)
    match data with
    | .token s => return (scope, "token", s, Name.anonymous, Name.anonymous, 0)
    | .kind k => return (scope, "kind", "", k, .anonymous, 0)
    | .parser cat n prio => return (scope, "parser", "", cat, n, prio)
    | .category cat n _ => return (scope, "category", "", cat, n, 0)
  unless (parsers.getModuleEntries env idx).map (parserKey true) ==
      (parsers.getModuleEntries reference src).map (parserKey false) do
    throw <| IO.userError s!"incorrect literal parser registrations in {owner}"
  let globalPairs := fun (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
    entries.map fun
      | .global v => (Name.anonymous, v.key, v.declName)
      | .scoped scope v => (scope, v.key, v.declName)
  let macros := Elab.macroAttribute.ext.ext
  let expectedMacros := globalPairs (macros.getModuleEntries reference src)
  let substitutions := if bitvec then [
    (`BitVec.«_aux_Init_Data_BitVec_Basic___macroRules_BitVec_term__#___1», `OmegaChecks.InitCompiler.HostedBitVec.expandLiteral),
    (`BitVec.«_aux_Init_Data_BitVec_Basic___macroRules_BitVec_term__#'___1», `OmegaChecks.InitCompiler.HostedBitVec.expandBounded)]
    else if owner == `OmegaInit.Data.Format.Macro then
      [(`Std.«_aux_Init_Data_Format_Macro___macroRules_Std_termF!__1», `OmegaChecks.InitCompiler.HostedInterpolation.expandFormat)]
    else [(`«_aux_Init_Data_ToString_Macro___macroRules_termS!__1», `OmegaChecks.InitCompiler.HostedInterpolation.expand)]
  let expected ← expectedMacros.mapM fun (scope, key, implementation) => do
    let some target := substitutions.lookup implementation | throw <| IO.userError s!"unknown literal macro {implementation} in {owner}"
    pure (scope, key, target)
  let printers := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext
  let expectedPrinters := (globalPairs (printers.getModuleEntries reference src)).map fun (scope, key, n) =>
    (scope, InitKernelPort.portName key, n)
  unless expected.size == substitutions.length && globalPairs (macros.getModuleEntries env idx) == expected &&
      expectedPrinters.size == (if bitvec then 2 else 0) && globalPairs (printers.getModuleEntries env idx) == expectedPrinters do
    throw <| IO.userError s!"incorrect literal macro or unexpander registrations in {owner}"

private def portKey : Meta.DiscrTree.Key → Meta.DiscrTree.Key
  | .const n arity => .const (InitKernelPort.portName n) arity
  | .proj n field arity => .proj (InitKernelPort.portName n) field arity
  | key => key

/-- Compare each scope and dispatch entry of the pinned permutation notation.
The two executable descriptors must agree on binding powers and the spelling of the infix. -/
private def checkPermNotation (env full : Environment) (port : Name) (idx : ModuleIdx) : IO Unit := do
  let owner := counterpart port
  let vector := owner == `Init.Data.Vector.Perm
  let scope := if vector then `Vector else `Array
  let strictScope := InitKernelPort.portName scope
  let ref ← importModules #[{module := owner, importAll := true}] {} (level := .private)
  let some orig := ref.getModuleIdx? owner | throw <| IO.userError "missing pinned permutation module"
  let kind := scope ++ `«term_~_»
  let strictKind := InitKernelPort.portName kind
  let frontend := `OmegaChecks.InitCompiler.ArrayPermSyntax
  let parserName := frontend ++ (if vector then `vectorPermutation else `permutation)
  let readInfix (source : Environment) (name expectedKind : Name) := do
    let d ← IO.ofExcept <| unsafe source.evalConstCheck TrailingParserDescr {} `Lean.TrailingParserDescr name
    let .trailingNode k prec lhs (.binary `andthen (.symbol token) (.cat `term rhs)) := d
      | throw <| IO.userError s!"invalid infix parser descriptor {name}"
    unless k == expectedKind do throw <| IO.userError s!"invalid infix node kind {k}"
    return (prec, lhs, token, rhs)
  let original ← readInfix ref kind kind
  let printed := frontend ++ (if vector then `vectorPrinted else `printed)
  unless original == (← readInfix env parserName strictKind) && original == (← readInfix env printed printed) do
    throw <| IO.userError "permutation parsing precedence or spelling differs"
  let parsers := Parser.parserExtension.ext
  let macros := Elab.macroAttribute.ext.ext
  let printers := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext
  let checkDispatch (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry))
      (scope key action : Name) := match entries with
    | #[.scoped ns e] => ns == scope && e.key == key && e.declName == action
    | _ => false
  for level in #[OLeanLevel.exported, .server, .private] do
    let expected := parsers.getModuleEntries ref orig (level := level)
    let actual := parsers.getModuleEntries env idx (level := level)
    let coherent := match expected, actual with
      | #[.scoped ns (.token tk), .global (.kind k), .scoped parserNs (.parser cat p prio)],
        #[.scoped ns' (.token tk'), .global (.kind k'), .scoped parserNs' (.parser cat' p' prio')] =>
          ns == scope && parserNs == ns && ns' == strictScope && parserNs' == ns' &&
            tk == "~" && tk' == tk && k == kind && k' == strictKind && cat == `term &&
            cat' == cat && p == kind && p' == parserName && prio' == prio
      | _, _ => false
    unless coherent do throw <| IO.userError "permutation scoped parser registrations differ"
    let macroName := if vector then `Vector.«_aux_Init_Data_Vector_Perm___macroRules_Vector_term_~__1»
      else `Array.«_aux_Init_Data_Array_Perm___macroRules_Array_term_~__1»
    let printerName := if vector then `Vector._aux_Init_Data_Vector_Perm___unexpand_Vector_Perm_1
      else `Array._aux_Init_Data_Array_Perm___unexpand_Array_Perm_1
    unless checkDispatch (macros.getModuleEntries ref orig (level := level)) scope kind macroName &&
        checkDispatch (macros.getModuleEntries env idx (level := level)) strictScope strictKind
          (frontend ++ (if vector then `vectorExpand else `expand)) &&
        checkDispatch (printers.getModuleEntries ref orig (level := level)) scope (scope ++ `Perm) printerName &&
        checkDispatch (printers.getModuleEntries env idx (level := level)) strictScope (strictScope ++ `Perm)
          (frontend ++ (if vector then `vectorUnexpand else `unexpand)) do
      throw <| IO.userError s!"permutation scoped expansion or pretty printing dispatch differs in {owner}"
    let refls := Meta.Rfl.reflExt.ext
    let #[.global (reflName, keys)] := refls.getModuleEntries ref orig (level := level)
      | throw <| IO.userError "missing pinned permutation reflexivity rule"
    let #[.global (strictRefl, strictKeys)] := refls.getModuleEntries env idx (level := level)
      | throw <| IO.userError "missing permutation reflexivity rule"
    unless reflName == scope ++ `Perm.refl && strictRefl == InitKernelPort.portName reflName &&
        strictKeys == keys.map portKey do
      throw <| IO.userError "permutation reflexivity registration differs"
    unless metaExt.getModuleEntries env idx (level := level) == #[strictKind] &&
        (metaExt.getModuleEntries ref orig (level := level)).contains kind do
      throw <| IO.userError "incorrect permutation parser declaration visibility"
  unless InitKernelPort.exactDefinition ref full.toKernelEnv kind &&
      (IR.findEnvDecl ref kind).isSome && (IR.findEnvDecl env strictKind).isSome do
    throw <| IO.userError "incorrect permutation parser implementation"

/-- The compiler may specialize a private helper inside a publicly callable definition. -/
private def checkSpecializations (env : Environment) (owner : Name) : IO Unit := do
  let some idx := env.getModuleIdx? owner | throw <| IO.userError s!"missing native owner {owner}"
  let specs := Compiler.LCNF.specExtension.getModuleEntries env idx (level := .private)
  unless specs.isEmpty do
    let base := Compiler.LCNF.baseExt.getModuleEntries env idx (level := .private)
    for entry in specs do
      let some decl := base.find? (·.name == entry.declName)
        | throw <| IO.userError s!"no compiled signature for specialization of {entry.declName} in {owner}"
      unless env.getModuleIdxFor? entry.declName == some idx &&
          entry.paramsInfo.size == decl.params.size &&
          entry.paramsInfo.any Compiler.LCNF.SpecParamInfo.causesSpecialization do
        throw <| IO.userError s!"invalid parameter specialization for {entry.declName} in {owner}"

private def sameMatcherInfo (a b : Meta.MatcherInfo) : Bool :=
  a.numParams == b.numParams && a.numDiscrs == b.numDiscrs && a.altInfos == b.altInfos &&
  a.uElimPos? == b.uElimPos? && a.discrInfos.map (·.hName?) == b.discrInfos.map (·.hName?) &&
  a.overlaps.map.size == b.overlaps.map.size &&
  a.overlaps.map.all fun i set => (b.overlaps.map[i]?).any fun other => set.toList == other.toList

/-- A matcher whose dependent binders contain proof casts can keep the pinned
metadata when its compiled type and body are the exact checked translations. -/
private def matchesPinnedDefinition (source target : Environment) (name : Name) : IO Bool := do
  if InitKernelPort.exactDefinition source target.toKernelEnv name then return true
  unless isPrivateName name do return false
  let some (.defnInfo original) := source.find? name | return false
  let some (.defnInfo installed) := target.find? (InitKernelPort.portName name) | return false
  unless original.levelParams == installed.levelParams && original.safety == installed.safety &&
      original.safety == .safe do return false
  let rules ← InitCompiler.loadConstructiveRules
  return installed.type.equal (← InitCompiler.translateConstructiveBody source original.type rules) &&
    installed.value.equal (← InitCompiler.translateConstructiveBody source original.value rules)

private def checkMatchers (strict full visible pinned : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let ext := Meta.Match.Extension.extension
  let entries := ext.getModuleEntries strict idx
  let some origIdx := visible.getModuleIdx? (counterpart owner)
    | throw <| IO.userError s!"missing official matcher owner for {owner}"
  let original := ext.getModuleEntries visible origIdx
  -- The upstream matcher extension exports identical entries to ordinary and server consumers.
  let server := ext.getModuleEntries strict idx (level := .server)
  unless entries.size == server.size && (entries.zip server).all (fun (a, b) =>
      a.name == b.name && sameMatcherInfo a.info b.info) do
    throw <| IO.userError s!"inconsistent server matcher registrations in {owner}"
  for entry in entries do
    let upstream := InitKernelPort.originalName entry.name
    unless InitKernelPort.portName upstream == entry.name &&
        strict.getModuleIdxFor? entry.name == some idx &&
        visible.getModuleIdxFor? upstream == some origIdx &&
        original.any (fun e => e.name == upstream && sameMatcherInfo entry.info e.info) &&
        (← matchesPinnedDefinition pinned full upstream) do
      throw <| IO.userError s!"unmatched matcher registration for {entry.name} in {owner}"

  for constant in strict.header.moduleData[idx]!.constants do
    unless constant.name == Meta.mkSmartUnfoldingNameFor constant.name.getPrefix do continue
    let upstream := InitKernelPort.originalName constant.name
    unless visible.getModuleIdxFor? upstream == some origIdx &&
        constant.name.getPrefix == InitKernelPort.portName upstream.getPrefix &&
        InitKernelPort.exactDefinition pinned full.toKernelEnv upstream &&
        InitKernelPort.exactDefinition pinned full.toKernelEnv upstream.getPrefix do
      throw <| IO.userError s!"unmatched smart unfolding definition for {constant.name} in {owner}"
    let some (.defnInfo helper) := strict.find? constant.name | continue
    if let some missing := helper.value.find? fun expr => Id.run do
        let some app := Meta.smartUnfoldingMatch? expr | return false
        let some matcher := app.getAppFn.constName? | return true
        let some home := strict.getModuleIdxFor? matcher | return true
        return !(ext.getModuleEntries strict home).any (·.name == matcher) then
      throw <| IO.userError s!"unregistered smart unfolding matcher in {constant.name}: {missing}"

/-- Compare the exported grammar and dispatch tables with the corresponding pinned registrations. -/
private def checkRangeSyntax (env : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let upstream := counterpart owner
  let ref ← importModules #[{module := upstream}] {}
  let orig := (ref.getModuleIdx? upstream).get!
  let subarray := owner == `OmegaInit.Data.Array.Subarray
  let parsers := Parser.parserExtension.ext
  let macros := Elab.macroAttribute.ext.ext
  let rules := if subarray then InitCompiler.AutoParam.sliceNotations else InitCompiler.AutoParam.rangeNotations
  let frontend := if subarray then `OmegaChecks.InitCompiler.SubarraySyntax else `OmegaChecks.InitCompiler.RangeSyntax
  for level in #[OLeanLevel.exported, .server, .private] do
    let actual := parsers.getModuleEntries env idx (level := level)
    let expected := parsers.getModuleEntries ref orig (level := level)
    unless actual.size == expected.size do throw <| IO.userError "incorrect range parser entries"
    for entry in actual, pinned in expected do
      let ok := match entry, pinned with
        | .global (.token a), .global (.token b) => a == b
        | .global (.kind a), .global (.kind b) => rules.any (fun r => r.1 == a && a == `Omega ++ b)
        | .global (.parser cat a p), .global (.parser cat₀ b p₀) =>
          cat == cat₀ && p == p₀ && rules.any (fun (kind, parser, _) => kind == `Omega ++ b && a == frontend ++ parser)
        | _, _ => false
      unless ok do throw <| IO.userError "incorrect range syntax registration"
    let registered := macros.getModuleEntries env idx (level := level)
    let original := macros.getModuleEntries ref orig (level := level)
    let macroCount := rules.size + (if subarray then 0 else 1)
    unless registered.size == macroCount && original.size == macroCount do
      throw <| IO.userError "incorrect range macro count"
    for (kind, _, expansion) in rules do
      unless original.any (fun | .global e => `Omega ++ e.key == kind && ref.getModuleIdxFor? e.declName == some orig | _ => false) &&
          registered.any (fun | .global e => e.key == kind && e.declName == frontend ++ expansion | _ => false) do
        throw <| IO.userError s!"incorrect range macro for {kind}"

    unless subarray do
      let key := `tacticGet_elem_tactic_extensible
      unless original.any (fun | .global e => e.key == key && ref.getModuleIdxFor? e.declName == some orig | _ => false) &&
          registered.any (fun | .global e => e.key == key && e.declName == InitCompiler.AutoParam.rangeBound | _ => false) do
        throw <| IO.userError "incorrect legacy range index tactic"

/-- Check every node of the generated tactic, including hygiene, pre-resolutions and source info. -/
private def checkRangeExpansion (ref env : Environment) (pinned action key : Name) : IO Unit := do
  let run (source : Environment) (name : Name) (input : Syntax) := do
    let f ← IO.ofExcept <| unsafe source.evalConstCheck Macro {} `Lean.Macro name
    let ctx : Macro.Context := ⟨default, `RangeIndexClient, firstFrontendMacroScope, 0, 256, input⟩
    match f input ctx default with
    | .ok stx _ => return stx
    | .error .. => throw <| IO.userError s!"range macro {name} rejected its registered syntax"
  let input := Syntax.node .none key #[.atom .none "get_elem_tactic_extensible"]
  let before ← run ref pinned input
  let before ← if pinned.getRoot == `Std then pure before else do
    let some (_, basic, _) := InitCompiler.AutoParam.polymorphicRangeMacros.find? (·.1 == `OmegaInit.Data.Range.Polymorphic.Basic)
      | throw <| IO.userError "missing pinned exact-bound rule"
    let fallback ← run ref basic input
    let arithmetic := before[1].getArgs
    let exactBounds := fallback[1].getArgs
    unless before.isOfKind `Lean.Parser.Tactic.first && fallback.isOfKind `Lean.Parser.Tactic.first &&
        arithmetic.size == 2 && exactBounds.size == 4 &&
        arithmetic.back!.eqWithInfo exactBounds.back! do
      throw <| IO.userError "unexpected pinned index tactic alternatives"
    pure <| before.setArg 1 (before[1].modifyArgs fun _ => #[arithmetic[0]!] ++ exactBounds)
  let after ← run env action input
  let names := [`Std.Rco.Internal.get_elem_helper_upper_open, `Std.Roo.Internal.get_elem_helper_upper_open,
    `Std.Rio.Internal.get_elem_helper_upper_open, `Std.Rcc.mem_iff, `Std.Rco.mem_iff, `Std.Rci.mem_iff,
    `Std.Roc.mem_iff, `Std.Roo.mem_iff, `Std.Roi.mem_iff,
    `Std.Ric.mem_iff, `Std.Rio.mem_iff, `Std.Rii.mem_iff, `Vector.size,
    `Array.size_mkSlice_rco, `Array.size_mkSlice_rcc, `Array.size_mkSlice_rci,
    `Array.size_mkSlice_roo, `Array.size_mkSlice_roc, `Array.size_mkSlice_roi,
    `Array.size_mkSlice_rio, `Array.size_mkSlice_ric, `Array.size_mkSlice_rii]
  let move := fun (n : Name) => if names.contains n.eraseMacroScopes then `Omega ++ n else n
  let expected := before.rewriteBottomUp fun
    | .ident info raw n rs => .ident info raw (move n) (rs.map fun
      | .decl r fields =>
        let whole := fields.foldl Name.str r
        .decl (if names.contains whole then `Omega ++ r else move r) fields
      | .namespace r => .namespace (if [`Std, `Std.PRange].contains r then `Omega ++ r else move r))
    | other => other
  unless after.eqWithInfo expected do throw <| IO.userError "polymorphic range tactic expansion mismatch"

/-- Compare the parser table, ordered macro expansions, and their native declarations. -/
private def checkTerminationSyntax (env full : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let upstream := counterpart owner
  let ref ← importModules #[{module := upstream, importAll := true}] {} (level := .private)
  let orig := (ref.getModuleIdx? upstream).get!
  let handlers := if owner == `OmegaInit.WFTactics then InitCompiler.AutoParam.wellFoundedHandlers
    else InitCompiler.AutoParam.arrayHandlers
  let parsers := Parser.parserExtension.ext
  let macros := Elab.macroAttribute.ext.ext
  for level in #[OLeanLevel.exported, .server, .private] do
    let actual := parsers.getModuleEntries env idx (level := level)
    let expected := parsers.getModuleEntries ref orig (level := level)
    let same := (actual.zip expected).all fun (a, b) =>
      match a, b with
      | .global (.token x), .global (.token y) => x == y
      | .global (.kind x), .global (.kind y) => x == y
      | .global (.parser cat n p), .global (.parser cat₀ n₀ p₀) => cat == cat₀ && n == n₀ && p == p₀
      | _, _ => false
    unless actual.size == expected.size && same do throw <| IO.userError s!"incorrect termination grammar in {owner}"
    let fullIdx := (full.getModuleIdx? owner).get!
    let metas := Lean.declMetaExt.getModuleEntries full fullIdx (level := level)
    let roots := (Lean.declMetaExt.getModuleEntries ref orig (level := level)).filter ref.contains
    let targets := roots.map InitKernelPort.portName
    let kernelMetas := metas.filter full.contains
    unless targets.qsort Name.quickLt == kernelMetas.qsort Name.quickLt do
      throw <| IO.userError s!"incorrect termination meta declarations in {owner}: extra {kernelMetas.filter (!targets.contains ·)}, missing {targets.filter (!kernelMetas.contains ·)}"
    let mut pending := targets.toList
    let mut reachable : NameSet := {}
    while let n :: rest := pending do
      pending := rest
      unless reachable.contains n do
        reachable := reachable.insert n
        if let some code := IR.findEnvDecl full n then
          pending := (IR.collectUsedDecls full [code]).toList ++ pending
    for n in metas do
      unless reachable.contains n do throw <| IO.userError s!"unrelated native tactic helper {n}"
    let registered := macros.getModuleEntries env idx (level := level)
    let original := macros.getModuleEntries ref orig (level := level)
    unless registered.size == original.size && original.size == handlers.size do
      throw <| IO.userError s!"incorrect termination macro count in {owner}"
    for a in registered, b in original, (kind, action) in handlers do
      let .global installed := a | throw <| IO.userError "expected global termination macro"
      let .global pinned := b | throw <| IO.userError "expected global pinned termination macro"
      let target := InitKernelPort.portName pinned.declName
      unless kind == installed.key && kind == pinned.key && installed.declName == action &&
          full.getModuleIdxFor? target == some idx && InitKernelPort.exactDefinition ref full.toKernelEnv pinned.declName &&
          (IR.findEnvDecl full action).isSome && (IR.findEnvDecl full target).isSome do
        throw <| IO.userError s!"incorrect termination macro {pinned.declName}"

/-- Check the copied kernel declaration and the host-facing macro at the same lexical import. -/
private def checkPolymorphicRangeSyntax (env full : Environment) (idx : ModuleIdx)
    (owner name action : Name) : IO Unit := do
  let ref ← importModules #[{module := owner, importAll := true}] {} (level := .private)
  let some orig := ref.getModuleIdx? owner | throw <| IO.userError "missing pinned range tactic"
  let target := InitKernelPort.portName name
  let key := InitCompiler.AutoParam.indexTactic
  let ext := Elab.macroAttribute.ext.ext
  for level in #[OLeanLevel.exported, .server, .private] do
    let registered := fun (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) impl =>
      match entries with
      | #[.global e] => e.key == key && e.declName == impl
      | _ => false
    unless registered (ext.getModuleEntries ref orig (level := level)) name &&
        registered (ext.getModuleEntries env idx (level := level)) action &&
        metaExt.getModuleEntries ref orig (level := level) == #[name] &&
        metaExt.getModuleEntries env idx (level := level) == #[target] do
      throw <| IO.userError "incorrect polymorphic range index tactic registration"
  unless ref.getModuleIdxFor? name == some orig && env.getModuleIdxFor? target == some idx &&
      InitKernelPort.exactDefinition ref full.toKernelEnv name &&
      env.getModuleIdxFor? action == env.getModuleIdx? `OmegaInit.Tactics &&
      (IR.findEnvDecl env action).isSome && (IR.findEnvDecl env target).isSome do
    throw <| IO.userError "incorrect polymorphic range index tactic implementation"
  checkRangeExpansion ref env name action key

private def hasPinnedCompilerRule (owner : Name) : Bool :=
  #[`OmegaInit.WFComputable, `OmegaInit.Data.List.SplitOn.Basic, `OmegaInit.Data.List.ControlImpl,
    `OmegaInit.Data.List.Sort.Impl, `OmegaInit.Data.Vector.Attach].contains owner

private def checkGrammarEntries (env pinned : Environment) (idx orig : ModuleIdx) (mod : Name) (level : OLeanLevel) : IO Unit := do
  let parsers := Parser.parserExtension.ext
  let source := parsers.getModuleEntries pinned orig (level := level)
  let strict := parsers.getModuleEntries env idx (level := level)
  let scope := fun n => if #[`Init.Internal.Order.Tactic, `Init.Grind.Interactive].contains mod then InitKernelPort.portName n else n
  let agree := (strict.zip source).all fun (a, b) => match a, b with
    | .global (.token v), .global (.token w) => v == w
    | .global (.kind v), .global (.kind w) => v == w
    | .global (.category cat ref bh), .global (.category cat' ref' bh') =>
      cat == cat' && ref == InitKernelPort.portName ref' && bh == bh'
    | .global (.parser cat n pr), .global (.parser cat' n' pr') => cat == cat' && n == n' && pr == pr'
    | .scoped ns (.parser cat n pr), .scoped ns' (.parser cat' n' pr') =>
      ns == scope ns' && cat == cat' && n == n' && pr == pr'
    | .scoped ns (.token tk), .scoped ns' (.token tk') => ns == scope ns' && tk == tk'
    | _, _ => false
  unless !source.isEmpty && strict.size == source.size && agree do
    throw <| IO.userError "binder grammar differs from the pinned lexer or parser"

/-- Compare the complete pinned binder grammar, its quotation parser and the distinct
actions dispatched for each quantified expression and relation. -/
private def checkPinnedGrammar (env : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let mod := counterpart owner
  let pinned ← importModules #[{module := mod, importAll := true}] {} (level := .private)
  let some orig := pinned.getModuleIdx? mod | throw <| IO.userError "missing pinned grammar"
  let _parsers := Parser.parserExtension.ext
  let macros := Elab.macroAttribute.ext.ext
  for level in #[OLeanLevel.exported, .server, .private] do
    if #[`Init.Data.List.Notation, `Init.Data.Array.Basic, `Init.GetElem, `Init.Control.Basic].contains mod then
      let ext := Parser.Term.Doc.recommendedSpellingExt
      let byName := Parser.Term.Doc.recommendedSpellingByNameExt
      let record (r : Parser.Term.Doc.RecommendedSpelling) :=
        (r.«notation», r.recommendedSpelling, r.additionalInformation?)
      let upstream := ext.getModuleEntries pinned orig (level := level)
      let downstream := ext.getModuleEntries env idx (level := level)
      let named := fun (xs : Array (Name × Array Parser.Term.Doc.RecommendedSpelling)) =>
        xs.map fun (name, rs) => (name, rs.map record)
      let expected := (named (byName.getModuleEntries pinned orig (level := level))).map
        fun (name, entries) => (InitKernelPort.portName name, entries)
      let actual := named (byName.getModuleEntries env idx (level := level))
      let count := if mod == `Init.GetElem then 4 else if mod == `Init.Control.Basic then 6 else 2
      unless upstream.size == count && upstream.map record == downstream.map record &&
          expected.qsort (Name.quickLt ·.1 ·.1) == actual.qsort (Name.quickLt ·.1 ·.1) do
        throw <| IO.userError s!"literal recommended spellings differ in {owner}"
    checkGrammarEntries env pinned idx orig mod level
    let originals := macros.getModuleEntries pinned orig (level := level)
    let installed := macros.getModuleEntries env idx (level := level)
    if let some rules := InitCompiler.AutoParam.operatorRules? mod then
      let entries := fun (xs : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
        xs.filterMap fun | .global e => some (e.key, e.declName) | _ => none
      let printers := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext
      let expected := if mod == `Init.Control.Basic then InitCompiler.AutoParam.controlPrinters else #[]
      let sourcePrinters := printers.getModuleEntries pinned orig (level := level)
      let strictPrinters := printers.getModuleEntries env idx (level := level)
      unless sourcePrinters.size == expected.size && strictPrinters.size == expected.size &&
          entries sourcePrinters == expected && entries strictPrinters == expected.map (fun (k, a) => (InitKernelPort.portName k, a)) do
        throw <| IO.userError s!"incorrect operator unexpanders for {owner}"
      unless originals.size == rules.size && installed.size == rules.size &&
          entries originals == rules.map (fun (k, a, _) => (k, a)) &&
          entries installed == rules.map (fun (k, _, a) => (k, a)) do
        throw <| IO.userError s!"incorrect operator macro registrations for {owner}"
      continue
    if #[`Init.Simproc, `Init.CbvSimproc].contains mod then
      let names := fun (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
        entries.filterMap fun | .global e => some (e.key, e.declName) | _ => none
      let chosen := if mod == `Init.Simproc then InitCompiler.AutoParam.simprocMacros else InitCompiler.AutoParam.cbvSimprocMacros
      unless names installed == chosen && originals.size == chosen.size &&
          (names originals).map Prod.fst == chosen.map Prod.fst do
        throw <| IO.userError "incorrect simproc macro dispatch"
      continue
    if mod == `Init.MacroTrace then
      let #[.global o] := originals | throw <| IO.userError "unexpected upstream trace macro"
      let #[.global d] := installed | throw <| IO.userError "unexpected strict trace macro"
      unless d.key == o.key && o.key == `Lean.«termMacro.trace[_]_» &&
          o.declName == `Lean.«_aux_Init_MacroTrace___macroRules_Lean_termMacro.trace[_]__1» &&
          d.declName == `OmegaChecks.InitCompiler.HostedInterpolation.expandTrace do
        throw <| IO.userError "incorrect macro trace dispatch"
      continue
    if mod == `Init.Try then
      let names := fun (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
        entries.filterMap fun | .global e => some (e.key, e.declName) | _ => none
      let printers := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext
      let printed := names (printers.getModuleEntries pinned orig (level := level))
      let mapped := printed.map fun (key, action) => (InitKernelPort.portName key, action)
      let aliases := Parser.Tactic.Doc.tacticAlternativeExt
      let pairs := aliases.getModuleEntries pinned orig (level := level)
      unless names originals == InitCompiler.AutoParam.tryMacros && names installed == names originals &&
          installed.size == originals.size && pairs.size == 1 && aliases.getModuleEntries env idx (level := level) == pairs &&
          printed == #[(`Lean.Try.Marker, `Lean.Try.markerUnexpander)] &&
          names (printers.getModuleEntries env idx (level := level)) == mapped do
        throw <| IO.userError "incorrect try tactic macro, alternative, or marker printer"
      continue
    if mod == `Init.Grind.Tactics then
      let ext := Meta.Grind.symbolPrioExt.ext
      let entries (xs : Array (ScopedEnvExtension.Entry Meta.Grind.SymbolPriorityEntry)) :=
        xs.filterMap fun | .global e => some (e.declName, e.prio) | _ => none
      let source := entries (ext.getModuleEntries pinned orig (level := level))
      let actual := entries (ext.getModuleEntries env idx (level := level))
      unless source.size == 15 && actual == source.map (fun (n, p) => (InitKernelPort.portName n, p)) do
        throw <| IO.userError "incorrect E-matching symbol priorities"
      let #[.global rule] := installed | throw <| IO.userError "incorrect standalone grind registration"
      unless originals.isEmpty && (rule.key, rule.declName) == InitCompiler.AutoParam.constructiveGrindMacro do
        throw <| IO.userError "incorrect standalone grind action"
      continue
    if #[`Init.Grind.Annotated, `Init.Grind.Lint, `Init.Grind.Attr, `Init.Guard, `Init.Sym.Simp.SimprocDSL, `Init.Sym.DSimp.DSimprocDSL, `Init.Internal.Order.Tactic].contains mod then
      unless originals.isEmpty && installed.isEmpty do
        throw <| IO.userError "unexpected macro registered by a parser-only module"
      continue
    if mod == `Init.Grind.Propagator then
      let #[.global origMacro] := originals | throw <| IO.userError "expected one pinned propagator macro"
      let #[.global dstMacro] := installed | throw <| IO.userError "expected one strict propagator macro"
      unless origMacro.key == dstMacro.key &&
          origMacro.declName == `Lean.Parser.«_aux_Init_Grind_Propagator___macroRules_Lean_Parser_command_Builtin_grind_propagator____:=__1» &&
          (dstMacro.key, dstMacro.declName) == InitCompiler.AutoParam.grindPropagatorMacro do
        throw <| IO.userError "incorrect builtin propagator macro"
      continue
    if #[`Init.Meta, `Init.Grind.Interactive].contains mod then
      let names := fun (xs : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
        xs.filterMap fun | .global x => some (x.key, x.declName) | _ => none
      let selected := if mod == `Init.Meta then InitCompiler.AutoParam.metaMacros else InitCompiler.AutoParam.interactiveGrindMacros
      let expected := (names originals).filter fun (key, _) => selected.any (·.1 == key)
      let mapped := expected.map fun (key, action) =>
        if mod == `Init.Meta && key == `Lean.Parser.Tactic.tacticErw___ &&
            action == `Lean.Parser.Tactic._aux_Init_Meta___macroRules_Lean_Parser_Tactic_tacticErw____1 then
          (key, `OmegaChecks.InitCompiler.ExtraTacticSyntax.rewriteDefault)
        else if mod == `Init.Meta && key == `Lean.Parser.Tactic.constructorBang &&
            action == `Lean.Parser.Tactic._aux_Init_Meta___macroRules_Lean_Parser_Tactic_constructorBang_1 then
          (key, `OmegaChecks.InitCompiler.ExtraTacticSyntax.firstConstructor)
        else (key, action)
      unless mapped == selected && names installed == mapped && installed.size == selected.size do
        throw <| IO.userError "incorrect pinned macro dispatch"
      continue
    if [`Init.TacticsExtra, `Init.Conv, `Init.NotationExtra, `Init.Data.List.Notation, `Init.Data.Array.Basic].contains mod then
      let selected := match mod with
        | `Init.Conv => InitCompiler.AutoParam.convMacros
        | `Init.NotationExtra => InitCompiler.AutoParam.notationExtraMacros
        | `Init.Data.List.Notation => #[InitCompiler.AutoParam.listLiteralMacro]
        | `Init.Data.Array.Basic => #[InitCompiler.AutoParam.arrayLiteralMacro]
        | _ => InitCompiler.AutoParam.extraTacticMacros
      let names := fun (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
        entries.filterMap fun | .global e => some (e.key, e.declName) | _ => none
      let matched := (names originals).filter fun entry => selected.any (·.1 == entry.1)
      unless names installed == selected && matched.map Prod.fst == selected.map Prod.fst &&
          (matched.zip selected).all (fun (up, down) =>
            up.2 == down.2 ||
              mod == `Init.Data.Array.Basic && originals.size == 1 &&
                up.2 == `«_aux_Init_Data_Array_Basic___macroRules_term#[_,]_1» && down == InitCompiler.AutoParam.arrayLiteralMacro ||
              mod == `Init.Data.List.Notation && originals.size == 1 &&
                up.2 == `Lean.«_aux_Init_Data_List_Notation___macroRules_term[_]_1» && down == InitCompiler.AutoParam.listLiteralMacro ||
              mod == `Init.NotationExtra && up.2 == `«_aux_Init_NotationExtra___macroRules_term%[_|_]_1» && down == InitCompiler.AutoParam.listTailMacro ||
              mod == `Init.NotationExtra && (`OmegaChecks.InitCompiler.ExplicitBinderSyntax).isPrefixOf down.2 ||
              mod == `Init.TacticsExtra && (`OmegaChecks.InitCompiler.ExtraTacticSyntax).isPrefixOf down.2) do
        throw <| IO.userError s!"incorrect pinned macro dispatch for {owner}"
      continue
    if mod == `Init.RCases then
      unless installed.isEmpty && originals.isEmpty do throw <| IO.userError "unexpected case tactic macro"
      continue
    let actions := InitCompiler.AutoParam.binderActions
    unless installed.size == actions.size && originals.size == actions.size do
      throw <| IO.userError "incorrect binder predicate macro count"
    for ((up, down), (_, action)) in (originals.zip installed).zip actions do
      let .global u := up | throw <| IO.userError "expected a global upstream binder macro"
      let .global d := down | throw <| IO.userError "expected a global strict binder macro"
      unless u.key == d.key && d.declName == action && env.contains action do
        throw <| IO.userError "unexpected binder predicate macro dispatch"

private def checkElaboration (env full : Environment) (reference? : Option Environment)
    (owner : Name) (idx : ModuleIdx) : IO Unit := do
  if owner == `OmegaInit.System.IO && full.contains `Omega.IO.FS.Handle.putStr then
    let some ref := reference? | throw <| IO.userError "missing pinned path IO operations"
    if full.contains `Omega.IO.Process.spawn then InitPort.PathIO.checkProcesses ref full
    if full.contains `Omega.System.FilePath.metadata then InitPort.PathIO.checkMetadata ref full
    if full.contains `Omega.IO.getStdout then InitPort.PathIO.checkStreams ref full
    let expected := (← InitPort.PathIO.convertError ref full false) ++ (← InitPort.PathIO.convertError ref full true)
    let header ← IO.FS.readFile ((← checkoutRoot) / "src/OmegaChecks/InitPort/path_io_errors.h")
    unless expected == header do throw <| IO.userError "IO.Error conversion differs from the compiled layouts"
    for (op, upstream, symbol) in InitPort.PathIO.entries do
      if full.contains (InitKernelPort.portName op) then InitPort.PathIO.checkABI ref full op upstream symbol
  for (n, data) in externAttr.ext.getModuleEntries env idx do
    let (expectedOwner, symbol) ← match n with
      | `Omega.ShareCommon.Object.eq | `Omega.ShareCommon.Object.hash => do
        let original := InitKernelPort.originalName n
        let some pinned := InitPort.UnsafeRuntime.observerSymbol? full `Init.ShareCommon original true
          | throw <| IO.userError s!"invalid object observation ABI for {n}"
        if let some ref := reference? then
          unless InitPort.UnsafeRuntime.observerSymbol? ref `Init.ShareCommon original false == some pinned do
            throw <| IO.userError s!"invalid pinned object observation ABI for {original}"
        let symbol := if original == `ShareCommon.Object.hash then "omega_share_common_object_hash" else pinned
        pure (`OmegaInit.ShareCommon, symbol)
      | `Omega.ShareCommon.StateFactory.get => pure (`OmegaInit.ShareCommon, "l_ShareCommon_StateFactory_get")
      | `Omega.ShareCommon.StateFactory.mk => pure (`OmegaInit.ShareCommon, "omega_share_common_factory_mk")
      | `Omega.ShareCommon.State.mk => pure (`OmegaInit.ShareCommon, "l_ShareCommon_mkStateImpl")
      | `Omega.ShareCommon.State.shareCommon => pure (`OmegaInit.ShareCommon, "lean_state_sharecommon")
      | `Omega.EST.Out.ctorElim => pure (`OmegaInit.System.ST, "omega_est_out_elim")
      | `Omega.IO.getNumHeartbeats | `Omega.IO.setNumHeartbeats | `Omega.IO.monoMsNow | `Omega.IO.monoNanosNow
      | `Omega.IO.Process.getPID | `Omega.IO.getTID | `Omega.IO.initializing | `Omega.IO.sleep
      | `Omega.timeit | `Omega.allocprof
      | `Omega.Runtime.forget | `Omega.Runtime.hold | `Omega.Runtime.markMultiThreaded | `Omega.Runtime.markPersistent => do
        let some ref := reference? | throw <| IO.userError "missing pinned runtime operation"
        let source := InitKernelPort.originalName n
        let symbol := source.mangle "omega_word_"
        discard <| InitPort.IONative.wrapper ref full n symbol
        pure (`OmegaInit.System.IO, symbol)
      | `Omega.IO.FS.hardLink => pure (`OmegaInit.System.IO, "omega_io_hard_link")
      | `Omega.IO.FS.realPath => pure (`OmegaInit.System.IO, "omega_io_real_path")
      | `Omega.IO.FS.createTempFile => pure (`OmegaInit.System.IO, "omega_io_create_temp_file")
      | `Omega.IO.FS.createTempDir => pure (`OmegaInit.System.IO, "omega_io_create_temp_dir")
      | `Omega.IO.appPath => pure (`OmegaInit.System.IO, "omega_io_app_path")
      | `Omega.IO.currentDir => pure (`OmegaInit.System.IO, "omega_io_current_dir")
      | `Omega.IO.Process.getCurrentDir => pure (`OmegaInit.System.IO, "omega_io_process_get_current_dir")
      | `Omega.IO.Process.setCurrentDir => pure (`OmegaInit.System.IO, "omega_io_process_set_current_dir")
      | `Omega.System.FilePath.readDir => pure (`OmegaInit.System.IO, "omega_io_read_dir")
      | `Omega.System.FilePath.metadata => pure (`OmegaInit.System.IO, "omega_io_metadata")
      | `Omega.System.FilePath.symlinkMetadata => pure (`OmegaInit.System.IO, "omega_io_symlink_metadata")
      | `Omega.IO.FS.readFile => pure (`OmegaInit.System.IO, "omega_io_read_file")
      | `Omega.IO.FS.readBinFile => pure (`OmegaInit.System.IO, "omega_io_read_bin_file")
      | `Omega.IO.FS.lines => pure (`OmegaInit.System.IO, "omega_io_read_lines")
      | `Omega.IO.FS.Handle.lines => pure (`OmegaInit.System.IO, "omega_io_handle_lines")
      | `Omega.IO.FS.Handle.readToEnd => pure (`OmegaInit.System.IO, "omega_io_handle_read_to_end")
      | `Omega.IO.FS.Handle.readBinToEnd => pure (`OmegaInit.System.IO, "omega_io_handle_read_bin_to_end")
      | `Omega.IO.FS.Handle.readBinToEndInto => pure (`OmegaInit.System.IO, "omega_io_handle_read_bin_into")
      | `Omega.IO.setStdin => pure (`OmegaInit.System.IO, "omega_io_set_stdin")
      | `Omega.IO.setStdout => pure (`OmegaInit.System.IO, "omega_io_set_stdout")
      | `Omega.IO.setStderr => pure (`OmegaInit.System.IO, "omega_io_set_stderr")
      | `Omega.IO.getStdin => pure (`OmegaInit.System.IO, "omega_io_get_stdin")
      | `Omega.IO.getStdout => pure (`OmegaInit.System.IO, "omega_io_get_stdout")
      | `Omega.IO.getStderr => pure (`OmegaInit.System.IO, "omega_io_get_stderr")
      | `Omega.IO.Process.spawn => pure (`OmegaInit.System.IO, "omega_io_process_spawn")
      | `Omega.IO.Process.Child.wait => pure (`OmegaInit.System.IO, "omega_io_process_child_wait")
      | `Omega.IO.Process.Child.tryWait => pure (`OmegaInit.System.IO, "omega_io_process_child_try_wait")
      | `Omega.IO.Process.Child.kill => pure (`OmegaInit.System.IO, "omega_io_process_child_kill")
      | `Omega.IO.Process.Child.takeStdin => pure (`OmegaInit.System.IO, "omega_io_process_child_take_stdin")
      | `Omega.IO.Process.Child.pid => pure (`OmegaInit.System.IO, "omega_io_process_child_pid")
      | `Omega.IO.Process.exit => pure (`OmegaInit.System.IO, "omega_io_exit")
      | `Omega.IO.Process.forceExit => pure (`OmegaInit.System.IO, "omega_io_force_exit")
      | `Omega.IO.getRandomBytes => pure (`OmegaInit.System.IO, "omega_io_random_bytes")
      | `Omega.IO.Prim.setAccessRights => pure (`OmegaInit.System.IO, "omega_io_set_access_rights")
      | `Omega.IO.FS.Handle.mk => pure (`OmegaInit.System.IO, "omega_io_handle_mk")
      | `Omega.IO.FS.Handle.lock => pure (`OmegaInit.System.IO, "omega_io_handle_lock")
      | `Omega.IO.FS.Handle.tryLock => pure (`OmegaInit.System.IO, "omega_io_handle_try_lock")
      | `Omega.IO.FS.Handle.unlock => pure (`OmegaInit.System.IO, "omega_io_handle_unlock")
      | `Omega.IO.FS.Handle.isTty => pure (`OmegaInit.System.IO, "omega_io_handle_is_tty")
      | `Omega.IO.FS.Handle.flush => pure (`OmegaInit.System.IO, "omega_io_handle_flush")
      | `Omega.IO.FS.Handle.rewind => pure (`OmegaInit.System.IO, "omega_io_handle_rewind")
      | `Omega.IO.FS.Handle.truncate => pure (`OmegaInit.System.IO, "omega_io_handle_truncate")
      | `Omega.IO.FS.Handle.read => pure (`OmegaInit.System.IO, "omega_io_handle_read")
      | `Omega.IO.FS.Handle.write => pure (`OmegaInit.System.IO, "omega_io_handle_write")
      | `Omega.IO.FS.Handle.getLine => pure (`OmegaInit.System.IO, "omega_io_handle_get_line")
      | `Omega.IO.FS.Handle.putStr => pure (`OmegaInit.System.IO, "omega_io_handle_put_str")
      | `Omega.IO.getEnv => pure (`OmegaInit.System.IO, "omega_io_get_env")
      | `Omega.IO.FS.createDir => pure (`OmegaInit.System.IO, "omega_io_create_dir")
      | `Omega.IO.FS.removeDir => pure (`OmegaInit.System.IO, "omega_io_remove_dir")
      | `Omega.IO.FS.removeFile => pure (`OmegaInit.System.IO, "omega_io_remove_file")
      | `Omega.IO.FS.rename => pure (`OmegaInit.System.IO, "omega_io_rename")
      | `Omega.Void.mk => pure (`OmegaInit.System.ST, "lean_void_mk")
      | `Nat.div => pure (`OmegaInit.Prelude, "lean_nat_div")
      | `Nat.mod => pure (`OmegaInit.Prelude, "lean_nat_mod")
      | `Nat.gcd => pure (`OmegaInit.Data.Nat.Gcd, "lean_nat_gcd")
      | `Nat.ble => pure (`OmegaInit.Prelude, "lean_nat_dec_le")
      | `Nat.beq => pure (`OmegaInit.Prelude, "lean_nat_dec_eq")
      | `Nat.add => pure (`OmegaInit.Prelude, "lean_nat_add")
      | `Nat.sub => pure (`OmegaInit.Prelude, "lean_nat_sub")
      | `Nat.mul => pure (`OmegaInit.Prelude, "lean_nat_mul")
      | `Nat.pow => pure (`OmegaInit.Prelude, "lean_nat_pow")
      | `Nat.decEq => pure (`OmegaInit.Prelude, "lean_nat_dec_eq")
      | `Omega.ST.Prim.Ref.put => do
        let args := #[(IR.IRType.erased, false), (.erased, false), (.tobject, true), (.tobject, false)]
        InitPort.NativeState.verify full n (args.push (.tobject, false)) .object "omega_st_ref_put"
        if let some ref := reference? then
          InitPort.NativeState.verify ref `ST.Prim.Ref.put (args.push (.void, false)) .tagged "lean_st_ref_put"
        pure (`OmegaInit.System.ST, "omega_st_ref_put")
      | `Omega.ST.Prim.Ref.swap => pure (`OmegaInit.System.ST, "omega_st_ref_swap")
      | `Omega.IO.rand => pure (`OmegaInit.Data.Random, "omega_io_rand")
      | `Omega.ST.Prim.Ref.modify => pure (`OmegaInit.System.ST, "omega_st_ref_modify")
      | `Omega.ST.Prim.Ref.set => pure (`OmegaInit.System.ST, "omega_st_ref_set")
      | `Omega.ST.Prim.Ref.ptrEq => pure (`OmegaInit.System.ST, "omega_st_ref_ptr_eq")
      | `Omega.ST.Prim.mkRef => pure (`OmegaInit.System.ST, "omega_st_mk_ref")
      | `Omega.Task.spawn => pure (`OmegaInit.Core, "omega_task_spawn")
      | `Omega.Task.map => pure (`OmegaInit.Core, "omega_task_map")
      | `Omega.Task.bind => pure (`OmegaInit.Core, "omega_task_bind")
      | `Task.pure => pure (`OmegaInit.Core, "lean_task_pure")
      | `Task.get => pure (`OmegaInit.Core, "lean_task_get_own")
      | `Omega.IO.Promise.resultD => pure (`OmegaInit.System.Promise, "omega_io_promise_result_d")
      | `Omega.IO.Promise.result? => pure (`OmegaInit.System.Promise, "lean_io_promise_result_opt")
      | `Omega.IO.asTask | `Omega.EIO.asTask => pure (`OmegaInit.System.IO, "omega_io_except_as_task")
      | `Omega.IO.mapTask | `Omega.EIO.mapTask => pure (`OmegaInit.System.IO, "omega_io_except_map_task")
      | `Omega.IO.bindTask | `Omega.EIO.bindTask => pure (`OmegaInit.System.IO, "omega_io_except_bind_task")
      | `Omega.IO.chainTask | `Omega.EIO.chainTask => pure (`OmegaInit.System.IO, "omega_io_except_chain_task")
      | `Omega.IO.mapTasks | `Omega.EIO.mapTasks => pure (`OmegaInit.System.IO, "omega_io_except_map_tasks")
      | `Omega.BaseIO.asTask => pure (`OmegaInit.System.IO, "omega_io_as_task")
      | `Omega.BaseIO.mapTask => pure (`OmegaInit.System.IO, "omega_io_map_task")
      | `Omega.BaseIO.chainTask => pure (`OmegaInit.System.IO, "omega_io_chain_task")
      | `Omega.BaseIO.mapTasks => pure (`OmegaInit.System.IO, "omega_io_map_tasks")
      | `Omega.BaseIO.bindTask => pure (`OmegaInit.System.IO, "omega_io_bind_task")
      | `Omega.IO.getTaskState => pure (`OmegaInit.System.IO, "omega_io_get_task_state")
      | `Omega.IO.hasFinished => pure (`OmegaInit.System.IO, "omega_io_task_has_finished")
      | `Omega.IO.wait => pure (`OmegaInit.System.IO, "omega_io_wait")
      | `Omega.IO.waitAny' => pure (`OmegaInit.System.IO, "omega_io_wait_any_rest")
      | `Omega.IO.waitAny => pure (`OmegaInit.System.IO, "omega_io_wait_any")
      | `Omega.IO.cancel => pure (`OmegaInit.System.IO, "omega_io_cancel")
      | `Omega.IO.checkCanceled => pure (`OmegaInit.System.IO, "omega_io_check_canceled")
      | `Omega.IO.Promise.new => pure (`OmegaInit.System.Promise, "omega_io_promise_new")
      | `Omega.IO.Promise.resolve => pure (`OmegaInit.System.Promise, "omega_io_promise_resolve")
      | `Omega.IO.Promise.isResolved => pure (`OmegaInit.System.Promise, "omega_io_promise_is_resolved")
      | `Omega.panicCore => pure (`OmegaInit.Prelude, "omega_panic_core")
      | `Omega.Array.get!Internal => pure (`OmegaInit.Prelude, "omega_array_get_bang")
      | `Omega.Char.ofNat => pure (`OmegaInit.Prelude, "omega_char_of_nat")
      | `Omega.String.toByteArray => pure (`OmegaInit.Prelude, "omega_string_to_bytes")
      | `Omega.String.decEq => pure (`OmegaInit.Prelude, "omega_string_dec_eq")
      | `Omega.String.hash => pure (`OmegaInit.Prelude, "omega_string_hash")
      | `Omega.String.Pos.Raw.get | `Omega.String.get => pure (`OmegaInit.Data.String.Basic, "omega_string_get_char")
      | `Omega.String.Pos.Raw.next | `Omega.String.next => pure (`OmegaInit.Data.String.Basic, "omega_string_next")
      | `Omega.String.Pos.Raw.prev | `Omega.String.prev => pure (`OmegaInit.Data.String.Basic, "omega_string_prev")
      | `Omega.String.Pos.Raw.atEnd | `Omega.String.atEnd => pure (`OmegaInit.Data.String.Basic, "omega_string_at_end")
      | `Omega.String.Pos.Raw.isValid => pure (`OmegaInit.Data.String.Basic, "omega_string_valid_pos")
      | `Omega.ByteArray.validateUTF8 => pure (`OmegaInit.Data.String.Basic, "omega_bytes_valid_utf8")
      | `Omega.String.push => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_push")
      | `Omega.String.Internal.length => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_length")
      | `Omega.String.Internal.isEmpty => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_is_empty")
      | `Omega.String.Internal.foldl => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_foldl")
      | `Omega.String.Internal.append => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_append")
      | `Omega.String.Internal.extract => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_extract")
      | `Omega.String.mk => pure (`OmegaInit.Data.String.Bootstrap, "omega_string_of_list")
      | `Omega.String.append => pure (`OmegaInit.Data.String.Defs, "omega_string_append")
      | `Omega.String.markLinear => pure (`OmegaInit.Data.String.Defs, "omega_string_mark")
      | `Omega.String.propagateMark => pure (`OmegaInit.Data.String.Defs, "omega_string_propagate")
      | `Omega.ByteArray.mk => pure (`OmegaInit.Prelude, "omega_byte_array_mk")
      | `Omega.ByteArray.emptyWithCapacity => pure (`OmegaInit.Prelude, "omega_byte_array_empty")
      | `Omega.ByteArray.push => pure (`OmegaInit.Prelude, "omega_byte_array_push")
      | `Omega.String.ofByteArray => pure (`OmegaInit.Prelude, "omega_string_of_bytes")
      | `Omega.String.toUTF8 => pure (`OmegaInit.Data.String.Defs, "omega_string_utf8")
      | `Omega.String.data => pure (`OmegaInit.Data.String.Basic, "omega_string_data")
      | `Omega.String.decidableLT => pure (`OmegaInit.Data.String.Basic, "omega_string_dec_lt")
      | `Omega.String.utf8ByteSize => pure (`OmegaInit.Prelude, "omega_string_byte_size")
      | `Omega.String.toList => pure (`OmegaInit.Data.String.Basic, "omega_string_to_list")
      | `Omega.String.ofList => pure (`OmegaInit.Prelude, "omega_string_of_list")
      | _ => do
        if let some (moduleName, symbol, arity) := OmegaChecks.InitCompiler.RootNames.borrowedNatExtern? (InitKernelPort.originalName n) then
          let args := Array.replicate arity (IR.IRType.tobject, true)
          InitPort.NativeState.checkNativeNat full
          InitPort.NativeState.verify full n args .tobject symbol
          if let some ref := reference? then
            InitPort.NativeState.verify ref (InitKernelPort.originalName n) args .tobject symbol
          pure (moduleName, symbol)
        else if let some op := InitPort.NativeState.formatStringOps.find? (fun op => n == InitKernelPort.portName op.name) then
          let some ref := reference? | throw <| IO.userError s!"missing pinned formatter primitive {n}"
          InitPort.NativeState.checkStrictString full
          InitPort.NativeState.checkErasedField full `Omega.Char
          InitPort.NativeState.checkErasedField full `Omega.String.Pos.Raw
          InitPort.NativeState.verify ref op.name op.args op.result op.pinned
          InitPort.NativeState.verify full n (op.args.map fun (_, borrow) => (.tobject, borrow)) op.strictResult op.symbol
          pure (`OmegaInit.Data.String.Bootstrap, op.symbol)
        else if n == InitKernelPort.portName InitPort.RandomState.support then
          pure (`OmegaInit.Data.Random, "omega_std_gen_ref")
        else if n == InitKernelPort.portName InitPort.ReferenceModify.support then
          pure (`OmegaInit.System.ST, "omega_st_ref_read_for_modify")
        else if n == InitKernelPort.portName InitPort.StateRunner.support then
          pure (`OmegaInit.Control.StateRef, "omega_state_ref_read_with_initial")
        else if let some op := InitPort.BufferReference.operations.find? (fun op => n == InitPort.BufferReference.strictName op) then
          pure (`OmegaInit.System.IO, "omega_buffer_" ++ op.getString!)
        else
          let original := InitKernelPort.originalName n
          let some ref := reference? | throw <| IO.userError s!"unverified native symbol for {owner}/{n}"
          unless n == InitKernelPort.portName original && ref.getModuleIdxFor? original == ref.getModuleIdx? (counterpart owner) &&
              InitPort.WordNative.supported ref owner original (InitPort.FloatArrayNative.boxed full) do
            throw <| IO.userError s!"unverified native symbol for {owner}/{n}"
          InitPort.NativeState.checkNativeNat full
          discard <| InitPort.WordNative.wrapper ref full n
          let some (.extern _ _ _ ⟨[.standard `all symbol]⟩) := IR.findEnvDecl full n
            | throw <| IO.userError s!"missing checked native entry for {owner}/{n}"
          pure (owner, symbol)
    unless owner == expectedOwner && env.getModuleIdxFor? n == some idx &&
        data == ⟨[.standard `all symbol]⟩ do throw <| IO.userError s!"invalid native state entry {owner}/{n}"
  for (n, implementation) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
    if n == `Omega.Nat.modCore then
      unless owner == `OmegaInit.Prelude && implementation == `Nat.mod &&
          full.getModuleIdxFor? n == some idx && full.getModuleIdxFor? implementation == some idx do
        throw <| IO.userError "invalid modulo implementation"
      InitPort.NativeState.checkNativeNat full
      InitPort.NativeState.verify full implementation #[(.tobject, true), (.tobject, true)] .tobject "lean_nat_mod"
      continue
    if n == `Omega.Nat.modCore.go then
      let some pinned := reference? | throw <| IO.userError "missing pinned modulo definition"
      let some (.defnInfo impl) := full.find? implementation | throw <| IO.userError "missing modulo implementation"
      unless owner == `OmegaInit.Prelude && env.getModuleIdxFor? n == some idx &&
          implementation == mkPrivateNameCore owner `Omega.Nat.modCoreGoImpl &&
          full.getModuleIdxFor? implementation == full.getModuleIdx? owner &&
          InitKernelPort.exactDefinition pinned env.toKernelEnv `Nat.modCore.go &&
          impl.value.getNumHeadLambdas == 5 &&
          impl.value.getLambdaBody == mkApp2 (mkConst `Nat.mod) (mkBVar 1) (mkBVar 4) do
        throw <| IO.userError "invalid modulo implementation for the pinned recurrence"
      InitPort.NativeState.checkNativeNat full
      InitPort.NativeState.verify full `Nat.mod #[(.tobject, true), (.tobject, true)] .tobject "lean_nat_mod"
      continue
    let original := InitKernelPort.originalName n
    let expected := if original == `TypeName.typeName then some (mkPrivateNameCore `Init.Dynamic `TypeName.typeNameImpl)
      else if InitPort.DynamicValue.operations.contains original then some (InitPort.DynamicValue.implementation original)
      else none
    unless owner == `OmegaInit.Dynamic && (expected.map InitKernelPort.portName) == some implementation &&
        env.getModuleIdxFor? n == some idx && env.getModuleIdxFor? implementation == some idx do
      throw <| IO.userError s!"unmatched native implementation {n} → {implementation} in {owner}"
  for entry in reducibilityExtraExt.ext.getModuleEntries env idx do
    let (name, _) := match entry with
      | .global value | .scoped _ value => value
    throw <| IO.userError s!"unverified public reducibility override for {name} in {owner}"
  if owner == `OmegaInit.Hints then
    let some pinned := reference? | throw <| IO.userError "missing pinned unification hint"
    let some src := pinned.getModuleIdx? `Init.Hints | throw <| IO.userError "missing Init.Hints"
    let ext := Meta.unificationHintExtension.ext
    for level in #[OLeanLevel.exported, .server, .private] do
      let #[.global expected] := ext.getModuleEntries pinned src (level := level)
        | throw <| IO.userError "expected one pinned unification hint"
      let #[.global actual] := ext.getModuleEntries full idx (level := level)
        | throw <| IO.userError "expected one strict unification hint"
      unless actual.keys == expected.keys && actual.val == InitKernelPort.portName expected.val &&
          env.getModuleIdxFor? actual.val == some idx &&
          InitKernelPort.exactDefinition pinned full.toKernelEnv expected.val do
        throw <| IO.userError "incorrect negation unification hint"
  let hasRawSyntax := owner == `OmegaInit.Notation
  if hasRawSyntax then
    let some ref := reference? | throw <| IO.userError "missing pinned notation"
    let some src := ref.getModuleIdx? `Init.Notation | throw <| IO.userError "missing notation owner"
    let parser := Parser.parserExtension.ext
    for level in #[OLeanLevel.exported, .server, .private] do
      let expected := (parser.getModuleEntries ref src (level := level)).filterMap fun
        | .global (.category `rawStx name beh) => some (InitKernelPort.portName name, beh)
        | _ => none
      let installed := parser.getModuleEntries env idx (level := level)
      unless expected.size == 1 && installed.size == 1 && (installed.zip expected).all (fun
          | (.global (.category `rawStx n b), (name, beh)) => n == name && b == beh
          | _ => false) do throw <| IO.userError "incorrect raw syntax category"
  let hasBinderSyntax := InitCompiler.RootNames.pinnedGrammarModule owner
  if hasBinderSyntax then checkPinnedGrammar env owner idx
  let hasPermSyntax := #[`OmegaInit.Data.Array.Perm, `OmegaInit.Data.Vector.Perm].contains owner
  if hasPermSyntax then checkPermNotation env full owner idx
  let hasRangeSyntax := InitCompiler.RootNames.rangeGrammarModule owner
  if hasRangeSyntax then checkRangeSyntax env owner idx
  let rule := InitCompiler.AutoParam.polymorphicRangeMacros.find? (·.1 == owner)
  let polymorphicRange := rule.isSome
  if let some (_, pinned, action) := rule then checkPolymorphicRangeSyntax env full idx (counterpart owner) pinned action
  let hasTerminationTactics := #[`OmegaInit.WFTactics, `OmegaInit.Data.Array.Mem].contains owner
  if hasTerminationTactics then checkTerminationSyntax env full owner idx
  let hasIndexTactic := owner == `OmegaInit.Tactics
  if hasIndexTactic then
    let upstream ← importModules #[{module := `Init.Tactics}] {}
    let orig := (upstream.getModuleIdx? `Init.Tactics).get!
    for level in #[OLeanLevel.exported, .server, .private] do
      checkGrammarEntries env upstream idx orig `Init.Tactics level
      let macs := Elab.macroAttribute.ext.ext
      let selected := fun (entries : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) =>
        entries.map fun
          | .global v => (Name.anonymous, v.key, v.declName)
          | .scoped scope v => (scope, v.key, v.declName)
      let original := selected (macs.getModuleEntries upstream orig (level := level))
      let installed := selected (macs.getModuleEntries env idx (level := level))
      unless installed == original && installed.all (fun (scope, _, _) => scope.isAnonymous) &&
          installed.map Prod.snd == InitCompiler.AutoParam.tacticMacros do
        throw <| IO.userError "incorrect pinned tactic macro registrations"
  let extensions := #[
    ("parser", (Parser.parserExtension.ext.getModuleEntries env idx).size),
    ("macro", (Elab.macroAttribute.ext.ext.getModuleEntries env idx).size),
    ("term elaborator", (Elab.Term.termElabAttribute.ext.ext.getModuleEntries env idx).size)]
  let grindPrinterCount := match owner with
    | `OmegaInit.Grind.Util => 6
    | `OmegaInit.Grind.Ring.Envelope => 1
    | _ => 0
  if grindPrinterCount > 0 then
    let some pinned := reference? | throw <| IO.userError s!"missing pinned Grind printers for {owner}"
    let some orig := pinned.getModuleIdx? (counterpart owner) | throw <| IO.userError s!"missing pinned owner for {owner}"
    let printers := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext
    for level in #[OLeanLevel.exported, .server, .private] do
      let pairs (es : Array (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)) :=
        es.filterMap fun | .global e => some (e.key, e.declName) | _ => none
      let expected := pairs (printers.getModuleEntries pinned orig (level := level))
      let actual := printers.getModuleEntries env idx (level := level)
      unless expected.size == grindPrinterCount && actual.size == expected.size &&
          pairs actual == expected.map (fun (key, action) => (InitKernelPort.portName key, action)) do
        throw <| IO.userError s!"incorrect printer scope, order, key or implementation in {owner}"
  let literalSyntax := #[`OmegaInit.Data.BitVec.Basic, `OmegaInit.Data.ToString.Macro, `OmegaInit.Data.Format.Macro].contains owner
  if literalSyntax then
    let some ref := reference? | throw <| IO.userError s!"missing pinned literal registrations in {owner}"
    checkLiteralNotation env ref owner idx
  for (kind, count) in extensions do
    if count != 0 && !(hasRawSyntax && kind == "parser") && !(polymorphicRange && kind == "macro") && !((hasIndexTactic || hasTerminationTactics) && (kind == "parser" || kind == "macro")) && !((hasRangeSyntax || hasPermSyntax || hasBinderSyntax || literalSyntax) && (kind == "parser" || kind == "macro")) then
      throw <| IO.userError s!"no elaboration correspondence for public {kind} entries in {owner}"
  if hasRangeSyntax then
    let some ref := reference? | throw <| IO.userError "missing pinned notation module"
    let some orig := ref.getModuleIdx? (counterpart owner)
      | throw <| IO.userError "missing pinned notation module index"
    let rules := if owner == `OmegaInit.Data.Array.Subarray then InitCompiler.AutoParam.sliceNotations
      else InitCompiler.AutoParam.rangeNotations
    let names := rules.map fun r => InitKernelPort.originalName r.1
    let source := metaExt.getModuleEntries ref orig
    let some home := full.getModuleIdx? owner | throw <| IO.userError s!"missing strict notation module {owner}"
    let expected := (source.map InitKernelPort.portName).filter fun n => full.getModuleIdxFor? n == some home
    let actual := metaExt.getModuleEntries env idx
    unless expected.qsort Name.quickLt == actual.qsort Name.quickLt do
      throw <| IO.userError s!"incorrect pinned public notation metadata for {owner}"
    for name in names do
      let target := InitKernelPort.portName name
      unless source.contains name && ref.getModuleIdxFor? name == some orig &&
          env.getModuleIdxFor? target == some idx && InitKernelPort.exactDefinition ref full.toKernelEnv name &&
          (IR.findEnvDecl ref name).isSome && (IR.findEnvDecl env target).isSome do
        throw <| IO.userError s!"incorrect range syntax descriptor {target}"
  for (ext, entries) in env.header.moduleData[idx]!.entries do
    if owner == `OmegaInit.Hints && ext == Meta.unificationHintExtension.ext.name then continue
    if InitCompiler.GrindHom.isModule owner && InitCompiler.GrindHom.extension ext then continue
    if hasPermSyntax && ext == Meta.Rfl.reflExt.ext.name then continue
    if #[`OmegaInit.Data.List.Notation, `OmegaInit.Data.Array.Basic, `OmegaInit.GetElem, `OmegaInit.Control.Basic].contains owner &&
        #[Parser.Term.Doc.recommendedSpellingExt.name, Parser.Term.Doc.recommendedSpellingByNameExt.name].contains ext then continue
    if owner == `OmegaInit.Grind.Tactics && ext == Meta.Grind.symbolPrioExt.ext.name then continue
    if grindPrinterCount > 0 && ext == PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.name then continue
    if owner == `OmegaInit.Control.Basic && ext == PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.name then continue
    if owner == `OmegaInit.Try && #[Parser.Tactic.Doc.tacticAlternativeExt.name,
        PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.name].contains ext then continue
    if hasRawSyntax && ext == Parser.parserExtension.ext.name then continue
    if (hasIndexTactic || hasTerminationTactics) &&
        #[Parser.parserExtension.ext.name, Elab.macroAttribute.ext.ext.name].contains ext then continue
    if polymorphicRange && ext == Elab.macroAttribute.ext.ext.name then continue
    if (hasRangeSyntax || hasBinderSyntax || literalSyntax) && #[Parser.parserExtension.ext.name, Elab.macroAttribute.ext.ext.name].contains ext then continue
    if (hasPermSyntax || owner == `OmegaInit.Data.BitVec.Basic) && #[Parser.parserExtension.ext.name, Elab.macroAttribute.ext.ext.name,
        PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext.name].contains ext then continue
    if [`OmegaInit.Data.Slice.Operations, `OmegaInit.Data.String.Iter.Intercalate].contains owner &&
        ext == Compiler.nospecializeAttr.ext.name then
      let helpers := if owner == `OmegaInit.Data.String.Iter.Intercalate then
        #[`Omega.Std.Iter._finiteJoinString, `Omega.Std.Iter._finiteIntercalateString]
      else #[`Omega.Std.Slice._finiteToArray, `Omega.Std.Slice._finiteToList,
        `Omega.Std.Slice._finiteToListRev]
      let expected := helpers.filter env.contains
      let actual := Compiler.nospecializeAttr.ext.getModuleEntries env idx
      unless actual.qsort Name.quickLt == expected.qsort Name.quickLt &&
          expected.all (fun n => env.getModuleIdxFor? n == some idx) do
        throw <| IO.userError s!"incorrect specialization exclusions for finite collectors in {owner}"
      continue
    if #[`OmegaInit.Dynamic, `OmegaInit.System.ST].contains owner && ext == Compiler.nospecializeAttr.ext.name then
      let some ref := reference? | throw <| IO.userError s!"missing reference for {owner}"
      let some source := ref.getModuleIdx? (counterpart owner) | throw <| IO.userError s!"missing metadata for {owner}"
      let actual := Compiler.nospecializeAttr.ext.getModuleEntries env idx
      let expected := (Compiler.nospecializeAttr.ext.getModuleEntries ref source).map InitKernelPort.portName
      unless actual.qsort Name.quickLt == expected.qsort Name.quickLt do
        throw <| IO.userError s!"incorrect specialization exclusions for {owner}"
      continue
    if ext == metaExt.name && !entries.isEmpty then
      if #[`OmegaInit.Data.Array.QSort.Basic, `OmegaInit.Data.Array.Sort.Basic].contains owner then
        let ref ← importModules #[{module := counterpart owner, importAll := true}] {} (level := .private)
        let src := (ref.getModuleIdx? (counterpart owner)).get!
        for level in #[OLeanLevel.exported, .server, .private] do
          let expected := (metaExt.getModuleEntries ref src (level := level)).map InitKernelPort.portName
          let actual := metaExt.getModuleEntries full (full.getModuleIdx? owner).get! (level := level)
          unless expected.qsort Name.quickLt == actual.qsort Name.quickLt do
            throw <| IO.userError s!"incorrect sorting default tactic registrations in {owner} at {repr level}"
        continue
      if #[`OmegaInit.Notation, `OmegaInit.Core, `OmegaInit.System.IO, `OmegaInit.Internal.Order.Basic,
          `OmegaInit.Grind.Util, `OmegaInit.Grind.Ring.Envelope].contains owner || hasBinderSyntax then
        let ref ← importModules #[{module := counterpart owner, importAll := true}] {} (level := .private)
        let some src := ref.getModuleIdx? (counterpart owner) | throw <| IO.userError "missing notation owner"
        let pinned := (metaExt.getModuleEntries ref src).map InitKernelPort.portName
        let some home := full.getModuleIdx? owner | throw <| IO.userError s!"missing private owner {owner}"
        let expected := pinned.filter fun n => full.getModuleIdxFor? n == some home
        let parserRoots := (metaExt.getModuleEntries ref src).filter
          (fun n => InitCompiler.AutoParam.parserModule n == some owner)
        let expected := expected ++ parserRoots
        let actual := metaExt.getModuleEntries env idx
        unless expected.qsort Name.quickLt == actual.qsort Name.quickLt do
          throw <| IO.userError s!"incorrect pinned meta registrations for {owner}: missing {expected.filter (!actual.contains ·)}, extra {actual.filter (!expected.contains ·)}"
        continue
      if hasRangeSyntax || hasPermSyntax || hasBinderSyntax || literalSyntax || polymorphicRange || hasTerminationTactics || #[`OmegaInit.Grind.Injective, `OmegaInit.Data.BitVec.Basic].contains owner then continue
      let pinned ← importModules #[{module := `Init.Tactics, importAll := true}] {} (level := .private)
      let descriptors := InitCompiler.AutoParam.pinnedTacticDescriptors pinned env
      let tactics := InitCompiler.AutoParam.frontendRoots ++ descriptors.map InitKernelPort.portName
      for name in descriptors do
        unless isMarkedMeta pinned name && InitKernelPort.exactDefinition pinned full.toKernelEnv name do
          throw <| IO.userError s!"incorrect pinned tactic descriptor {name}"
      unless owner == `OmegaInit.Tactics && (metaExt.getModuleEntries env idx).qsort Name.quickLt == tactics.qsort Name.quickLt &&
          tactics.all (fun n => env.getModuleIdxFor? n == some idx) do
        throw <| IO.userError s!"unexpected public meta declarations in {owner}"
      continue
    if InitCompiler.IntToBitVec.isModule owner && InitCompiler.IntToBitVec.extension ext then continue
    if owner == `OmegaInit.MethodSpecsSimp &&
        #[methodSpecsSimpExtension.ext.name, defeqAttr.ext.name, backwardDefeqAttr.ext.name].contains ext then
      continue
    if owner == `OmegaInit.Data.Nat.Sqrt.Lemmas && ext == backwardDefeqAttr.ext.name then
      continue
    if (OmegaChecks.InitCompiler.RootNames.defeqTagModule owner || owner == `OmegaInit.Data.FloatArray.Basic) &&
        #[defeqAttr.ext.name, backwardDefeqAttr.ext.name].contains ext then
      continue
    if hasPinnedFunIndInfo owner && ext == Meta.funIndInfoExt.name then
      continue
    if owner == `OmegaInit.Data.Nat.ToString && ext == Meta.Grind.normExt.ext.name then continue
    if hasPinnedGrindPatterns owner &&
        ext == Meta.Grind.grindExt.ext.name then continue
    if #[`OmegaInit.Ext, `OmegaInit.Data.FloatArray.Basic, `OmegaInit.Data.BitVec.Bootstrap, `OmegaInit.Data.Fin.Lemmas, `OmegaInit.Data.Vector.Lemmas].contains owner && ext == Meta.Ext.extExtension.ext.name then continue
    if #[`OmegaInit.Grind.Cases, `OmegaInit.Ext, `OmegaInit.Grind.Ext].contains owner && ext == Meta.Grind.grindExt.ext.name then continue
    if owner == `OmegaInit.Data.List.Basic &&
        #[Meta.recExt.name, Elab.Structural.eqnInfoExt.name].contains ext then
      continue
    if owner == `OmegaInit.Data.Array.GetLit &&
        #[Meta.recExt.name, Elab.Structural.eqnInfoExt.name, backwardDefeqAttr.ext.name].contains ext then
      continue
    if owner == `OmegaInit.Data.Iterators.Combinators.ULift && ext == Meta.Tactic.Cbv.cbvOpaqueExt.ext.name then
      continue
    if owner == `OmegaInit.Control.Basic && ext == Elab.WF.wfPreprocessSimpExtension.ext.name then continue
    if owner == `OmegaInit.WFComputable && ext == Compiler.specializeAttr.ext.name then continue
    if #[`OmegaInit.Internal.Order.Basic, `OmegaInit.Internal.Order.Lemmas].contains owner &&
        ext == Meta.Monotonicity.monotoneExt.ext.name then continue
    if hasPinnedCompilerRule owner && ext == Compiler.CSimp.ext.ext.name then
      continue
    if hasPinnedUnbox owner && ext == IR.UnboxResult.unboxAttr.ext.name then
      continue
    if #[`OmegaInit.Data.Iterators.Combinators.Append, `OmegaInit.Data.Iterators.Combinators.Attach, `OmegaInit.Data.Iterators.Combinators.Take,
        `OmegaInit.Data.Iterators.Producers.Monadic.List, `OmegaInit.Data.Iterators.Producers.List].contains owner && ext == Meta.Tactic.Cbv.cbvOpaqueExt.ext.name then
      continue
    if owner == `OmegaInit.Data.Int.Gcd && ext == Meta.NormCast.normCastExt.up.ext.name then
      continue
    if hasPinnedDeprecations owner && ext == Linter.deprecatedAttr.ext.name then
      continue
    if (finitePatternFind owner || finitePatternSplit owner || #[`OmegaInit.Data.String.Lemmas.Pattern.Find.String,
        `OmegaInit.Data.String.Lemmas.Iterate, `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic,
        `OmegaInit.Data.Iterators.Lemmas.Producers.List, `OmegaInit.Data.String.Lemmas.Modify, `OmegaInit.Data.Array.MinMax,
        `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop, `OmegaInit.Data.Iterators.Lemmas.Consumers.Collect,
        `OmegaInit.Data.Iterators.Lemmas.Combinators.Take, `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift,
        `OmegaInit.Data.Iterators.Lemmas.Combinators.Attach, `OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap,
        `OmegaInit.Data.Iterators.Lemmas.Combinators.FlatMap].contains owner) &&
        ext == Meta.Tactic.Cbv.cbvEvalExt.ext.name then
      continue
    unless entries.isEmpty || supportedExtension ext do
      throw <| IO.userError s!"no elaboration correspondence for public environment extension {ext} in {owner}"

/-- Validate the metadata that ordinary field notation and structure literals consume. -/
private def checkStructures (port ref full pinned : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let rename := fun (n : Name) => Id.run do
    if let some lexical := privatePrefix? n then
      if (`_private.OmegaInit).isPrefixOf lexical then
        return lexical.replacePrefix `_private.OmegaInit `_private.Init ++
          (privateToUserName n).replacePrefix `Omega .anonymous
    return n.replacePrefix `Omega .anonymous
  let checkTags (kind : String) (entries : Environment → ModuleIdx → Array Name)
      (isTagged : Environment → Name → Bool) : IO Unit := do
    let names := entries port idx
    if names.isEmpty then return
    let some sourceIdx := ref.getModuleIdx? (counterpart owner)
      | throw <| IO.userError s!"missing {kind} owner {owner}"
    let originals := entries ref sourceIdx
    for name in names do
      let original := rename name
      let exported := port.getModuleIdxFor? name == some idx
      let upstreamExported := ref.getModuleIdxFor? original == some sourceIdx
      let tagged := isTagged port name
      unless exported == upstreamExported && tagged == isTagged ref original && originals.contains original do
        throw <| IO.userError s!"unmatched {kind} entry for {owner}/{name}"
      if isPrivateName name then
        let some portIdx := full.getModuleIdx? owner
          | throw <| IO.userError s!"missing private {kind} owner {owner}"
        let some pinnedIdx := pinned.getModuleIdx? (counterpart owner)
          | throw <| IO.userError s!"missing private {kind} reference {owner}"
        unless full.getModuleIdxFor? name == some portIdx && pinned.getModuleIdxFor? original == some pinnedIdx &&
            isTagged full name && isTagged pinned original do
          throw <| IO.userError s!"unmatched private {kind} entry for {owner}/{name}"
      else unless exported && tagged do
        throw <| IO.userError s!"hidden public {kind} entry for {owner}/{name}"
  checkTags "sparse cases" (fun env i => sparseCasesOnExt.getModuleEntries env i) isSparseCasesOn
  checkTags "completion blacklist" (fun env i => Meta.completionBlackListExt.getModuleEntries env i)
    (fun env n => Meta.completionBlackListExt.isTagged env n)
  for (name, info) in noConfusionExt.getModuleEntries port idx do
    let upstream := rename name
    let some sourceIdx := ref.getModuleIdx? (counterpart owner)
      | throw <| IO.userError s!"missing no-confusion owner {owner}"
    let some (_, original) := (noConfusionExt.getModuleEntries ref sourceIdx).find? (·.1 == upstream)
      | throw <| IO.userError s!"missing upstream no-confusion registration for {name}"
    let same := match info, original with
      | .regular a l r, .regular b x y => a == b && l == x && r == y
      | .perCtor a f, .perCtor b g => a == b && f == g
      | _, _ => false
    let visible := (noConfusionExt.find? port name).isSome
    unless same && visible == (noConfusionExt.find? ref upstream).isSome &&
        ((isPrivateName name && !visible) ||
          (port.getModuleIdxFor? name == some idx && ref.getModuleIdxFor? upstream == some sourceIdx)) do
      throw <| IO.userError s!"no-confusion metadata mismatch for {owner}/{name}"
  for s in structureExt.getModuleEntries port idx do
    let some (.inductInfo ind) := port.find? s.structName
      | throw <| IO.userError s!"registered structure {s.structName} is not an inductive type in {owner}"
    unless ind.ctors.length == 1 do
      throw <| IO.userError s!"registered structure {s.structName} must have one constructor in {owner}"
    let some target := getStructureInfo? ref (rename s.structName)
      | throw <| IO.userError s!"unknown public structure {s.structName} in {owner}"
    unless port.getModuleIdxFor? s.structName == some idx &&
        ref.getModuleIdxFor? target.structName == ref.getModuleIdx? (counterpart owner) &&
        s.fieldNames == target.fieldNames && s.fieldInfo.size == target.fieldInfo.size &&
        s.parentInfo.size == target.parentInfo.size do
      throw <| IO.userError s!"structure field order or owner mismatch for {s.structName}"
    for (f, g) in s.fieldInfo.zip target.fieldInfo do
      unless f.fieldName == g.fieldName && rename f.projFn == g.projFn &&
          f.subobject?.map rename == g.subobject? && f.binderInfo == g.binderInfo &&
          f.autoParam?.isNone && g.autoParam?.isNone do
        throw <| IO.userError s!"structure field mismatch for {s.structName}.{f.fieldName}"
    for (p, q) in s.parentInfo.zip target.parentInfo do
      unless rename p.structName == q.structName && p.subobject == q.subobject && rename p.projFn == q.projFn do
        throw <| IO.userError s!"structure parent mismatch for {s.structName}.{p.projFn}"
  for (name, info) in projectionFnInfoExt.getModuleEntries port idx do
    let some (.ctorInfo ctor) := port.find? info.ctorName
      | throw <| IO.userError s!"projection {name} has no constructor {info.ctorName} in {owner}"
    let some sourceIdx := ref.getModuleIdx? (counterpart owner)
      | throw <| IO.userError s!"missing projection owner {owner}"
    let some (_, target) := (projectionFnInfoExt.getModuleEntries ref sourceIdx).find? (·.1 == rename name)
      | throw <| IO.userError s!"unmatched projection {name} in {owner}"
    let visible := (port.getProjectionFnInfo? name).isSome
    unless visible == (ref.getProjectionFnInfo? (rename name)).isSome &&
        ((isPrivateName name && !visible) ||
          (port.getModuleIdxFor? name == some idx && ref.getModuleIdxFor? (rename name) == some sourceIdx)) &&
        info.i < ctor.numFields && info.numParams == ctor.numParams && rename info.ctorName == target.ctorName &&
        info.numParams == target.numParams && info.i == target.i && info.fromClass == target.fromClass do
      throw <| IO.userError s!"projection metadata mismatch for {name} in {owner}"

private abbrev ClassParameters := Array Nat × Array Nat

/-- Compare the coercion target, its argument position and its notation kind in the
module that registered the delaborator. Scoped entries retain their namespace. -/
private def checkCoeFunctions (strict reference : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let ext := Meta.coeExt.ext
  let some upstream := reference.getModuleIdx? (counterpart owner)
    | throw <| IO.userError s!"missing coercion registration owner for {owner}"
  let fields := fun (rename : Name → Name) (entry : ScopedEnvExtension.Entry (Name × Meta.CoeFnInfo)) =>
    let (scope, n, info) := match entry with
      | .global (n, info) => (none, n, info)
      | .scoped scope (n, info) => (some (rename scope), n, info)
    (rename n, scope, info.numArgs, info.coercee, info.type)
  let expected := ((ext.getModuleEntries reference upstream).map (fields InitKernelPort.portName)).filter
    (fun entry => strict.contains entry.1)
  let actual := (ext.getModuleEntries strict idx).map (fields id)
  unless actual == expected do
    throw <| IO.userError s!"coe registrations differ from {counterpart owner} in {owner}: expected {repr expected}, found {repr actual}"

/-- Strict string literals are constructed from their character lists. Compare the complete
instance discrimination path, including every scalar and the final nil. -/
private def strictStringKey (k : Meta.InstanceKey) : Array Meta.InstanceKey := Id.run do
  let .lit (.strVal value) := k | return #[k]
  let mut out := #[.const `String.ofList 1]
  for c in value.toList do
    out := out ++ #[.const `List.cons 3, .const `Char 0, .const `Char.ofNat 1, .lit (.natVal c.toNat)]
  return out ++ #[.const `List.nil 1, .const `Char 0]

private def checkInstances (env reference : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let installed := Meta.instanceExtension.ext.getModuleEntries env idx
  let defaults := Meta.defaultInstanceExtension.getModuleEntries env idx
  if installed.isEmpty && defaults.isEmpty then return
  let rename := fun (n : Name) => n.replacePrefix `Omega .anonymous
  let key := fun (k : Meta.DiscrTree.Key) => match k with
    | .const n a => .const (rename n) a
    | .proj n i a => .proj (rename n) i a
    | k => k
  let load := fun (e : ScopedEnvExtension.Entry Meta.InstanceEntry) => match e with
    | .global v => (none, v)
    | .scoped ns v => (some ns, v)
  let some upstream := reference.getModuleIdx? (counterpart owner)
    | throw <| IO.userError s!"missing official owner for instances in {owner}"
  let pinnedDefaults := Meta.defaultInstanceExtension.getModuleEntries reference upstream
  let mut remaining := pinnedDefaults.toList
  for d in defaults do
    remaining := remaining.dropWhile fun p =>
      InitKernelPort.portName p.className != d.className ||
      InitKernelPort.portName p.instanceName != d.instanceName || p.priority != d.priority
    let _ :: rest := remaining
      | throw <| IO.userError s!"unmatched default instance {d.instanceName} for {d.className} in {owner}"
    let registeredClass := (env.getModuleIdxFor? d.className).any fun classOwner =>
      (classExtension.getModuleEntries env classOwner).any (·.name == d.className)
    unless env.contains d.instanceName && registeredClass do
      throw <| IO.userError s!"unavailable default instance {d.instanceName} for {d.className} in {owner}"
    remaining := rest
  let actual := (Meta.instanceExtension.ext.getModuleEntries reference upstream).map load
  let mut last := 0
  for e in installed do
    let (scope, v) := load e
    let some name := v.globalName? | throw <| IO.userError s!"unnamed public instance in {owner}"
    let .const n us := v.val | throw <| IO.userError s!"invalid public instance term in {owner}"
    if let some rule := OmegaChecks.InitPort.LawfulLoop.finiteInstances.find? (fun rule =>
        counterpart owner == rule.owner && name == InitKernelPort.portName rule.helper) then
      let some strict := env.find? name | throw <| IO.userError s!"missing finite iterator instance {name}"
      let finiteArg := strict.type.getForallArity - 1
      let sameCandidate := actual.any fun (s, t) =>
        s.isNone && t.val.equal (.const rule.trigger us) &&
        t.keys == v.keys.map key && t.synthOrder.push finiteArg == v.synthOrder &&
        t.attrKind == v.attrKind && v.priority < t.priority
      unless name == n && scope.isNone && v.priority == 100 && sameCandidate do
        throw <| IO.userError s!"invalid finite iterator instance registration in {owner}"
      continue
    unless name == n && (name.getRoot == `Omega || OmegaChecks.InitCompiler.RootNames.isPrimitive owner name) && env.contains name && reference.contains (rename name) do
      throw <| IO.userError s!"no elaboration correspondence for public instance {name} in {owner}"
    -- Preserve the relative order of registered candidates, including priority ties.
    let mut found := false
    while last < actual.size && !found do
      let (targetScope, target) := actual[last]!
      last := last + 1
      let keys := target.keys.flatMap strictStringKey
      found := targetScope == scope.map rename && target.globalName? == some (rename name) &&
        target.val.equal (.const (rename name) us) && target.priority == v.priority &&
        keys == v.keys.map key && target.synthOrder == v.synthOrder && target.attrKind == v.attrKind
    unless found do throw <| IO.userError s!"unmatched public instance registration for {name} in {owner}"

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

def checkReflexiveTheorem (strict : Environment) (name : Name) : IO Unit := do
  let some info := strict.find? name | throw <| IO.userError s!"missing theorem {name}"
  let proof : MetaM Expr := Meta.forallTelescope info.type fun xs conclusion => do
    let reduced ← Meta.withTransparency .all (Meta.whnf conclusion)
    let some (_, lhs, _) := reduced.eq? | throwError "expected an equality in {name}"
    Meta.mkLambdaFVars xs (← Meta.mkEqRefl lhs)
  let term ← proof.run'.toIO' {fileName := "<reflexivity>", fileMap := default} {env := strict}
  let .ok inferred := Kernel.check strict {} term | throw <| IO.userError s!"invalid reflexivity for {name}"
  unless Kernel.isDefEqGuarded strict {} inferred info.type do
    throw <| IO.userError s!"theorem {name} no longer holds by reflexivity"

/-- Compare the exported tactic tables in order, omitting only the extensionality axioms. -/
private def checkExt (strict pinned : Environment) (idx officialIdx : ModuleIdx) (includeGrind := true) : IO Unit := do
  let ext := Meta.Ext.extExtension.ext
  let source := (ext.getModuleEntries pinned officialIdx).filter fun
    | .global t => ![`funext, `propext].contains t.declName
    | _ => true
  let actual := ext.getModuleEntries strict idx
  unless actual.size == source.size do throw <| IO.userError "ext theorem count differs"
  for (a, b) in actual.zip source do
    let .global t := a | throw <| IO.userError "expected a global ext theorem"
    let .global u := b | throw <| IO.userError "expected a pinned global ext theorem"
    unless t == {u with declName := InitKernelPort.portName u.declName, keys := u.keys.map portKey} do
      throw <| IO.userError s!"ext rule differs for {u.declName}"
  unless includeGrind do return
  let grind := Meta.Grind.grindExt.ext
  let source := (grind.getModuleEntries pinned officialIdx).filter fun
    | .global (.ext n) => n != `funext
    | _ => true
  let actual := grind.getModuleEntries strict idx
  unless actual.size == source.size do throw <| IO.userError "grind ext rule count differs"
  for (a, b) in actual.zip source do
    let .global (.ext n) := a | throw <| IO.userError "expected a global grind ext rule"
    let .global (.ext m) := b | throw <| IO.userError "expected a pinned global grind ext rule"
    unless n == InitKernelPort.portName m do throw <| IO.userError s!"grind ext rule differs for {m}"

/-- Check the exported equation at its translated type in the pinned public kernel. -/
private def checkRewriteEquationType (strict pinned : Environment) (name : Name) : IO Unit := do
  let original := InitKernelPort.originalName name
  let some a := strict.find? name | throw <| IO.userError s!"missing rewrite theorem {name}"
  let some b := pinned.find? original | throw <| IO.userError s!"missing pinned theorem {original}"
  let owner := strict.header.moduleNames[(strict.getModuleIdxFor? name).get!]!
  let splitOwner := counterpart owner
  let checkType (model : Environment) (rename : Name → Name) : IO Unit := do
    let ty := InitKernelPort.translate rename a.type
    unless a.levelParams == b.levelParams && (Kernel.check model {} ty).isOk &&
        Kernel.isDefEqGuarded model {} ty b.type do
      throw <| IO.userError s!"rewrite equation differs from {original}"
  if (finitePatternSplit owner || splitOwner == `Init.Data.String.Lemmas.Pattern.Split.Basic) &&
      pinned.contains `String.Slice.Pattern.Model.split then
    unsafe withImportModules #[{module := `OmegaChecks.InitPort.CharacterSplit},
        {module := `OmegaChecks.InitPort.SearcherSplit}, {module := splitOwner}] {} fun model =>
      checkType model fun n =>
        let official := InitKernelPort.originalName n
        match InitPort.PatternMatch.rules.find? (fun r => r.original == `String.Slice.Pattern.Model.split && r.helper == official) with
        | some rule => rule.reference
        | none => official
  else if finitePatternFind owner then
    let originalOwner := pinned.header.moduleNames[(pinned.getModuleIdxFor? original).get!]!
    unsafe withImportModules #[{module := `OmegaChecks.InitPort.LawfulLoop}, {module := originalOwner}] {} fun model =>
      checkType model fun n =>
        let official := InitKernelPort.originalName n
        match InitPort.LawfulLoop.finiteInstances.find? (fun r => r.helper == official) with
        | some rule => rule.reference
        | none => official
  else
    checkType pinned InitKernelPort.originalName

private def finiteCollectorHead? (head : Name) : Option Name := do
  guard <| [`Std.Iter, `Std.IterM].contains head.getPrefix &&
    [`toList, `toListRev, `toArray].contains (Name.mkSimple head.getString!)
  return InitKernelPort.portName (head.getPrefix ++ `Total ++ Name.mkSimple head.getString!)

/-- Cbv uses class information when compiling the matcher's argument masks. -/
private def withImportedClasses (env : Environment) : Environment :=
  let entries := Array.ofFn fun (i : Fin env.header.modules.size) => classExtension.getModuleEntries env i.val
  classExtension.setState env (mkStateFromImportedEntries ClassState.addEntry {} entries).switch

/-- The built-in equality on symbolic theorems compares only their proof expression. -/
private def sameCbvRule (a b : Meta.Tactic.Cbv.CbvEvalEntry) : Bool :=
  let args := fun (i : Meta.Sym.ProofInstInfo) => i.argsInfo.map fun v => (v.isProof, v.isInstance)
  let masks := fun (p : Meta.Sym.Pattern) => p.fnInfos.toList.map fun (n, i) => (n, args i)
  let p := a.thm.pattern
  let q := b.thm.pattern
  a == b && a.thm.rhs.equal b.thm.rhs && a.thm.rhsVarMask == b.thm.rhsVarMask &&
    a.thm.perm == b.thm.perm && p.levelParams == q.levelParams && p.varTypes == q.varTypes &&
    p.pattern.equal q.pattern && p.checkTypeMask? == q.checkTypeMask? &&
    p.varInfos?.map args == q.varInfos?.map args && masks p == masks q

private def checkCbvRules (strict pinned : Environment) (idx officialIdx : ModuleIdx)
    (expectedHead : Name → Name → Option Name) (omitted : List Name := []) : IO Unit := do
  let ext := Meta.Tactic.Cbv.cbvEvalExt.ext
  let actual := ext.getModuleEntries strict idx
  let expected := (ext.getModuleEntries pinned officialIdx).filter fun
    | .global r => !omitted.contains r.origin || strict.contains (InitKernelPort.portName r.origin)
    | _ => true
  unless actual.size == expected.size do throw <| IO.userError "cbv rule count differs"
  for (a, b) in actual.zip expected do
    let .global entry := a | throw <| IO.userError "expected a global strict cbv rule"
    let .global source := b | throw <| IO.userError "expected a global pinned cbv rule"
    let some head := expectedHead source.origin source.appFn | throw <| IO.userError s!"unexpected cbv head {source.appFn}"
    let name := InitKernelPort.portName source.origin
    let compile (env : Environment) (decl : Name) :=
      (Meta.Tactic.Cbv.mkCbvTheoremFromConst decl).run'.toIO'
        {fileName := "<cbv rule>", fileMap := default} {env := withImportedClasses env}
    unless entry.origin == name && entry.appFn == head &&
        sameCbvRule entry (← compile strict name) && sameCbvRule source (← compile pinned source.origin) do
      throw <| IO.userError s!"cbv registration differs for {name}"
    checkRewriteEquationType strict pinned name

/-- Check each evaluation rule, including its selected direction and generated proof. -/
private def checkOrientedCbv (strict pinned : Environment) (idx officialIdx : ModuleIdx)
    (origins : Array Name) (forward : Array Name := #[]) (finite := false) : IO Unit := do
  let ext := Meta.Tactic.Cbv.cbvEvalExt.ext
  let expected := (ext.getModuleEntries pinned officialIdx).filter fun
    | .global entry => origins.contains entry.origin
    | _ => false
  let actual := ext.getModuleEntries strict idx
  unless expected.size == origins.size && actual.size == expected.size do throw <| IO.userError "incorrect reverse cbv rule count"
  for a in actual, b in expected do
    let .global x := a | throw <| IO.userError "expected global array cbv rule"
    let .global y := b | throw <| IO.userError "expected global pinned array cbv rule"
    let some inv := y.thm.declName | throw <| IO.userError "missing pinned inverse cbv theorem"
    let target := InitKernelPort.portName inv
    let recompile (env : Environment) (n : Name) :=
      (Meta.Sym.Simp.mkTheoremFromDecl n).run'.toIO'
        {fileName := "<reverse cbv>", fileMap := default} {env := withImportedClasses env}
    let head := if finite then (finiteCollectorHead? y.appFn).getD (InitKernelPort.portName y.appFn) else InitKernelPort.portName y.appFn
    let evaluator := if forward.contains y.origin then y.origin else y.origin ++ `_cbv_eval_1
    unless x.origin == InitKernelPort.portName y.origin && x.appFn == head &&
        inv == evaluator && x.thm.declName == some target &&
        strict.getModuleIdxFor? target == some idx && pinned.getModuleIdxFor? inv == some officialIdx &&
        sameCbvRule x {x with thm := ← recompile strict target} &&
        sameCbvRule y {y with thm := ← recompile pinned inv} do
      throw <| IO.userError s!"incorrect reverse cbv rule for {y.origin}"

/-- Compare the stored rewrite, including its owner, indexing, orientation and proof. -/
private def checkSimpTheorem (strict pinned : Environment) (idx officialIdx : ModuleIdx)
    (a b : Meta.SimpTheorem) : IO Unit := do
  -- Strict string literals are built from lists of characters.
  let mut expectedKeys := b.keys.flatMap fun
    | .lit (.strVal "") => #[.const `Omega.String.ofList 1, .const `Omega.List.nil 1, .const `Omega.Char 0]
    | key => #[portKey key]
  let .decl n post inv := b.origin | throw <| IO.userError "expected a pinned simp theorem"
  let .decl name actualPost actualInv := a.origin | throw <| IO.userError "expected a simp theorem"
  let ported := InitKernelPort.portName n
  if strict.header.moduleNames[idx]! == `OmegaInit.Data.String.Lemmas.Iter then
    let some (op, helper, arity) := InitInventory.FiniteStringFolds.specialization? n
      | throw <| IO.userError s!"unexpected string iterator rewrite {n}"
    unless b.keys[0]? == some (.const op arity) do
      throw <| IO.userError s!"invalid pinned string iterator rewrite index {n}"
    expectedKeys := (expectedKeys.set! 0 (.const (InitKernelPort.portName helper) (arity + 1))).push .star
  if strict.header.moduleNames[idx]! == `OmegaInit.Data.String.Lemmas.Iterate &&
      b.keys[0]? == some (.const `Std.Iter.toList 4) then
    checkRewriteEquationType strict pinned name
    let suffix := n.getString!
    unless suffix.startsWith "toList_" do throw <| IO.userError s!"unexpected string collector lemma {n}"
    let producer := InitKernelPort.portName (n.getPrefix ++ Name.mkSimple (suffix.drop 7).toString)
    let some it := expectedKeys.findIdx? (fun | .const head _ => head == producer | _ => false)
      | throw <| IO.userError s!"missing string iterator in the pinned index for {n}"
    unless it > 1 && expectedKeys[it - 1]? == some .star do
      throw <| IO.userError s!"missing iterator instance slot in the pinned index for {n}"
    -- Total.mk carries the state type, output type and original iterator.
    -- The collector keeps its Iterator instance and adds one Finite instance.
    expectedKeys := #[.const (InitKernelPort.portName `Std.Iter.Total.toList) 5] ++ expectedKeys.extract 1 it ++
      #[.star, .const (InitKernelPort.portName `Std.Iter.Total.mk) 3] ++ expectedKeys.extract 1 (it - 1) ++
      expectedKeys.extract it expectedKeys.size
  if strict.header.moduleNames[idx]! == `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic then
    checkRewriteEquationType strict pinned name
    if n == `String.Slice.Pattern.Model.split_endPos then
      let helper := mkPrivateNameCore `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic `Omega.String.Slice.splitAtEnd
      unless b.keys[0]? == some (.const `String.Slice.Pattern.Model.split 8) &&
          b.keys.extract 7 b.keys.size == #[.const `String.Slice.endPos 1, .star, .star] do
        throw <| IO.userError "invalid pinned split endpoint rewrite"
      expectedKeys := #[.const helper 7] ++ expectedKeys.extract 1 7 ++ #[.star]
    else if n == `String.toList_split_empty then
      let some collect := expectedKeys.findIdx? (· == .const `Omega.Std.Iter.toList 4)
        | throw <| IO.userError "missing collection in the empty split rewrite"
      let some producer := expectedKeys.findIdx? (· == .const `Omega.String.split 6)
        | throw <| IO.userError "missing split in the empty split rewrite"
      unless collect + 1 < producer && expectedKeys[producer - 1]? == some .star do
        throw <| IO.userError "invalid collector operands in the empty split rewrite"
      -- The strict collector adds Finite and wraps the original iterator with Total.mk.
      -- Both the collector and the wrapper index the same state and element types.
      expectedKeys := expectedKeys.extract 0 collect ++ #[.const `Omega.Std.Iter.Total.toList 5] ++
        expectedKeys.extract (collect + 1) producer ++ #[.star, .const `Omega.Std.Iter.Total.mk 3] ++
        expectedKeys.extract (collect + 1) (producer - 1) ++ expectedKeys.extract producer expectedKeys.size
    else throw <| IO.userError s!"unexpected split rewrite {n}"
  if #[`OmegaInit.Data.Iterators.Lemmas.Combinators.Take, `OmegaInit.Data.Iterators.Lemmas.Combinators.Attach,
      `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift, `OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap].contains strict.header.moduleNames[idx]! then
    -- Keep the pinned state, output and producer. The finite collector adds its witness,
    -- and Total.mk repeats the state and output before wrapping the original iterator.
    if let some i := b.keys.findIdx? (fun | .const head 4 => (finiteCollectorHead? head).isSome | _ => false) then
      let .const rawHead _ := b.keys[i]! | throw <| IO.userError s!"missing collector in {n}"
      let some head := finiteCollectorHead? rawHead | throw <| IO.userError s!"unexpected collector in {n}"
      let producers := [`Omega.Std.Iter.take, `Omega.Std.Iter.toTake, `Omega.Std.Iter.attachWith, `Omega.Std.Iter.uLift,
        `Omega.Std.Iter.filterMap, `Omega.Std.Iter.map, `Omega.Std.Iter.filter]
      let some j := expectedKeys.findIdx? (fun | .const op _ => producers.contains op | _ => false)
        | throw <| IO.userError s!"missing iterator producer in {n}"
      unless i + 1 < j && expectedKeys[j - 1]? == some .star do
        throw <| IO.userError s!"unexpected iterator arguments for {n}"
      expectedKeys := expectedKeys.extract 0 i ++ #[.const head 5] ++ expectedKeys.extract (i + 1) j ++
        #[.star, .const `Omega.Std.Iter.Total.mk 3] ++ expectedKeys.extract (i + 1) (j - 1) ++
        expectedKeys.extract j expectedKeys.size
  if strict.header.moduleNames[idx]! == `OmegaInit.Data.Iterators.Lemmas.Consumers.Collect then
    -- Compare both compiled discrimination paths with those inferred from their local theorem.
    let keysFor (env : Environment) (decl : Name) : IO (Array Meta.SimpTheoremKey) := do
      let #[r] ← (Meta.mkSimpTheoremFromConst decl post inv b.priority).run'.toIO'
        {fileName := "<iterator collection simp>", fileMap := default} {env := withImportedClasses env}
        | throw <| IO.userError s!"expected one collection simp rule for {decl}"
      return r.keys
    unless b.keys == (← keysFor pinned n) do throw <| IO.userError s!"unexpected upstream simp index for {n}"
    expectedKeys ← keysFor strict name
  if strict.header.moduleNames[idx]! == `OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect then
    let keys := expectedKeys
    if let some i := keys.findIdx? (fun | .const head 6 => (finiteCollectorHead? (InitKernelPort.originalName head)).isSome | _ => false) then
      let .const collector _ := keys[i]! | throw <| IO.userError "missing monadic collector"
      let some head := finiteCollectorHead? (InitKernelPort.originalName collector)
        | throw <| IO.userError "missing finite monadic collector"
      unless keys.extract (i + 1) keys.size == #[.star, .star, .star, .star, .star, .star] do
        throw <| IO.userError s!"unexpected monadic collector arguments for {n}"
      expectedKeys := keys.extract 0 i ++ #[.const head 7, .star, .star, .star, .star, .star, .star,
        .const `Omega.Std.IterM.Total.mk 4, .star, .star, .star, .star]
  if strict.header.moduleNames[idx]! == `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop then
    -- Each pure collector in these indices consumes the generic iterator variable.
    -- Total.mk retains its state and output types and the collector takes Finite.
    let keys := expectedKeys
    expectedKeys := #[]
    let mut i := 0
    while i < keys.size do
      if let .const collector 4 := keys[i]! then
        if let some head := finiteCollectorHead? (InitKernelPort.originalName collector) then
          unless keys.extract (i + 1) (i + 5) == #[.star, .star, .star, .star] do
            throw <| IO.userError s!"unexpected iterator arguments in {n}"
          expectedKeys := expectedKeys ++ #[.const head 5, .star, .star, .star, .star,
            .const `Omega.Std.Iter.Total.mk 3, .star, .star, .star]
          i := i + 5
          continue
      expectedKeys := expectedKeys.push keys[i]!
      i := i + 1
  if finitePatternFind strict.header.moduleNames[idx]! then
    checkRewriteEquationType strict pinned name
  if listProducerLemmas strict.header.moduleNames[idx]! then
    if let some (Meta.DiscrTree.Key.const rawHead _) := b.keys[0]? then
      if let some finiteHead := finiteCollectorHead? rawHead then
        checkRewriteEquationType strict pinned name
        let monadic := rawHead.getPrefix == `Std.IterM
        let producer := if monadic then `Omega.List.iterM else `Omega.List.iter
        let some it := expectedKeys.findIdx? (fun | .const n _ => n == producer | _ => false)
          | throw <| IO.userError s!"missing list producer in pinned simp index {n}"
        let .const _ arity := expectedKeys[0]! | throw <| IO.userError s!"invalid collector index {n}"
        let wrapper := finiteHead.getPrefix ++ `mk
        -- Total.mk carries the same state and output types as the pinned collector.
        -- The extra argument of Total's collector is its Finite instance.
        let wrapperArity := if monadic then 4 else 3
        expectedKeys := #[.const finiteHead (arity + 1)] ++ expectedKeys.extract 1 it ++
          #[.star, .const wrapper wrapperArity] ++ expectedKeys.extract 1 (wrapperArity + 1) ++
          expectedKeys.extract it expectedKeys.size
  unless name == ported && actualPost == post && actualInv == inv && strict.getModuleIdxFor? ported == some idx &&
      pinned.getModuleIdxFor? n == some officialIdx && a.keys == expectedKeys &&
      a.proof.equal (InitKernelPort.translate InitKernelPort.portName b.proof) &&
      a.levelParams == b.levelParams && a.priority == b.priority && a.post == b.post &&
      a.perm == b.perm && a.rfl == b.rfl && a.backwardRfl == b.backwardRfl do
    throw <| IO.userError s!"simp registration differs from {n}"
  if n == `String.Pos.splits_cast_iff then
    let some original := pinned.find? `String.Pos.splits_cast_iff._simp_1
      | throw <| IO.userError "missing pinned string cast rewrite proof"
    let some installed := strict.find? (InitKernelPort.portName original.name)
      | throw <| IO.userError "missing strict string cast rewrite proof"
    let type := InitKernelPort.translate InitKernelPort.portName original.type
    unless installed.levelParams == original.levelParams && (Kernel.check strict {} type).isOk &&
        Kernel.isDefEqGuarded strict {} installed.type type do
      throw <| IO.userError "string cast rewrite proof type differs"
  if a.rfl || a.backwardRfl then
    checkReflexiveTheorem strict name

/-- A module can hide its proof while another owner exports a proof of the same equation.
The serialized placeholder must match the pinned hidden declaration and the actual local proof. -/
private def hiddenDefEqCopy (site full pinned : Environment) (home upstream : ModuleIdx)
    (owner original name : Name) : Bool := Id.run do
  let some (.axiomInfo official) := pinned.header.moduleData[upstream]!.constants.find? (·.name == original)
    | return false
  let some (.axiomInfo hidden) := site.header.moduleData[home]!.constants.find? (·.name == name)
    | return false
  let some (.thmInfo active) := site.find? name | return false
  let some localIdx := full.getModuleIdx? owner | return false
  let some (.thmInfo proof) := full.header.moduleData[localIdx]!.constants.find? (·.name == name)
    | return false
  return wasOriginallyTheorem pinned original && !official.isUnsafe && !hidden.isUnsafe &&
    hidden.levelParams == official.levelParams &&
    hidden.levelParams == active.levelParams && hidden.levelParams == proof.levelParams &&
    hidden.type.equal (InitKernelPort.translate InitKernelPort.portName official.type) &&
    hidden.type.equal active.type && hidden.type.equal proof.type && Interface.declaredIn full name owner

/-- Check both transparency levels for each ported theorem in its own registration module.
Check the reflexivity used by dsimp at the declaration’s import visibility. -/
def checkDefEqTags (strict full pinned : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let some upstream := pinned.getModuleIdx? (counterpart owner) | throw <| IO.userError s!"missing {owner}"
  for tag in #[defeqAttr, backwardDefeqAttr] do
    let mut expected := #[]
    for original in tag.ext.getModuleEntries pinned upstream do
      let name := InitKernelPort.portName original
      let site := if isPrivateName name then full else strict
      let some home := site.getModuleIdx? owner | throw <| IO.userError s!"missing {owner}"
      if site.header.moduleData[home]!.constNames.contains name then
        unless Interface.declaredIn site name owner || hiddenDefEqCopy site full pinned home upstream owner original name do
          throw <| IO.userError s!"incompatible theorem at {owner}.{name}"
        expected := expected.push name
    let actual := tag.ext.getModuleEntries strict idx
    unless actual.qsort Name.quickLt == expected.qsort Name.quickLt do
      throw <| IO.userError s!"{tag.ext.name} tags differ in {owner}: missing {expected.filter (!actual.contains ·)}, extra {actual.filter (!expected.contains ·)}"
    for n in actual do checkReflexiveTheorem (if isPrivateName n then full else strict) n

/-- Compare the recursion metadata used by ordinary unfolding at the selected definitions. -/
private def checkStructuralEquations (strict pinned : Environment) (idx officialIdx : ModuleIdx)
    (selected : Name → Bool) : IO Unit := do
  let rename := InitKernelPort.portName
  let eqns := Elab.Structural.eqnInfoExt
  let actual := eqns.getModuleEntries strict idx
  let expected := (eqns.getModuleEntries pinned officialIdx).filter fun (n, _) => selected n
  unless actual.size == expected.size && expected.size == 1 do
    throw <| IO.userError "unexpected structural equation count"
  for (name, b) in expected do
    let some a := eqns.find? strict (rename name) | throw <| IO.userError s!"missing equation for {name}"
    unless a.declName == rename b.declName && a.declNames == b.declNames.map rename &&
        a.levelParams == b.levelParams && a.recArgPos == b.recArgPos &&
        a.fixedParamPerms.numFixed == b.fixedParamPerms.numFixed &&
        a.fixedParamPerms.perms == b.fixedParamPerms.perms && a.fixedParamPerms.revDeps == b.fixedParamPerms.revDeps &&
        a.type == InitKernelPort.translate rename b.type && a.value == InitKernelPort.translate rename b.value do
      throw <| IO.userError s!"structural equation differs for {name}"
  let pinnedTags := (Meta.recExt.getModuleEntries pinned officialIdx).filter selected
  unless Meta.recExt.getModuleEntries strict idx == pinnedTags.map rename do
    throw <| IO.userError "recursive definition tags differ"

private def checkArrayLiteralEquations (strict pinned : Environment) (idx officialIdx : ModuleIdx) : IO Unit := do
  checkStructuralEquations strict pinned idx officialIdx (fun _ => true)
  let rename := InitKernelPort.portName
  let matchers := Meta.Match.Extension.extension
  unless (matchers.getModuleEntries strict idx).size == (matchers.getModuleEntries pinned officialIdx).size do
    throw <| IO.userError "array literal matcher count differs"
  for ci in pinned.header.moduleData[officialIdx]!.constants do
    unless isPrivateName ci.name || ci.name.isInternal do
      unless (Compiler.getInlineAttribute? strict (rename ci.name)) ==
          (Compiler.getInlineAttribute? pinned ci.name) do
        throw <| IO.userError s!"inline attribute differs for {ci.name}"

private def checkGrindCases (strict pinned : Environment) (idx orig : ModuleIdx) : IO Unit := do
  let ext := Meta.Grind.grindExt.ext
  for level in #[OLeanLevel.exported, .server, .private] do
    let source := ext.getModuleEntries pinned orig (level := level)
    let actual := ext.getModuleEntries strict idx (level := level)
    unless source.size == 13 && actual.size == source.size do throw <| IO.userError "incorrect grind case count"
    for (s, t) in source.zip actual do
      let .global (.cases n eager) := s | throw <| IO.userError "unexpected pinned grind case"
      let .global (.cases m active) := t | throw <| IO.userError "unexpected strict grind case"
      unless m == InitKernelPort.portName n && eager == active do throw <| IO.userError s!"incorrect grind case {m}"

/-- Compare each registered theorem and its E-matching search keys in pinned order. -/
private def checkGrindPatterns (strict pinned : Environment) (owner : Name) (idx officialIdx : ModuleIdx) : IO Unit := do
  let ext := Meta.Grind.grindExt.ext
  let actual := ext.getModuleEntries strict idx
  if actual.isEmpty && owner == `OmegaInit.Data.List.Nat.Count then return
  let source := ext.getModuleEntries pinned officialIdx
  let expected := if #[`OmegaInit.GetElem, `OmegaInit.System.IO,
    `OmegaInit.Data.Fin.Lemmas,
    `OmegaInit.WF,
    `OmegaInit.Data.List.Impl,
    `OmegaInit.Data.List.MinMax,
    `OmegaInit.Data.String.Pattern.Basic,
    `OmegaInit.Data.ByteArray.Lemmas,
    `OmegaInit.Data.Float.Float32,
    `OmegaInit.Data.Float.Float,
    `OmegaInit.Data.BitVec.Bitblast,
    `OmegaInit.Data.Int.Linear,
    `OmegaInit.Data.String.Decode,
    `OmegaInit.Data.List.Nat.TakeDrop,
    `OmegaInit.SizeOf,
    `OmegaInit.Internal.Order.Basic,
    `OmegaInit.Data.Order.Ord,
    `OmegaInit.Data.Nat.Basic,
    `OmegaInit.Data.ByteArray.Basic,
    `OmegaInit.Prelude,
    `OmegaInit.Core,
    `OmegaInit.System.IOError,
    `OmegaInit.Data.SInt.Basic,
    `OmegaInit.Data.Range.Polymorphic.RangeIterator,
    `OmegaInit.Data.List.Lemmas,
      `OmegaInit.Data.List.Sublist,
      `OmegaInit.Data.Array.Basic, `OmegaInit.Data.Array.Lemmas,
      `OmegaInit.Data.BitVec.Lemmas,
      `OmegaInit.Data.Option.Lemmas,
      `OmegaInit.Data.List.Basic,
      `OmegaInit.Data.Bool,
      `OmegaInit.Data.Ord.Basic,
      `OmegaInit.Data.Format.Basic,
      `OmegaInit.Data.List.Find,
      `OmegaInit.Data.List.Attach,
      `OmegaInit.Data.List.Monadic,
      `OmegaInit.Data.List.Perm,
      `OmegaInit.Data.List.TakeDrop, `OmegaInit.Data.List.Scan.Lemmas, `OmegaInit.Data.List.ToArray, `OmegaInit.Data.Array.Bootstrap,
      `OmegaInit.Data.List.Erase,
      `OmegaInit.Data.Array.Attach,
      `OmegaInit.Data.List.Control, `OmegaInit.Data.Option.Attach,
    `OmegaInit.Data.String.Defs,
    `OmegaInit.Data.String.Basic,
    `OmegaInit.Data.String.Slice,
      `OmegaInit.Data.Fin.Lemmas].contains owner then source.filter fun
      | .global (.ematch t) => t.proof.constName?.any (fun n => strict.contains (InitKernelPort.portName n))
      | _ => true
    else if owner == `OmegaInit.Data.Vector.Lemmas && !strict.contains `Omega.Vector.toArray_mapM then
      source.filter fun
        | .global (.ematch t) => t.origin != .decl `Vector.toArray_mapM
        | _ => true
    else if owner == `OmegaInit.Data.Vector.Monadic && !strict.contains `Omega.Vector.mapM_append then
      source.filter fun
        | .global (.ematch t) => t.origin != .decl `Vector.mapM_append
        | _ => true
    else if owner == `OmegaInit.Data.Array.Find && !strict.contains `Omega.Array.isNone_idxOf? then
      source.filter fun
        | .global (.ematch t) => t.origin != .decl `Array.isNone_idxOf?
        | _ => true
    else if owner == `OmegaInit.Data.Array.MapIdx then
      source.filter fun
        | .global (.ematch t) => [`List.mapFinIdxM_toArray, `List.mapIdxM_toArray].all fun n =>
          t.origin != .decl n || strict.contains (InitKernelPort.portName n)
        | _ => true
    else if #[`OmegaInit.Data.Slice.List.Lemmas, `OmegaInit.Data.Slice.Array.Lemmas].contains owner then
      -- Unrestricted slice collectors are unavailable. Every size and range
      -- rule whose pinned statement avoids those collectors still applies.
      source.filter fun
        | .global (.ematch t) =>
          t.proof.constName?.any fun n =>
            (owner == `OmegaInit.Data.Slice.List.Lemmas || strict.contains (InitKernelPort.portName n)) &&
              (pinned.find? n).all fun ci =>
              !ci.type.getUsedConstants.any fun dep =>
                [`Std.Slice.toList, `Std.Slice.toArray].contains dep && !strict.contains (InitKernelPort.portName dep)
        | _ => true
    else if owner == `OmegaInit.Data.Slice.Array.Iterator && !strict.contains `Omega.Std.Slice.toArray then
      -- This rule indexes the generic slice collector, which is absent on the finite backend.
      source.filter fun
        | .global (.ematch t) => t.origin != .decl `Subarray.sliceToArray_eq_toArray
        | _ => true
    else source
  unless actual.size == expected.size do
    throw <| IO.userError s!"grind rule count differs in {owner}: {actual.size} strict, {expected.size} pinned"
  for (entry, original) in actual.zip expected do
    match entry, original with
    | .global (.ematch a), .global (.ematch b) =>
      let mut rule ← IO.ofExcept (InitCompiler.GrindPatterns.translate b)
      if owner == `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop then
        -- The official patterns select List.head? and List.isEmpty on the iterator's list.
        -- In both signatures parameter #2 is the existing Finite instance.
        let [p] := rule.patterns | throw <| IO.userError "expected a single iterator collection pattern"
        let outer := p.getAppFn
        let #[element, collect] := p.getAppArgs | throw <| IO.userError "invalid list inspection pattern"
        let .const `Omega.Std.Iter.toList us := collect.getAppFn | throw <| IO.userError "missing iterator collector"
        let #[state, wildcard, inst, it] := collect.getAppArgs | throw <| IO.userError "invalid collection arguments"
        unless rule.numParams == 7 && wildcard == mkConst (Name.mkSimple "[grind_dontcare]") &&
            rule.symbols == [.const outer.constName!, .const `Omega.Std.Iter.toList] do
          throw <| IO.userError "unexpected pinned iterator collection signature"
        let total := mkApp3 (mkConst `Omega.Std.Iter.Total.mk us) wildcard wildcard it
        let finite := mkApp5 (mkConst `Omega.Std.Iter.Total.toList us) state wildcard inst (.bvar 2) total
        rule := {rule with patterns := [mkApp2 outer element finite], symbols := [.const outer.constName!,
          .const `Omega.Std.Iter.Total.toList, .const `Omega.Std.Iter.Total.mk]}
      unless InitCompiler.GrindPatterns.same a rule do
        throw <| IO.userError s!"grind pattern differs for {b.proof}"
    | .global (.ext a), .global (.ext b) =>
      unless a == InitKernelPort.portName b do throw <| IO.userError s!"grind ext rule differs for {b}"
    | _, _ => throw <| IO.userError s!"unexpected grind entry in {owner}"

/-- Compare an entire method-specification simp module in registration order. Both
sides must export global theorem entries, with the same proof and discrimination keys. -/
private def checkMethodSpecsSimp (strict pinned : Environment) (idx : ModuleIdx) : IO Unit := do
  let some officialIdx := pinned.getModuleIdx? `Init.MethodSpecsSimp
    | throw <| IO.userError "missing pinned method specification simp module"
  let isPorted := fun n => strict.getModuleIdxFor? (InitKernelPort.portName n) == some idx
  let ext := methodSpecsSimpExtension.ext
  let port := ext.getModuleEntries strict idx
  let source := (ext.getModuleEntries pinned officialIdx).filter fun
    | .global (.thm rule) => isPorted rule.origin.key
    | _ => true
  unless port.size == source.size do throw <| IO.userError "method specification simp count differs"
  for (actual, expected) in port.zip source do
    let .global (.thm a) := actual | throw <| IO.userError "expected global method specification rewrite"
    let .global (.thm b) := expected | throw <| IO.userError "unexpected pinned method specification entry"
    checkSimpTheorem strict pinned idx officialIdx a b

private def checkSimp (strict reference : Environment) (owner : Name) (idx : ModuleIdx) : IO Unit := do
  let ext := Meta.simpExtension.ext
  let entries := ext.getModuleEntries strict idx
  let directRules := OmegaChecks.InitCompiler.RootNames.directSimpModule owner
  if finitePatternFind owner || finitePatternSplit owner || directRules || listProducerLemmas owner || #[`OmegaInit.Data.Int.Cooper, `OmegaInit.BinderNameHint, `OmegaInit.Data.Order.MinMaxOn,
      `OmegaInit.Data.String.Lemmas.Iter,
      `OmegaInit.Data.ByteArray.Bootstrap, `OmegaInit.SizeOfLemmas, `OmegaInit.Data.FloatArray.Basic, `OmegaInit.Data.Range.Basic].contains owner then
    let some officialIdx := reference.getModuleIdx? (counterpart owner)
      | throw <| IO.userError s!"missing simp registration owner for {owner}"
    if finitePatternFind owner || owner == `OmegaInit.Data.String.Lemmas.Pattern.Find.String then
      checkCbvRules strict reference idx officialIdx fun _ head => do
        guard (head == `String.contains || head == `String.Slice.contains)
        return InitKernelPort.portName head
    if finitePatternSplit owner then
      checkCbvRules strict reference idx officialIdx fun origin head => do
        guard (head == `String.Slice.Pattern.Model.split)
        let helper ← match origin with
          | `String.Slice.Pattern.Model.split_bool_eq_internal => some `Omega.String.Slice.splitOnBool
          | `String.Slice.Pattern.Model.split_eq_split_decide => some `Omega.String.Slice.splitOnDecidablePred
          | `String.Slice.Pattern.Model.split_char_eq_split_beq => some `Omega.String.Slice.splitOnChar
          | _ => none
        return mkPrivateNameCore owner helper
    if owner == `OmegaInit.Data.Iterators.Lemmas.Producers.List then
      checkCbvRules strict reference idx officialIdx (fun _ => finiteCollectorHead?)
    if owner == `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic then
      checkCbvRules strict reference idx officialIdx (fun _ => finiteCollectorHead?)
    if owner == `OmegaInit.Data.String.Lemmas.Iterate then
      checkCbvRules strict reference idx officialIdx (fun _ n =>
        if n == `String.Slice.foldl then some (InitKernelPort.portName n) else finiteCollectorHead? n)
        [`String.Slice.forIn_eq_forIn_toList]
    if owner == `OmegaInit.Data.String.Lemmas.Modify then
      checkCbvRules strict reference idx officialIdx fun _ head => do
        guard (head == `String.map)
        return InitKernelPort.portName head
    let source := ext.getModuleEntries reference officialIdx
    -- These modules register direct equations and omit proposition equalities generated by simp.
    let expected := if #[`OmegaInit.Data.FloatArray.Basic, `OmegaInit.Data.Range.Basic].contains owner then source.filter fun
      | .global (.thm r) => !#[`FloatArray.mk.injEq, `Std.Legacy.Range.mk.injEq].contains r.origin.key
      | _ => true
      else if directRules then source.filter fun
      | .global (.thm r) => InitKernelPort.hasPortedSimpProof r (fun n => strict.getModuleIdxFor? n == some idx)
      | .global (.toUnfold n) =>
        let port := InitKernelPort.portName n
        if owner == `OmegaInit.Core then
          strict.getModuleIdxFor? port == some idx &&
            ((strict.setExporting true).find? port).any fun
              | .defnInfo d => (d.hints matches .abbrev)
              | _ => false
        else owner == `OmegaInit.Data.Array.Basic && strict.contains port
      | .global (.toUnfoldThms n equations) =>
        owner == `OmegaInit.Data.Array.Basic && strict.contains (InitKernelPort.portName n) &&
          equations.all (fun e => strict.contains (InitKernelPort.portName e))
      | _ => false
      else if owner == `OmegaInit.BinderNameHint then
        OmegaChecks.InitCompiler.RootNames.binderHintSimpEntries reference officialIdx .exported (fun n =>
          strict.getModuleIdxFor? n == some idx)
      else source
    if owner == `OmegaInit.Core then
      for entry in entries do
        if let .global (.toUnfold n) := entry then
          unless expected.any (fun e => match e with
            | .global (.toUnfold m) => n == InitKernelPort.portName m
            | _ => false) do
            throw <| IO.userError s!"unmatched public simp unfolding for {n} in {owner}"
    unless entries.size == expected.size do throw <| IO.userError s!"simp theorem count differs in {owner}"
    for (entry, pinnedEntry) in entries.zip expected do
      match entry, pinnedEntry with
      | .global (.thm ported), .global (.thm rule) =>
        checkSimpTheorem strict reference idx officialIdx ported rule
      | .global (.toUnfoldThms n eqns), .global (.toUnfoldThms m originals) =>
        unless n == InitKernelPort.portName m && eqns == originals.map InitKernelPort.portName do
          throw <| IO.userError s!"simp unfolding equations differ for {n}"
      | .global (.toUnfold n), .global (.toUnfold m) =>
        let visibility := if owner == `OmegaInit.Data.FloatArray.Basic && m == `FloatArray.usize then
          strict.hasExposedBody n == reference.hasExposedBody m
        else strict.hasExposedBody n
        unless n == InitKernelPort.portName m && visibility do
          throw <| IO.userError s!"simp unfolding differs for {n}"
      | _, _ => throw <| IO.userError s!"simp entry kind differs in {owner}"
    return
  for entry in entries do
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
def check (strict : Environment) (full? : Option Environment := none) : IO (Array (Name × Name)) := do
  let strict := withImportedAliases strict
  let mut roots : NameMap Name := {}
  let nativeOwners := strict.allImportedModuleNames.filter fun owner =>
    owner.getRoot == `OmegaInit && (strict.getModuleIdx? owner).any fun idx =>
      !(externAttr.ext.getModuleEntries strict idx).isEmpty
  let full := full?.getD strict
  let syntaxSupport ← InitCompiler.AutoParam.checkedNames full
  let hasMatchers := fun (env : Environment) owner => (env.getModuleIdx? owner).any fun idx =>
    let ext := Meta.Match.Extension.extension
    !(ext.getModuleEntries env idx).isEmpty || !(ext.getModuleEntries env idx (level := .server)).isEmpty ||
    env.header.moduleData[idx]!.constNames.any fun n => n == Meta.mkSmartUnfoldingNameFor n.getPrefix
  let matcherOwners := strict.allImportedModuleNames.filter fun owner =>
    isBasis owner && (hasMatchers strict owner || hasMatchers full owner)
  let privateTagOwners := strict.allImportedModuleNames.filter fun owner =>
    isBasis owner && (strict.getModuleIdx? owner).any fun idx =>
      (sparseCasesOnExt.getModuleEntries strict idx).any isPrivateName ||
      (Meta.completionBlackListExt.getModuleEntries strict idx).any isPrivateName
  let pinnedOwners := strict.allImportedModuleNames.filter fun owner =>
    nativeOwners.contains owner || matcherOwners.contains owner || privateTagOwners.contains owner ||
    #[`OmegaInit.Hints, `OmegaInit.Notation, `OmegaInit.Data.Array.Subarray, `OmegaInit.Data.Range.Basic,
      `OmegaInit.Grind.Util, `OmegaInit.Grind.Ring.Envelope,
      `OmegaInit.Data.BitVec.Basic, `OmegaInit.Data.ToString.Macro, `OmegaInit.Data.Format.Macro].contains owner
  let pinned ← importModules (pinnedOwners.map fun n => {module := counterpart n, importAll := true}) {}
  -- All consumers consult the same strict and pinned environments for owner-local elaboration.
  let checkedOwners ← IO.mkRef ({} : NameSet)
  let checkOwner (owner : Name) (idx : ModuleIdx) : IO Unit := do
    unless (← checkedOwners.get).contains owner do
      checkElaboration strict full (some pinned) owner idx
      checkedOwners.modify (·.insert owner)
  for port in strict.allImportedModuleNames do
    if !isBasis port then continue
    let some idx := strict.getModuleIdx? port | throw <| IO.userError s!"missing module {port}"
    checkSpecializations full port
    if port == port.getRoot then
      checkElaboration strict full none port idx
      unless (structureExt.getModuleEntries strict idx).isEmpty &&
          (projectionFnInfoExt.getModuleEntries strict idx).isEmpty do
        throw <| IO.userError s!"unmatched structure registration in the {port} umbrella"
      unless (Meta.instanceExtension.ext.getModuleEntries strict idx).isEmpty &&
          (Meta.defaultInstanceExtension.getModuleEntries strict idx).isEmpty do
        throw <| IO.userError s!"unmatched instance registration in the {port} umbrella"
      unless (Meta.simpExtension.ext.getModuleEntries strict idx).isEmpty do
        throw <| IO.userError s!"unmatched simp registration in the {port} umbrella"
      if matcherOwners.contains port then
        throw <| IO.userError s!"unmatched matcher registration in the {port} umbrella"
      checkUmbrella strict port idx
      continue
    let official := counterpart port
    let reference := withImportedAliases (← importModules #[{module := official}] {} (level := .exported))
    try
      if port == `OmegaInit.Grind.Norm then
        let source := reference.header.moduleData[(reference.getModuleIdx? official).get!]!.imports
        let target := strict.header.moduleData[idx]!.imports
        let names := fun (xs : Array Import) => xs.map fun i =>
          (i.module, i.isExported, i.isMeta, i.importAll)
        let expected := source.map fun i => {i with module := i.module.replacePrefix `Init `OmegaInit}
        unless names target == names expected do
          throw <| IO.userError s!"grind normalization imports differ from {official}"
      if port == `OmegaInit.Grind.Injective then
        let upstream := `Lean.Grind.leftInvUnexpander
        let target := InitKernelPort.portName upstream
        let some sourceIdx := reference.getModuleIdx? official | throw <| IO.userError "missing pinned unexpander module"
        unless metaExt.getModuleEntries reference sourceIdx == #[upstream] &&
            metaExt.getModuleEntries strict idx == #[target] &&
            strict.getModuleIdxFor? target == some idx && (IR.findEnvDecl strict target).isSome do
          throw <| IO.userError "incorrect public meta unexpander"
      if #[`OmegaInit.Data.BitVec.Basic, `OmegaInit.Data.ToString.Macro, `OmegaInit.Data.Format.Macro].contains port then
        let names := if port == `OmegaInit.Data.ToString.Macro then #[`«termS!_»]
          else if port == `OmegaInit.Data.Format.Macro then #[`Std.«termF!_»] else #[`BitVec.«term__#__», `BitVec.«term__#'__», `BitVec.unexpandBitVecOfNat, `BitVec.unexpandBitVecOfNatLt]
        let some sourceIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let expected := (metaExt.getModuleEntries reference sourceIdx).filter names.contains
        let actual := metaExt.getModuleEntries strict idx
        unless expected.size == names.size &&
            (expected.map InitKernelPort.portName).qsort Name.quickLt == actual.qsort Name.quickLt &&
            actual.all (fun n => strict.getModuleIdxFor? n == some idx && (IR.findEnvDecl strict n).isSome) do
          throw <| IO.userError s!"incorrect literal declaration metadata in {port}"
      checkOwner port idx
      if port == `OmegaInit.Control.Basic then
        let i := (reference.getModuleIdx? official).get!
        let ext := Elab.WF.wfPreprocessSimpExtension.ext
        let #[.global (.thm rule)] := ext.getModuleEntries strict idx
          | throw <| IO.userError "expected the strict forIn preprocessing rule"
        let #[.global (.thm pinned)] := ext.getModuleEntries reference i
          | throw <| IO.userError "expected the official forIn preprocessing rule"
        checkSimpTheorem strict reference idx i rule pinned
      if port == `OmegaInit.Data.Nat.ToString then
        let some i := reference.getModuleIdx? official | throw <| IO.userError "missing pinned natural digit rules"
        let ext := Meta.Grind.normExt.ext
        let actual := ext.getModuleEntries strict idx
        let expected := ext.getModuleEntries reference i
        unless actual.size == expected.size do throw <| IO.userError "natural digit normalization rule count differs"
        for (a, b) in actual.zip expected do
          let .global (.thm rule) := a | throw <| IO.userError "expected a grind normalization theorem"
          let .global (.thm pinnedRule) := b | throw <| IO.userError "expected a pinned normalization theorem"
          checkSimpTheorem strict reference idx i rule pinnedRule
      let finiteCbv := match port with
        | `OmegaInit.Data.Iterators.Lemmas.Combinators.Attach => #[`Std.Iter.toList_attachWith, `Std.Iter.toArray_attachWith]
        | `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift => #[`Std.Iter.toList_uLift, `Std.Iter.toArray_uLift]
        | `OmegaInit.Data.Iterators.Lemmas.Combinators.Take => #[`Std.Iter.toList_take_of_finite, `Std.Iter.toArray_take_of_finite]
        | `OmegaInit.Data.Iterators.Lemmas.Combinators.FlatMap => #[`Std.Iter.toList_flatMap, `Std.Iter.toArray_flatMap]
        | `OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap =>
          #[`Std.Iter.toList_filterMap, `Std.Iter.toList_map, `Std.Iter.toList_filter,
            `Std.Iter.toArray_filterMap, `Std.Iter.toArray_map, `Std.Iter.toArray_filter]
        | _ => #[]
      unless finiteCbv.isEmpty do
        let i := (reference.getModuleIdx? official).get!
        checkOrientedCbv strict reference idx i finiteCbv finiteCbv (finite := true)
      if port == `OmegaInit.Data.Iterators.Lemmas.Consumers.Collect then
        let i := (reference.getModuleIdx? official).get!
        checkOrientedCbv strict reference idx i #[`Std.Iter.toArray_toList, `Std.Iter.toListRev_eq]
          #[`Std.Iter.toListRev_eq] (finite := true)
      if port == `OmegaInit.Data.Array.MinMax then
        let some i := reference.getModuleIdx? official | throw <| IO.userError "missing pinned array extrema"
        checkOrientedCbv strict reference idx i #[`Array.min?_toList, `Array.max?_toList]
      if port == `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop then
        let i := (reference.getModuleIdx? official).get!
        let origins := #[`Std.Iter.foldl_toList, `Std.Iter.any_toList, `Std.Iter.all_toList, `Std.Iter.head?_toList]
        checkOrientedCbv strict reference idx i (origins.filter fun n => strict.contains (InitKernelPort.portName n))
      if port == `OmegaInit.Grind.Ext || (port == `OmegaInit.Ext && strict.contains `Omega.Prod.ext) then
        let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        checkExt strict reference idx officialIdx
      if #[`OmegaInit.Data.FloatArray.Basic, `OmegaInit.Data.BitVec.Bootstrap, `OmegaInit.Data.Fin.Lemmas, `OmegaInit.Data.Vector.Lemmas].contains port then
        checkExt strict reference idx (reference.getModuleIdx? official).get! (includeGrind := false)
      if port == `OmegaInit.Grind.Cases then
        checkGrindCases strict reference idx (reference.getModuleIdx? official).get!
      if hasPinnedGrindPatterns port then
        let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        checkGrindPatterns strict reference port idx officialIdx
      if port == `OmegaInit.Data.List.Basic && (!(Meta.recExt.getModuleEntries strict idx).isEmpty ||
          !(Elab.Structural.eqnInfoExt.getModuleEntries strict idx).isEmpty) then
        let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        checkStructuralEquations strict reference idx officialIdx (· == `List.elem)
      if InitCompiler.GrindHom.isModule port then
        let some upstream := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        InitCompiler.GrindHom.check strict reference idx upstream
      if OmegaChecks.InitCompiler.RootNames.defeqTagModule port then
        checkDefEqTags strict full reference port idx
      if hasPinnedUnbox port then
        let some orig := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let unbox := IR.UnboxResult.unboxAttr.ext
        let expected := (unbox.getModuleEntries reference orig).map InitKernelPort.portName
        unless (unbox.getModuleEntries strict idx).qsort Name.quickLt == expected.qsort Name.quickLt do
          throw <| IO.userError s!"unbox registrations differ in {port}"
      if #[`OmegaInit.Data.Iterators.Combinators.Append, `OmegaInit.Data.Iterators.Combinators.Attach, `OmegaInit.Data.Iterators.Combinators.Take,
          `OmegaInit.Data.Iterators.Producers.Monadic.List, `OmegaInit.Data.Iterators.Producers.List].contains port then
        let some orig := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let cbv := Meta.Tactic.Cbv.cbvOpaqueExt.ext
        let actual := cbv.getModuleEntries strict idx
        let upstream := cbv.getModuleEntries reference orig
        unless actual.size == upstream.size && (actual.zip upstream).all (fun
            | (.global a, .global b) => a == InitKernelPort.portName b
            | _ => false) do
          throw <| IO.userError s!"cbv_opaque registrations differ in {port}"
      if port == `OmegaInit.Data.FloatArray.Basic then
        let some sourceIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        for tag in #[defeqAttr, backwardDefeqAttr] do
          let selected := [`FloatArray.markLinear_eq, `FloatArray.propagateMark_eq]
          let expected := (tag.ext.getModuleEntries reference sourceIdx).filter selected.contains
          let installed := tag.ext.getModuleEntries strict idx
          unless installed.qsort Name.quickLt == (expected.map InitKernelPort.portName).qsort Name.quickLt do
            throw <| IO.userError s!"{port} {tag.ext.name} registration differs"
          for theoremName in installed do checkReflexiveTheorem strict theoremName
      if hasPinnedFunIndInfo port then
        let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let expected := Meta.funIndInfoExt.getModuleEntries reference officialIdx
        let actual := Meta.funIndInfoExt.getModuleEntries strict idx
        unless actual.size == expected.size do throw <| IO.userError s!"functional induction count differs in {port}"
        for (key, b) in expected do
          let target := InitKernelPort.portName key
          if port == `OmegaInit.Data.Float.Model.Unpacked.Pack.Lemmas &&
              !(actual.any (·.1 == target)) then
            throw <| IO.userError s!"missing owner-local functional induction for {key}"
          let some a := Meta.funIndInfoExt.find? strict target
            | throw <| IO.userError s!"missing functional induction for {key}"
          unless a.funName == InitKernelPort.portName b.funName && a.funIndName == InitKernelPort.portName b.funIndName &&
              a.levelMask == b.levelMask && a.params == b.params do
            throw <| IO.userError s!"functional induction differs for {key}"
      if port == `OmegaInit.Data.Iterators.Combinators.ULift then
        let some upstream := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let ext := Meta.Tactic.Cbv.cbvOpaqueExt.ext
        let #[.global pinnedName] := ext.getModuleEntries reference upstream
          | throw <| IO.userError s!"unexpected cbv opacity entries in {official}"
        let #[.global strictName] := ext.getModuleEntries strict idx
          | throw <| IO.userError s!"unexpected cbv opacity entries in {port}"
        unless pinnedName == `Std.Iter.uLift && strictName == InitKernelPort.portName pinnedName do
          throw <| IO.userError s!"cbv opacity differs for {port}"
      if InitCompiler.IntToBitVec.isModule port then InitCompiler.IntToBitVec.check strict full reference port
      if port == `OmegaInit.MethodSpecsSimp then checkMethodSpecsSimp strict reference idx
      let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
      if port == `OmegaInit.Data.Array.GetLit then checkArrayLiteralEquations strict reference idx officialIdx
      let pinnedKinds := Meta.congrKindsExt.getModuleEntries reference officialIdx
      let actualKinds := Meta.congrKindsExt.getModuleEntries strict idx
      unless pinnedKinds.isEmpty && actualKinds.isEmpty do
        let complete := #[`OmegaInit.Data.Order.MinMaxOn, `OmegaInit.Data.Array.GetLit,
          `OmegaInit.Data.Array.QSort.Basic, `OmegaInit.Data.BitVec.Basic].contains port
        -- One congruence theorem can occur in several official modules. Inspect this
        -- module's own constants even if ordinary name lookup chooses another owner.
        let declared := NameSet.ofList strict.header.moduleData[idx]!.constNames.toList
        let expected := pinnedKinds.filter fun (n, _) => complete || declared.contains (InitKernelPort.portName n)
        let detached := actualKinds.isEmpty && #[`OmegaInit.ByCases, `OmegaInit.GetElem].contains port
        unless detached || (actualKinds.size == expected.size && expected.all (fun (n, kinds) =>
            actualKinds.find? (·.1 == InitKernelPort.portName n) |>.any (·.2 == kinds))) do
          throw <| IO.userError s!"congruence argument kinds differ in {port}"
      if port == `OmegaInit.WFComputable then
        let specialized := Compiler.specializeAttr.ext
        for level in #[OLeanLevel.exported, .server, .private] do
          let actual := specialized.getModuleEntries strict idx (level := level)
          let pinned := specialized.getModuleEntries reference officialIdx (level := level)
          let expected := pinned.filter fun (n, _) => !isPrivateName n && !n.isInternalOrNum
          unless actual.size == expected.size && expected.all (fun (n, args) =>
              actual.contains (InitKernelPort.portName n, args)) do
            throw <| IO.userError s!"specialization arguments differ in {port} at {repr level}: {actual} / {expected}"
        for ci in reference.header.moduleData[officialIdx]!.constants do
          unless isPrivateName ci.name || ci.name.isInternal do
            let name := InitKernelPort.portName ci.name
            unless Compiler.getInlineAttribute? strict name == Compiler.getInlineAttribute? reference ci.name &&
                Elab.Term.elabAsElim.hasTag strict name == Elab.Term.elabAsElim.hasTag reference ci.name do
              throw <| IO.userError s!"compiler or eliminator attribute differs for {name}"
      if #[`OmegaInit.Internal.Order.Basic, `OmegaInit.Internal.Order.Lemmas].contains port then
        let ext := Meta.Monotonicity.monotoneExt.ext
        for level in #[OLeanLevel.exported, .server, .private] do
          let expected := (ext.getModuleEntries reference officialIdx (level := level)).filter fun entry =>
            match entry with
            | .global (name, _) => port == `OmegaInit.Internal.Order.Lemmas ||
                strict.getModuleIdxFor? (InitKernelPort.portName name) == some idx
            | _ => true
          let actual := ext.getModuleEntries strict idx (level := level)
          unless actual.size == expected.size && (actual.zip expected).all (fun
              | (.global (a, ks), .global (b, ls)) => a == InitKernelPort.portName b && ks == ls.map portKey
              | _ => false) do
            throw <| IO.userError s!"monotonicity registrations differ in {port} at {repr level}"
      if hasPinnedCompilerRule port then
        let some upstream := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let rules := Compiler.CSimp.ext.ext
        let expected := rules.getModuleEntries reference upstream
        let actual := rules.getModuleEntries strict idx
        unless expected.size == actual.size do
          throw <| IO.userError s!"compiler replacement rule count differs from {official}"
        for (entry, original) in actual.zip expected do
          let .global rule := entry | throw <| IO.userError s!"expected global compiler rule in {port}"
          let .global pinnedRule := original | throw <| IO.userError s!"expected global compiler rule in {official}"
          unless rule.thmName == InitKernelPort.portName pinnedRule.thmName &&
              rule.fromDeclName == InitKernelPort.portName pinnedRule.fromDeclName &&
              rule.toDeclName == InitKernelPort.portName pinnedRule.toDeclName do
            throw <| IO.userError s!"compiler replacement differs from {official}"
      if port == `OmegaInit.Data.Int.Gcd then
        let ext := Meta.NormCast.normCastExt.up.ext
        let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let actual := ext.getModuleEntries strict idx
        let expected := ext.getModuleEntries reference officialIdx
        unless actual.size == 2 && actual.size == expected.size do
          throw <| IO.userError "integer gcd and lcm cast rule count differs"
        for (a, b) in actual.zip expected do
          let .global (.thm rule) := a | throw <| IO.userError "expected a global strict cast rule"
          let .global (.thm pinnedRule) := b | throw <| IO.userError "expected a global pinned cast rule"
          checkSimpTheorem strict reference idx officialIdx rule pinnedRule
      if hasPinnedDeprecations port then
        let some officialIdx := reference.getModuleIdx? official | throw <| IO.userError s!"missing {official}"
        let deprecations := Linter.deprecatedAttr.ext
        let entries := deprecations.getModuleEntries strict idx
        let expectedEntries := (deprecations.getModuleEntries reference officialIdx).filter fun (name, _) =>
          !(hasPartialLexicographicOrder port || #[`OmegaInit.Core, `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop].contains port) ||
            strict.contains (InitKernelPort.portName name)
        unless entries.size == expectedEntries.size do throw <| IO.userError s!"deprecations differ in {port}"
        for (officialName, b) in expectedEntries do
          let n := InitKernelPort.portName officialName
          let some (_, a) := entries.find? (·.1 == n) | throw <| IO.userError s!"missing deprecation for {n}"
          unless a.newName? == b.newName?.map InitKernelPort.portName &&
              a.since? == b.since? && a.text? == b.text? do throw <| IO.userError s!"deprecation differs for {n}"
      if matcherOwners.contains port then
        checkMatchers strict full reference pinned port idx
        if full?.isSome && port.getRoot == `OmegaInit then
          let fullIdx := (full.getModuleIdx? port).get!
          checkMatchers full full pinned pinned port fullIdx
      let officialClasses := classParameters reference (Array.range reference.header.modules.size)
      let visible ← publicClosure strict port
      let visibleIndices := (Array.range strict.header.modules.size).filter fun i =>
        visible.contains strict.header.moduleNames[i]!
      let strictClasses := classParameters strict visibleIndices
      -- Diagnose the port's own public registrations before those of a re-export.
      for owner in port :: (visible.erase port).toList do
        let some idx := strict.getModuleIdx? owner | throw <| IO.userError s!"missing module {owner}"
        if owner != port then checkOwner owner idx
        let data := strict.header.moduleData[idx]!
        checkStructures strict reference full pinned owner idx
        checkInstances strict reference owner idx
        checkCoeFunctions strict reference owner idx
        let coercions := Meta.coeDeclAttr.ext
        let upstreamOwner := counterpart owner
        let expected := (reference.getModuleIdx? upstreamOwner).map fun i =>
          (coercions.getModuleEntries reference i).filterMap fun n =>
            let ported := InitKernelPort.portName n
            if strict.contains ported then some ported else none
        let actual := coercions.getModuleEntries strict idx
        unless actual.qsort Name.quickLt == (expected.getD #[]).qsort Name.quickLt do
          throw <| IO.userError s!"coe_decl registrations differ from {upstreamOwner} in {owner}"
        checkClasses strict reference owner idx strictClasses officialClasses
        checkSimp strict reference owner idx
        if data.imports.any (fun dep => dep.isExported && dep.importAll) then
          throw <| IO.userError s!"unverified public import all exposed by {owner}"
        for name in data.constNames do
          if isPrivateName name || name.isInternal || syntaxSupport.contains name then continue
          let expected := counterpart owner
          let translated := name.replacePrefix `Omega .anonymous
          unless reference.contains translated do
            throw <| IO.userError s!"{official} does not publicly expose {translated} for {name} in {port}"
          unless isProtected strict name == isProtected reference translated do
            throw <| IO.userError s!"protected modifier mismatch for {name} in {official}"
          if hasMatchPatternAttribute strict name && !hasMatchPatternAttribute reference translated then
            throw <| IO.userError s!"unmatched match_pattern attribute for {name} in {official}"
          if hasNeverExtractAttribute strict name != hasNeverExtractAttribute reference translated then
            throw <| IO.userError s!"never_extract mismatch for {name} in {official}"
          if Elab.Term.elabAsElim.hasTag strict name && !Elab.Term.elabAsElim.hasTag reference translated then
            throw <| IO.userError s!"unmatched elab_as_elim attribute for {name} in {official}"
          if let some (alias, target) := OmegaChecks.InitCompiler.RootNames.aliasFor? translated then
            unless name == target && (aliasExtension.getModuleEntries strict idx).contains (alias, target) &&
                ResolveName.resolveGlobalName strict {} .anonymous [] alias == [(target, [])] do
              throw <| IO.userError s!"missing or ambiguous source alias {alias} for {target} in {owner}"
          roots := roots.insert name expected
        for (alias, target) in aliasExtension.getModuleEntries strict idx do
          let officialAlias := alias.replacePrefix `Omega .anonymous
          let officialTarget := target.replacePrefix `Omega .anonymous
          -- An importing module may add overloads, including a declaration with the alias's
          -- own name. Only candidates exported by this strict root participate in its interface.
          let resolved := (ResolveName.resolveGlobalName reference {} .anonymous [] officialAlias).filter
            fun (candidate, _) => candidate == officialTarget ||
              (strict.getModuleIdxFor? (`Omega ++ candidate)).any fun home =>
                visible.contains strict.header.moduleNames[home]!
          let some originalOwner := reference.getModuleIdx? (counterpart owner)
            | throw <| IO.userError s!"missing owner of alias {alias} in {official}"
          let rootAlias := OmegaChecks.InitCompiler.RootNames.aliasFor? officialTarget == some (alias, target) &&
            strict.header.moduleData[idx]!.constNames.contains target &&
            reference.header.moduleData[originalOwner]!.constNames.contains officialTarget
          unless (rootAlias || (aliasExtension.getModuleEntries reference originalOwner).contains (officialAlias, officialTarget)) &&
              resolved == [(officialTarget, [])] do
            throw <| IO.userError s!"unmatched public alias {alias} for {target} exposed by {port} in {official}"
          let some home := strict.getModuleIdxFor? target | throw <| IO.userError s!"unknown alias target {target}"
          roots := roots.insert target (counterpart strict.header.moduleNames[home]!)
    finally
      -- All returned names come from the strict modules. No official object survives this check.
      unsafe reference.freeRegions
  return roots.toList.toArray

end OmegaChecks.ModuleSurface
