import Lean
import OmegaChecks.InitCompiler.FiniteCollectors
import OmegaChecks.InitInventory.FiniteSliceTypes
import OmegaChecks.InitCompiler.AlternativeProofs
import OmegaChecks.InitCompiler.Dynamic
import OmegaChecks.InitCompiler.GrindPatterns
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.PublicDeclsExt
import Lean.Compiler.IR.CompilerM
import OmegaChecks.InitCompiler.GrindHom
import OmegaChecks.InitCompiler.IntToBitVec
import OmegaChecks.InitCompiler.RootNames
import OmegaChecks.InitCompiler.AutoParam
import OmegaChecks.InitCompiler.StructuralEquations
import OmegaChecks.InitCompiler.NaturalBootstrap
import OmegaChecks.InitCompiler.FloatArray
import OmegaChecks.InitPort.UnsafeImplementation
import OmegaChecks.InitPort.ArraySafety
import OmegaChecks.InitCompiler.Layout
import OmegaChecks.InitCompiler.Proofs
import OmegaChecks.InitCompiler.LoopProjection
import OmegaChecks.InitCompiler.Recursion
import OmegaChecks.InitCompiler.CompilerMarkers
import OmegaChecks.InitCompiler.Translation

/-! Elaborate pinned Init declarations in strict prelude modules. -/

open Lean Parser Elab Command
namespace OmegaChecks.InitCompiler

/-- Compile the pinned coercion prefix descriptors for isolated clients of the strict front end. -/
private def coercionParser (descr : Lean.ParserDescr) : Parser :=
  match descr with
  | .node kind prec (.binary `andthen (.symbol glyph) (.cat category argPrec)) =>
    let p := leadingNode kind prec (symbol glyph >> categoryParser category argPrec)
    {p with fn := fun ctx state =>
      if ctx.env.contains (`Omega ++ kind) then p.fn ctx state
      else state.mkUnexpectedError "coercion notation requires OmegaInit.Coe"}
  | _ => panic! "unexpected pinned coercion parser"

builtin_initialize
  for (name, descr) in [(`coeNotation, coeNotation), (`coeFunNotation, coeFunNotation),
      (`coeSortNotation, coeSortNotation)] do
    addBuiltinLeadingParser `term (`OmegaChecks.InitCompiler ++ name) (coercionParser descr) 1000

/-- Register a pre-order simp rule with Lean's pinned attribute syntax in a prelude module. -/
@[command_parser, builtin_command_parser] def simpPre := leading_parser "port_simp_pre " >> ident
@[builtin_command_elab simpPre] def elabSimpPre : CommandElab := fun stx => do
  let decl : Ident := ⟨stx[1]⟩
  elabCommand (← `(attribute [simp ↓] $decl))

/-- Recover the anonymous unification hint by its registration in the pinned module. -/
@[command_parser, builtin_command_parser] def notHint := leading_parser "port_not_unification_hint"
@[builtin_command_elab notHint] def elabNotHint : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Hints do throwError "expected OmegaInit.Hints"
  let src ← officialEnvironment `Init.Hints
  let idx := (src.getModuleIdx? `Init.Hints).get!
  let #[.global hint] := Meta.unificationHintExtension.ext.getModuleEntries src idx
    | throwError "expected one global unification hint"
  let some (.defnInfo defn) := src.find? hint.val | throwError "missing pinned unification hint"
  let tr := InitKernelPort.translate InitKernelPort.portName
  let name := InitKernelPort.portName hint.val
  liftCoreM <| withExporting do
    Lean.addDecl (.defnDecl {defn with name, type := tr defn.type, value := tr defn.value, all := [name]})
      (forceExpose := true)
    setReducibilityStatus name (getReducibilityStatusCore src hint.val)
    Meta.MetaM.run' <| Meta.addUnificationHint name .global

/-- Register the pinned right-to-left evaluation rule, including Lean's generated inverse. -/
@[command_parser, builtin_command_parser] def cbvEvalReverse := leading_parser "port_cbv_eval_reverse " >> ident
@[builtin_command_elab cbvEvalReverse] def elabCbvEvalReverse : CommandElab := fun stx => do
  let decl : Ident := ⟨stx[1]⟩
  elabCommand (← `(attribute [cbv_eval ←] $decl))

/-- Apply Lean's norm_cast elimination attribute in the strict prelude parser. -/
@[command_parser, builtin_command_parser] def normCastElim := leading_parser "port_norm_cast_elim " >> ident
@[builtin_command_elab normCastElim] def elabNormCastElim : CommandElab := fun stx => do
  let decl : Ident := ⟨stx[1]⟩
  elabCommand (← `(attribute [norm_cast elim] $decl))

private def addFrontendMacro (kind expanderName : Name) : CoreM Unit := do
  let macroFn : Macro ← unsafe evalConstCheck Macro `Lean.Macro expanderName
  macroAttribute.ext.add { key := kind, declName := expanderName, value := macroFn, isBuiltin := false } .global

/-- Install the hosted pretty printers under the names of the strict constants. -/
@[command_parser, builtin_command_parser] def grindPrinters := leading_parser "port_grind_unexpanders"
@[builtin_command_elab grindPrinters] def elabGrindPrinters : CommandElab := fun _ => do
  let owner ← getMainModule
  let (upstream, count) ← match owner with
    | `OmegaInit.Grind.Util => pure (`Init.Grind.Util, 6)
    | `OmegaInit.Grind.Ring.Envelope => pure (`Init.Grind.Ring.Envelope, 1)
    | _ => throwError "expected a Grind printer definition module"
  let source ← pinnedEnvironment #[{module := upstream, importAll := true}]
  let some idx := source.getModuleIdx? upstream | throwError "missing {upstream}"
  let ext := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext
  let entries := ext.ext.getModuleEntries source idx
  unless entries.size == count do throwError "expected {count} pinned printers in {upstream}, found {entries.size}"
  liftCoreM do
    for entry in entries do
      let .global e := entry | throwError "unexpected scoped Grind printer"
      let key := InitKernelPort.portName e.key
      unless (← getEnv).contains key && (← getEnv).contains (InitKernelPort.portName e.declName) do
        throwError "missing strict printer or printed constant for {e.declName}"
      let printer ← IO.ofExcept <| unsafe source.evalConstCheck PrettyPrinter.Unexpander {} `Lean.PrettyPrinter.Unexpander e.declName
      ext.add {key, declName := e.declName, value := printer, isBuiltin := false} .global

private def installPinnedGrammar (src : Environment) (idx : ModuleIdx) (owner : Name) : CoreM Unit := do
  for entry in parserExtension.ext.getModuleEntries src idx do
    let (scope?, rule) := match entry with
      | .global r => (none, r)
      | .scoped ns r => (some (if #[`Init.Internal.Order.Tactic, `Init.Grind.Interactive].contains owner then InitKernelPort.portName ns else ns), r)
    match rule with
    | .category cat ref beh =>
      unless scope?.isNone do throwError "scoped grammar category"
      setEnv (← ofExcept (addParserCategory (← getEnv) cat (InitKernelPort.portName ref) beh))
    | .kind k => modifyEnv (addSyntaxNodeKind · k)
    | .token tk =>
      if let some ns := scope? then modifyEnv fun env => parserExtension.addScopedEntry env ns (.token tk)
      else Parser.addToken tk .global
    | .parser cat parserName prio =>
      let categories := (parserExtension.getState (← getEnv)).categories
      let (leading, parser) ← withoutExporting <| mkParserOfConstant categories parserName
      if let some ns := scope? then
        modifyEnv fun env => parserExtension.addScopedEntry env ns (.parser cat parserName leading parser prio)
      else parserExtension.add (.parser cat parserName leading parser prio) .global

@[command_parser, builtin_command_parser] def frontendSyntax := leading_parser "port_frontend_syntax"

@[builtin_command_elab frontendSyntax] def elabFrontendSyntax : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Tactics do throwError "expected OmegaInit.Tactics"
  liftCoreM <| withExporting do
    AutoParam.install
    let official ← officialEnvironment `Init.Tactics
    let idx := (official.getModuleIdx? `Init.Tactics).get!
    installPinnedGrammar official idx `Init.Tactics
    for (key, action) in AutoParam.tacticMacros do addFrontendMacro key action

/-- Attach the pinned grammar and macro extensions at the upstream tactic module's owner. -/
@[command_parser, builtin_command_parser] def terminationSyntax := leading_parser "port_termination_tactics"

@[builtin_command_elab terminationSyntax] def elabTerminationSyntax : CommandElab := fun _ => do
  let owner ← getMainModule
  let array := owner == `OmegaInit.Data.Array.Mem
  unless array || owner == `OmegaInit.WFTactics do throwError "expected a termination tactic module"
  let rules := if array then AutoParam.arrayHandlers else AutoParam.wellFoundedHandlers
  let original := owner.replacePrefix `OmegaInit `Init
  let ref ← pinnedEnvironment #[{module := original}] .exported
  let idx := (ref.getModuleIdx? original).get!
  liftCoreM do
    for entry in parserExtension.ext.getModuleEntries ref idx do
      match entry with
      | .global (.token tk) => Parser.addToken tk .global
      | .global (.kind kind) => modifyEnv fun env => addSyntaxNodeKind env kind
      | .global (.parser category name priority) =>
        unless category == `tactic && AutoParam.terminationParsers.contains name do
          throwError "unexpected pinned termination parser {name}"
        let (leading, p) ← mkParserOfConstant (parserExtension.getState (← getEnv)).categories name
        parserExtension.add (.parser category name leading p priority) .global
      | _ => throwError "unexpected scoped termination syntax"
    for (kind, action) in rules do addFrontendMacro kind action

/-- Preserve the compiler phase of the structure generated for syntax categories. -/
@[command_parser, builtin_command_parser] def categoryMeta := leading_parser "port_notation_category_meta"
@[builtin_command_elab categoryMeta] def elabCategoryMeta : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Notation do throwError "expected OmegaInit.Notation"
  let src ← officialEnvironment `Init.Notation
  liftCoreM <| withExporting do
    for n in #[`Lean.Parser.Category, `Lean.Parser.Category.mk, `Lean.Parser.Category.ctorIdx] do
      let target := InitKernelPort.portName n
      unless isMarkedMeta src n && (← getEnv).contains target do throwError "expected pinned meta declaration {n}"
      modifyEnv (markMeta · target)
    let some idx := src.getModuleIdx? `Init.Notation | throwError "missing notation module"
    for entry in parserExtension.ext.getModuleEntries src idx do
      if let .global (.category `rawStx ref behavior) := entry then
        setEnv (← ofExcept (addParserCategory (← getEnv) `rawStx (InitKernelPort.portName ref) behavior))

/-- Install the upstream grammar in its declaration order, including its quotation
parser, while its term macros refer to the strict relations. -/
@[command_parser, builtin_command_parser] def binderPredicates := leading_parser ("port_binder_predicates" <|> "port_rcases_syntax" <|> "port_extra_tactic_syntax" <|> "port_conv_syntax" <|> "port_extra_notation" <|> "port_polymorphic_range_syntax" <|> "port_index_syntax" <|> "port_control_syntax" <|> "port_array_literal_syntax" <|> "port_list_literal_syntax" <|> "port_meta_syntax" <|> "port_guard_syntax" <|> "port_try_syntax" <|> "port_macro_trace_syntax" <|> "port_cbv_simproc_syntax" <|> "port_order_tactic_syntax" <|> "port_simproc_syntax" <|> "port_sym_syntax" <|> "port_grind_grammar" <|> "port_grind_annotated_syntax")
@[builtin_command_elab binderPredicates] def elabBinderPredicates : CommandElab := fun stx => do
  let current ← getMainModule
  let owner := match stx[0].getAtomVal with
    | "port_grind_grammar" => match current with
      | `OmegaInit.Grind.Propagator => `Init.Grind.Propagator
      | `OmegaInit.Grind.Lint => `Init.Grind.Lint
      | `OmegaInit.Grind.Attr => `Init.Grind.Attr
      | `OmegaInit.Grind.Interactive => `Init.Grind.Interactive
      | _ => `Init.Grind.Tactics
    | "port_sym_syntax" => if current == `OmegaInit.Sym.Simp.SimprocDSL then `Init.Sym.Simp.SimprocDSL else `Init.Sym.DSimp.DSimprocDSL
    | "port_grind_annotated_syntax" => `Init.Grind.Annotated
    | "port_simproc_syntax" => `Init.Simproc
    | "port_order_tactic_syntax" => `Init.Internal.Order.Tactic
    | "port_cbv_simproc_syntax" => `Init.CbvSimproc
    | "port_macro_trace_syntax" => `Init.MacroTrace
    | "port_try_syntax" => `Init.Try
    | "port_guard_syntax" => `Init.Guard
    | "port_meta_syntax" => `Init.Meta
    | "port_polymorphic_range_syntax" => `Init.Data.Range.Polymorphic.PRange
    | "port_index_syntax" => `Init.GetElem
    | "port_control_syntax" => `Init.Control.Basic
    | "port_array_literal_syntax" => `Init.Data.Array.Basic
    | "port_list_literal_syntax" => `Init.Data.List.Notation
    | "port_binder_predicates" => `Init.BinderPredicates
    | "port_rcases_syntax" => `Init.RCases
    | "port_conv_syntax" => `Init.Conv
    | "port_extra_notation" => `Init.NotationExtra
    | _ => `Init.TacticsExtra
  unless (← getMainModule) == owner.replacePrefix `Init `OmegaInit do throwError "incorrect grammar module"
  let src ← officialEnvironment owner
  let some idx := src.getModuleIdx? owner | throwError "missing pinned grammar module"
  liftCoreM do
    installPinnedGrammar src idx owner
    if owner == `Init.Grind.Propagator then
      addFrontendMacro AutoParam.grindPropagatorMacro.1 AutoParam.grindPropagatorMacro.2
    if owner == `Init.Grind.Interactive then
      for (kind, action) in AutoParam.interactiveGrindMacros do addFrontendMacro kind action
    if owner == `Init.Grind.Tactics then
      GrindPatterns.installSymbolPriorities src idx
      addFrontendMacro AutoParam.constructiveGrindMacro.1 AutoParam.constructiveGrindMacro.2
    if owner == `Init.Simproc then
      for (kind, action) in AutoParam.simprocMacros do addFrontendMacro kind action
    if owner == `Init.CbvSimproc then
      for (kind, action) in AutoParam.cbvSimprocMacros do addFrontendMacro kind action
    if owner == `Init.MacroTrace then
      addFrontendMacro `Lean.«termMacro.trace[_]_» `OmegaChecks.InitCompiler.HostedInterpolation.expandTrace
    if owner == `Init.Try then
      for (kind, action) in AutoParam.tryMacros do addFrontendMacro kind action
      for pair in Parser.Tactic.Doc.tacticAlternativeExt.getModuleEntries src idx do
        modifyEnv (Parser.Tactic.Doc.tacticAlternativeExt.addEntry · pair)
      let name := `Lean.Try.markerUnexpander
      let printer : PrettyPrinter.Unexpander ← unsafe evalConstCheck PrettyPrinter.Unexpander `Lean.PrettyPrinter.Unexpander name
      PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.add
        { key := `Omega.Lean.Try.Marker, declName := name, value := printer, isBuiltin := false } .global
    if owner == `Init.Meta then
      for (kind, action) in AutoParam.metaMacros do addFrontendMacro kind action
    if let some rules := AutoParam.operatorRules? owner then
      for (kind, _, action) in rules do addFrontendMacro kind action
    if owner == `Init.Control.Basic then
      for (key, action) in AutoParam.controlPrinters do
        let printer ← unsafe evalConstCheck PrettyPrinter.Unexpander `Lean.PrettyPrinter.Unexpander action
        PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.add
          {key := InitKernelPort.portName key, declName := action, value := printer, isBuiltin := false} .global
    if owner == `Init.Data.Array.Basic then
      addFrontendMacro AutoParam.arrayLiteralMacro.1 AutoParam.arrayLiteralMacro.2
    if owner == `Init.Data.List.Notation then
      addFrontendMacro AutoParam.listLiteralMacro.1 AutoParam.listLiteralMacro.2
    if owner == `Init.Conv then
      for (kind, action) in AutoParam.convMacros do addFrontendMacro kind action
    if owner == `Init.NotationExtra then
      for (kind, action) in AutoParam.notationExtraMacros do addFrontendMacro kind action
    if owner == `Init.TacticsExtra then
      for (kind, action) in AutoParam.extraTacticMacros do addFrontendMacro kind action
    if owner != `Init.BinderPredicates then return
    for (kind, action) in AutoParam.binderActions do
      let key := if kind == `Lean.«term∀__,_» || kind == `Lean.«term∃__,_» then kind
        else `Lean.«termSatisfies_binder_pred%__»
      addFrontendMacro key action

/-- Install the strict term grammar and expanders at the pinned notation's lexical owner. -/
@[command_parser, builtin_command_parser] def sliceSyntax := leading_parser
  ("port_subarray_syntax" <|> "port_legacy_range_syntax")

@[command_parser, builtin_command_parser] def polymorphicRangeSyntax := leading_parser "port_polymorphic_range_index_tactic"

@[builtin_command_elab polymorphicRangeSyntax] def elabPolymorphicRangeSyntax : CommandElab := fun _ => do
  let owner ← getMainModule
  let some (_, _, expanderName) := AutoParam.polymorphicRangeMacros.find? (·.1 == owner)
    | throwError "unexpected polymorphic range tactic owner"
  liftCoreM <| addFrontendMacro AutoParam.indexTactic expanderName

@[builtin_command_elab sliceSyntax] def elabSliceSyntax : CommandElab := fun stx => do
  let subarray := stx[0].getAtomVal == "port_subarray_syntax"
  let owner := if subarray then `OmegaInit.Data.Array.Subarray else `OmegaInit.Data.Range.Basic
  unless (← getMainModule) == owner do throwError "expected {owner}"
  let (frontend, rules) := if subarray then (`OmegaChecks.InitCompiler.SubarraySyntax, AutoParam.sliceNotations)
    else (`OmegaChecks.InitCompiler.RangeSyntax, AutoParam.rangeNotations)
  liftCoreM do
    for (kind, parser, expander) in rules do
      let parserName := frontend ++ parser
      unless (← getEnv).contains kind do throwError "missing syntax description {kind}"
      let categories := (parserExtension.getState (← getEnv)).categories
      let (leading, parser) ← mkParserOfConstant categories parserName
      unless leading != subarray do throwError "incorrect parser position at {kind}"
      for tk in parser.info.collectTokens [] do Parser.addToken tk .global
      modifyEnv fun env => addSyntaxNodeKind env kind
      parserExtension.add (.parser `term parserName leading parser 1000) .global
      addFrontendMacro kind (frontend ++ expander)
    unless subarray do addFrontendMacro `tacticGet_elem_tactic_extensible AutoParam.rangeBound

/-- Register array permutation syntax only inside the array namespace's scoped grammar. -/
@[command_parser, builtin_command_parser] def permSyntax := leading_parser ("port_array_perm_syntax" <|> "port_vector_perm_syntax")

@[builtin_command_elab permSyntax] def elabPermSyntax : CommandElab := fun stx => do
  let vector := stx[0].getAtomVal == "port_vector_perm_syntax"
  let scope := if vector then `Omega.Vector else `Omega.Array
  let owner := if vector then `OmegaInit.Data.Vector.Perm else `OmegaInit.Data.Array.Perm
  unless (← getMainModule) == owner do throwError "expected {owner}"
  let kind := scope ++ `«term_~_»
  let frontend := `OmegaChecks.InitCompiler.ArrayPermSyntax
  let parserName := frontend ++ (if vector then `vectorPermutation else `permutation)
  liftCoreM do
    let (leading, p) ← mkParserOfConstant (parserExtension.getState (← getEnv)).categories parserName
    if leading then throwError "expected a trailing permutation parser"
    for token in p.info.collectTokens [] do
      modifyEnv fun env => parserExtension.addScopedEntry env scope (.token token)
    modifyEnv fun env => addSyntaxNodeKind env kind
    modifyEnv fun env => parserExtension.addScopedEntry env scope (.parser `term parserName leading p 1000)
    let expand := frontend ++ (if vector then `vectorExpand else `expand)
    let macroFn : Macro ← unsafe evalConstCheck Macro `Lean.Macro expand
    modifyEnv fun env => macroAttribute.ext.addScopedEntry env scope
      { key := kind, declName := expand, value := macroFn, isBuiltin := false }
    let unexpand := frontend ++ (if vector then `vectorUnexpand else `unexpand)
    let printer : PrettyPrinter.Unexpander ← unsafe evalConstCheck PrettyPrinter.Unexpander `Lean.PrettyPrinter.Unexpander unexpand
    modifyEnv fun env => PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.addScopedEntry env scope
      { key := scope ++ `Perm, declName := unexpand, value := printer, isBuiltin := false }

@[command_parser, builtin_command_parser] def physicalNaturals := leading_parser "port_kernel_naturals"
@[builtin_command_elab physicalNaturals] def elabPhysicalNaturals : CommandElab := fun _ => installNaturalBootstrap

@[command_parser, builtin_command_parser] def physicalDivision := leading_parser "port_kernel_division_code " >> ident
@[builtin_command_elab physicalDivision] def elabPhysicalDivision : CommandElab := fun stx =>
  liftCoreM <| installDivisionCode stx[1].getId

open Compiler.LCNF in
private def installCompiledCode (compiled : Environment) (name : Name) : CoreM Unit := do
  let original ← getEnv
  -- Reattach generated code in backend order, including recursive workers and lifted closures.
  let names := (declOrderExt.getState compiled).1.reverse.toArray.filter fun n =>
    !(declOrderExt.getState original).2.contains n

  unless names.contains name do throwError m!"no executable code generated for {name}"
  modifyEnv fun env => PersistentEnvExtension.modifyState noncomputableExt env fun (entries, marked) =>
    (entries.filter (· != name), marked.erase name)
  for n in names do
    if let some decl := baseExt.getState compiled |>.find? n then modifyEnv (saveBaseDeclCore · decl)
    if let some decl := monoExt.getState compiled |>.find? n then modifyEnv (saveMonoDeclCore · decl)
    if let some decl := impureExt.getState compiled |>.find? n then modifyEnv (saveImpureDeclCore · decl)
    if let some ir := IR.declMapExt.getState compiled |>.find? n then modifyEnv (IR.declMapExt.addEntry · ir)
    if isDeclPublic compiled n then modifyEnv (setDeclPublic · n)
    modifyEnv (recordFinalImpureDecl · n)

/-- Keep both the opaque logic interface and its checked, representation-preserving implementation. -/
@[command_parser, builtin_command_parser] def portSyntaxArrayConversion := leading_parser
  "port_syntax_array_conversion " >> ident

open InitPort in
@[builtin_command_elab portSyntaxArrayConversion] def elabPortSyntaxArrayConversion : CommandElab := fun stx => do
  let api := stx[1].getId
  let impl := api.appendAfter "Impl"
  unless (← getMainModule) == `OmegaInit.Prelude && SyntaxArray.supported impl do
    throwError "expected a Prelude syntax array conversion"
  let src ← officialEnvironment `Init.Prelude
  let some (.opaqueInfo opaqueApi) := src.find? api | throwError "expected an opaque conversion"
  let some (.defnInfo native) := src.find? impl | throwError "expected a native implementation"
  let models ← importModules #[{module := `OmegaChecks.InitPort.SyntaxArray, importAll := true}] {} (level := .private)
  let some (.defnInfo model) := models.find? (`OmegaChecks.InitPort.Alternatives ++ impl)
    | throwError "missing per-index syntax conversion"
  SyntaxArray.check models native model.value
  let tr := InitKernelPort.translate InitKernelPort.portName
  let strictImpl := InitKernelPort.portName impl
  let strictApi := InitKernelPort.portName api
  liftCoreM do
    let defn := {native with name := strictImpl, type := tr native.type, value := tr model.value, all := [strictImpl]}
    unless UnsafeImplementation.isImplementation (.defnInfo defn) do throwError "unrecognized syntax array model"
    withoutExporting do
      Lean.addDecl (.defnDecl defn)
      setReducibilityStatus strictImpl (getReducibilityStatusCore src impl)
    withExporting do
      Lean.addDecl (.opaqueDecl {opaqueApi with name := strictApi, type := tr opaqueApi.type, value := tr opaqueApi.value, all := [strictApi]})
      for n in [impl, api] do
        let target := InitKernelPort.portName n
        let symbol := n.mangle "omega_word_"
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all symbol]⟩)
        withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
        discard <| SyntaxArray.wrapper src (← getEnv) target symbol

/-- Preserve the pinned unsafe visibility of pointer observations and the sharing
factory reader. The allocator implementations have a checked logical reference. -/
@[command_parser, builtin_command_parser] def portSharingOperation := leading_parser
  "port_sharing_operation " >> ident

open InitPort in
@[builtin_command_elab portSharingOperation] def elabPortSharingOperation : CommandElab := fun stx => do
  let n := stx[1].getId
  let addr := n == `ptrAddrUnsafe
  let owner := if addr then `Init.Util else LogicalHandle.shareFactory.owner
  unless (← getMainModule) == owner.replacePrefix `Init `OmegaInit do throwError "unexpected sharing operation owner"
  let src ← officialEnvironment owner
  let some ci := src.find? n | throwError "missing sharing operation"
  unless src.getModuleIdxFor? n == src.getModuleIdx? owner && ci.isUnsafe do throwError "expected the pinned unsafe implementation"
  let target := InitKernelPort.portName n
  let tr := InitKernelPort.translate InitKernelPort.portName
  liftCoreM do
    let entry ← match ci with
      | .opaqueInfo d =>
        let (expected, symbol) ← if addr then pure ("lean_ptr_addr", "omega_word_ptrAddrUnsafe")
          else if n == `ShareCommon.Object.eq then pure ("lean_sharecommon_eq", "lean_sharecommon_eq")
          else if n == `ShareCommon.Object.hash then pure ("lean_sharecommon_hash", "omega_share_common_object_hash")
          else throwError "unexpected opaque sharing operation"
        unless getExternNameFor src `c n == some expected do throwError "unexpected native sharing observation"
        withExporting do Lean.addDecl (.opaqueDecl {d with name := target, type := tr d.type, value := tr d.value, all := [target]})
        pure (some symbol)
      | .defnInfo d =>
        let (body, symbol) ← if n == LogicalHandle.factoryGet then do
            let model ← LogicalHandle.templates LogicalHandle.shareFactory (← importModules #[{module := `OmegaChecks.InitPort.LogicalHandle, importAll := true}] {} (level := .private))
            let some reader := model.reader | throwError "missing factory reader"
            unless LogicalHandle.isFactoryGet ci false && LogicalHandle.factoryGetABI src do throwError "unexpected factory getter"
            pure (reader, some (n.mangle "l_"))
          else if let some api := LogicalHandle.implementation? n then do
            let reference := mkConst api.allocator (d.levelParams.map Level.param)
            LogicalHandle.checkImplementation api src d reference
            pure (reference, none)
          else if [`ShareCommon.Object.ptrEq, `ShareCommon.Object.ptrHash].contains n then
            pure (d.value, none)
          else throwError "unexpected sharing implementation"
        let defn := {d with name := target, type := tr d.type, value := tr body, all := [target]}
        -- Inference on the pinned reader borrows its argument. Use that annotation only
        -- while generating code so its public kernel signature stays byte-for-byte intact.
        let compiled ← if n == LogicalHandle.factoryGet then do
          let .forallE x domain result bi := defn.type | throwError "expected a unary factory reader"
          let e ← withoutModifyingEnv do
            withoutExporting do Lean.addDecl (.defnDecl {defn with type := .forallE x (markBorrowed domain) result bi})
            withExporting do
              modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all (n.mangle "l_")]⟩)
              withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
            getEnv
          pure (some e)
        else pure none
        withoutExporting do
          Lean.addDecl (.defnDecl defn)
          setReducibilityStatus target (getReducibilityStatusCore src n)
        if let some e := compiled then
          installCompiledCode e target
        pure symbol
      | _ => throwError "expected a sharing definition"
    withExporting do
      if let some symbol := entry then
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all symbol]⟩)
      unless n == LogicalHandle.factoryGet do
        withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)

private def compileStructuralEquation (name : Name) (tmp : DefinitionVal) : CoreM Unit := do
  -- Lean uses this reserved name for executable recursive equations. The safe one-step
  -- definition can call the already checked total function. Its environment is disposable.
  let compiled ← withoutModifyingEnv do
    modifyEnv (noncomputableExt.modifyState · (·.erase name))
    Lean.addDecl (.defnDecl tmp) (forceExpose := true)
    -- ToLCNF uses the pinned erasure marker to infer the types of nested proofs.
    -- The checked equation precedes it and only compiler extensions are retained.
    let pinned ← officialEnvironment `Init.Prelude
    let some (.axiomInfo marker) := pinned.find? `lcProof | throwError "missing pinned proof erasure marker"
    unless marker.isUnsafe && !(← getEnv).contains marker.name do throwError "unexpected proof erasure marker"
    Lean.addDecl (.axiomDecl marker)
    withOptions (fun o => (Elab.async.set o false).setBool `compiler.postponeCompile false) do
      Lean.compileDecls #[name] (logErrors := true)
    return ← getEnv
  installCompiledCode compiled name

/-- Compile the two foundational fixpoints from their checked, terminating unfoldings. -/
@[command_parser, builtin_command_parser] def wellFoundedCode := leading_parser "port_well_founded_fix_code"

@[builtin_command_elab wellFoundedCode] def elabWellFoundedCode : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.WF do throwError "expected OmegaInit.WF"
  liftCoreM <| withExporting do
    for n in [`Omega.WellFounded.fixF, `Omega.WellFounded.fix] do
      let .defnInfo d ← getConstInfo n | throwError "missing strict fixpoint {n}"
      let env ← getEnv
      let body ← Meta.MetaM.run' <| fixpointBody env d (n.appendAfter "_eq")
      let name := Compiler.mkUnsafeRecName n
      compileStructuralEquation n {d with name, all := [name], value := body, safety := .safe}

@[command_parser, builtin_command_parser] def quotientInterfaces := leading_parser "port_quotient_interfaces"
@[builtin_command_elab quotientInterfaces] def elabQuotientInterfaces : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Prelude do throwError "expected OmegaInit.Prelude"
  let pinned ← officialEnvironment `Init.Prelude
  liftCoreM <| withExporting do
    for name in RootNames.quotientPrimitives do
      let wrapper := RootNames.quotientInterface (← getConstInfo name)
      Lean.addDecl (.defnDecl wrapper) (forceExpose := true)
      unless name == `Quot.mk || name == `Quot.lift do continue
      let compiled ← withoutModifyingEnv do
        -- Lean's compiler erases this internal inverse when it lowers Quot.lift.
        -- Only the resulting executable code is exported from the temporary environment.
        let some (.axiomInfo inverse) := pinned.find? `Quot.lcInv
          | throwError "missing pinned quotient compiler primitive"
        unless inverse.isUnsafe do throwError "unexpected quotient compiler primitive"
        Lean.addDecl (.axiomDecl inverse)
        withOptions (fun o => (Elab.async.set o false).setBool `compiler.postponeCompile false) do
          Lean.compileDecls #[wrapper.name] (logErrors := true)
        return ← getEnv
      installCompiledCode compiled wrapper.name

private def omegaName (n : Name) := if RootNames.usesRoot n then n else `Omega ++ n

/-- In the loop law the caller supplies well-foundedness for the very same callback.
Use the terminating projection at that occurrence, as in the kernel port. -/
private def loopLawType (src : Environment) (type : Expr) : CoreM Expr := do
  let alias := OmegaChecks.InitPort.LawfulLoop.publicForIn
  let referenceEnv ← OmegaChecks.InitPort.LawfulLoop.withReference src alias
  let rewrite := Meta.transform type (pre := fun e => do
    if let some term ← OmegaChecks.InitPort.LawfulLoop.publicCall? e then return .done term
    return .continue)
  let checked ← (rewrite.run' |>.toIO' {fileName := "<iterator loop law>", fileMap := default} {env := referenceEnv})
  unless checked.getUsedConstants.contains alias && (Kernel.check referenceEnv {} checked).isOk &&
      Kernel.isDefEqGuarded referenceEnv {} type checked do throwError "the terminating projection changes the loop law"
  pure (InitKernelPort.translate InitKernelPort.portName checked)

private def sourceGroup (src : Environment) (owner name : Name)
    (translateType : Expr → CoreM Expr := fun e => ofExcept (translateProofTerm src e)) :
    CoreM (Declaration × Array Name) := do
  let some (.inductInfo target) := src.find? name | throwError "{name} is not an official inductive"
  let mut types := []
  let mut ctors := #[]
  for n in target.all do
    let some idx := src.getModuleIdxFor? n | throwError "missing owner for {n}"
    unless src.header.moduleNames[idx]! == owner do throwError "{n} does not belong to {owner}"
    let some (.inductInfo i) := src.find? n | throwError "invalid inductive group"
    if i.isUnsafe || i.numNested != 0 then throwError "unsupported unsafe or nested inductive {n}"
    let fields ← i.ctors.mapM fun c => do
      let some (.ctorInfo val) := src.find? c | throwError "missing constructor {c}"
      let type ← if c == `Std.LawfulIteratorLoop.mk then loopLawType src val.type
        else translateType val.type
      return {name := InitKernelPort.portName c, type := AutoParam.annotate c type : Constructor}
    ctors := ctors ++ fields.toArray.map (·.name)
    types := {name := InitKernelPort.portName n, type := ← translateType i.type, ctors := fields} :: types
  return (.inductDecl target.levelParams target.numParams types.reverse false, ctors)

/-- The equation compiler can place a generated proof under the original function even when
a nested worker consumes it. Follow only its own implementation declarations. -/
private partial def referencesHelper (src : Environment) (root target : Name) (pending : List Name)
    (visited : NameSet := {}) : Bool :=
  match pending with
  | [] => false
  | name :: rest => Id.run do
    if name == target then return true
    if visited.contains name then return referencesHelper src root target rest visited
    let used := (src.find? name >>= (·.value? (allowOpaque := true))).map (·.getUsedConstants)
    let localNames := (used.getD #[]).toList.filter root.isPrefixOf
    return referencesHelper src root target (localNames ++ rest) (visited.insert name)

private def officialDeclaration (stx : Syntax) (arrayAlternative := false) : CommandElabM (Environment × ConstantInfo) := do
  let moduleName ← getMainModule
  unless moduleName.getRoot == `OmegaInit do throwError "expected an OmegaInit module"
  let owner := moduleName.replacePrefix `OmegaInit `Init
  let src ← officialEnvironment owner
  let name := stx.getId
  if isPrivateName name || name.hasMacroScopes then
    throwErrorAt stx "expected a public declaration"
  let some idx := src.getModuleIdx? owner | throwErrorAt stx "missing upstream module {owner}"
  -- An elaborator-generated theorem can occur in more than one owner.
  let site := if src.getModuleIdxFor? name == some idx then src.find? name
    else src.header.moduleData[idx.toNat]!.constants.find? (·.name == name)
  let some info := site
    | throwErrorAt stx "expected a declaration from {owner}"
  if name.isInternalOrNum then
    let parent := name.getPrefix
    let structureName := parent.getPrefix
    let field := parent.replacePrefix structureName .anonymous
    let fieldDefault := (getStructureInfo? src structureName).isSome &&
      (getStructureFieldsFlattened src structureName false).contains field &&
      (getEffectiveDefaultFnForField? src structureName field == some name ||
       getAutoParamFnForField? src structureName field == some name)
    let flatCtor := (getStructureInfo? src structureName).isSome &&
      mkFlatCtorOfStructCtorName (getStructureCtor src structureName).name == name
    let sizeInstance := parent ++ `_sizeOf_inst
    let registeredSize := (Meta.instanceExtension.ext.getModuleEntries src idx).any fun
      | .global entry => entry.globalName? == some sizeInstance
      | .scoped .. => false
    let sizeHelper := registeredSize && (referencesHelper src parent name [sizeInstance] ||
      match src.find? parent with
      | some (.inductInfo family) => family.ctors.any fun ctor =>
        let spec := ctor ++ `sizeOf_spec
        src.getModuleIdxFor? spec == some idx && referencesHelper src parent name [spec]
      | _ => false)
    let typeDependency := (src.find? parent).any fun decl => decl.type.getUsedConstants.contains name
    let constructorDependency := match src.find? parent with
      | some (.inductInfo family) => family.ctors.any fun ctor =>
          (src.find? ctor).any fun decl => decl.type.getUsedConstants.contains name
      | _ => false
    let equation := parent ++ `eq_def
    let equationOperand := src.getModuleIdxFor? equation == some idx &&
      (src.find? equation).any fun decl => decl.type.getUsedConstants.contains name
    let usedByDefault := (getStructureInfo? src parent).isSome &&
      (getStructureFieldsFlattened src parent false).any fun f =>
        (getEffectiveDefaultFnForField? src parent f).any fun d => referencesHelper src parent name [d]
    let unaryEquation := Id.run do
      let .str (.str original "_unary") suffix := name | return false
      let wrapper := .str original suffix
      return src.getModuleIdxFor? wrapper == some idx &&
        referencesHelper src original name [wrapper]
    let sparseElse := name == parent ++ `else_eq && isSparseCasesOn src parent &&
      info.isTheorem && info.type.getUsedConstants.contains parent
    let simpEquation := match name with
      | .str _ suffix => suffix.startsWith "_simp_" && info.isTheorem &&
          (info.value? (allowOpaque := true)).any (fun proof => proof.getUsedConstants.contains parent)
      | _ => false
    let smartUnfold := name == Meta.mkSmartUnfoldingNameFor parent &&
      src.getModuleIdxFor? parent == some idx && (src.find? parent).any fun d => d.type.equal info.type
    let registeredMacro := (macroAttribute.ext.ext.getModuleEntries src idx).any fun
      | .global entry | .scoped _ entry => entry.declName == name
    unless registeredMacro || smartUnfold || simpEquation || sparseElse || fieldDefault || flatCtor || sizeHelper || typeDependency || constructorDependency || equationOperand || usedByDefault || unaryEquation ||
        ((src.find? parent).isSome && referencesHelper src parent name [parent]) do
      throwErrorAt stx "expected an official implementation dependency"
  if info.isAxiom || (info.isUnsafe && !(arrayAlternative && InitPort.ArraySafety.isOriginal info false)) || info.isPartial then throwErrorAt stx "inadmissible declaration"
  return (src, info)

/-- Restore the pinned simp unfolding entries. Named equations are registered separately. -/
@[command_parser, builtin_command_parser] def portSimpUnfolding := leading_parser "port_simp_unfolding " >> ident

@[builtin_command_elab portSimpUnfolding] def elabPortSimpUnfolding : CommandElab := fun stx => do
  let (src, info) ← officialDeclaration stx[1]
  let owner := (← getMainModule).replacePrefix `OmegaInit `Init
  let idx := (src.getModuleIdx? owner).get!
  let target := omegaName info.name
  let env ← getEnv
  unless env.contains target do throwError "missing strict simp definition {target}"
  let simp := Meta.simpExtension
  for e in simp.ext.getModuleEntries src idx do
    match e with
    | .global (.toUnfold n) => if n == info.name then simp.add (.toUnfold target) .global
    | .global (.toUnfoldThms n thms) =>
      if n == info.name then
        let eqs := thms.map omegaName
        unless eqs.all env.contains do throwError "missing strict unfolding equations for {target}"
        simp.add (.toUnfoldThms target eqs) .global
    | _ => pure ()

private def sourceValue (src : Environment) (value : Expr) (proofs : Syntax) : CoreM Expr := do
  if proofs.isNone then return ← ofExcept (translateProofTerm src value)
  let names := proofs[1].getSepArgs.map Syntax.getId
  withoutExporting do
    ofExcept (translateWithPrivateProofs src (← getEnv) (← getMainModule) value names)

private def sourceType (src : Environment) (type : Expr) (keepPrivate : Bool) : CoreM Expr := do
  match translateProofTerm src type with
  | .ok value => pure value
  | .error reason =>
    unless keepPrivate do throwError "{reason}"
    pure (InitKernelPort.translate InitKernelPort.portName type)

/-- The compiler emits reflexive comparisons of closed bit masks in sparse matchers.
Use the arithmetic characterization when a strict port seals its bitwise implementation. -/
private def sparseMatcherBody (source : Environment) (body : Expr) (keepPrivate := false) : CoreM Expr := do
  let rules ← officialEnvironment `OmegaChecks.InitCompiler.ProofRules
  let some (.thmInfo bit) := rules.find? ``ProofRules.constructorBit
    | throwError "missing sparse constructor mask proof"
  let expanded ← if keepPrivate then pure body else
    (Meta.deltaExpand body isPrivateName (allowOpaque := true)).toIO'
      {fileName := "<sparse matcher>", fileMap := default} {env := source}
  let candidate := expanded.replace fun term => do
    let value ← if term.isAppOfArity `Nat.ne_of_beq_eq_false 3 then some (mkConst `Bool.false)
      else if term.isAppOfArity `Nat.eq_of_beq_eq_true 3 then some (mkConst `Bool.true) else none
    let args := term.getAppArgs
    let mask := args[0]!
    guard (mask.isAppOfArity `Nat.land 2 && mask.appArg!.isAppOfArity `Nat.shiftRight 2)
    guard (Kernel.isDefEqGuarded source {} mask.appFn!.appArg! (mkNatLit 1) &&
      Kernel.isDefEqGuarded source {} args[1]! (mkNatLit 1))
    let shift := mask.appArg!.getAppArgs
    guard (shift.all (fun e => e matches .lit (.natVal _)))
    return mkApp term.appFn! (mkApp4 bit.value shift[0]! shift[1]! value args[2]!)
  let comparison ← if source.contains `Nat.one_and_eq_mod_two && source.contains `Nat.shiftRight_eq_div_pow then
      pure source
    else
      let pinned := (← getMainModule).replacePrefix `OmegaInit `Init
      pinnedEnvironment #[{module := pinned, importAll := true},
        {module := `OmegaChecks.InitCompiler.ProofRules, importAll := true}]
  unless (Kernel.check comparison {} candidate).isOk && Kernel.isDefEqGuarded comparison {} candidate body do
    throwError "constructor mask proof differs from the pinned matcher"
  if keepPrivate then return InitKernelPort.translate InitKernelPort.portName candidate
  ofExcept (translateProofTerm source candidate)

private def checkedAlternative (owner name : Name) (isProof : Bool) : CommandElabM (Environment × ConstantInfo × Expr) := do
  let scope := `OmegaChecks.InitPort.Alternatives
  unless scope.isPrefixOf owner do throwError "expected a constructive implementation module"
  let model ← officialEnvironment owner
  let target := scope ++ name
  let some alt := model.find? target | throwError "missing constructive implementation {target}"
  unless alt.isTheorem == isProof && !alt.isUnsafe && !alt.isPartial &&
      model.getModuleIdxFor? target == model.getModuleIdx? owner do throwError "unexpected implementation {target}"
  let value ← match alt with
    | .thmInfo th => pure th.value
    | .defnInfo d => pure d.value
    | _ => throwError "expected a definition or theorem body for {target}"
  let localHelper := fun n => (isPrivateName n || scope.isPrefixOf n) && (model.getModuleIdxFor? n).any fun i =>
    scope.isPrefixOf model.header.moduleNames[i]!
  let body ← (Meta.deltaExpand value localHelper (allowOpaque := true)).toIO'
    {fileName := "<constructive implementation>", fileMap := default} {env := model}
  return (model, alt, body)

private initialize namedProofs : IO.Ref (NameMap (NameMap ConstantInfo)) ← IO.mkRef {}

/-- Keep pinned proof names when a constructive implementation calls another ported proof.
The caller has already checked the alternative's kind and owning module. -/
private def namedAlternativeProof? (source destination : Environment) (owner : Name)
    (info : ConstantInfo) (type : Expr) : CommandElabM (Option Expr) := do
  let index ← match (← namedProofs.get).find? owner with
    | some index => pure index
    | none => do
      let original := (← getMainModule).replacePrefix `OmegaInit `Init
      let model ← pinnedEnvironment #[{module := owner, importAll := true}, {module := original, importAll := true}]
      let index ← OmegaChecks.InitPort.alternativesIn model
      namedProofs.modify (·.insert owner index)
      pure index
  let some raw := OmegaChecks.InitPort.alternativeBody? index info | return none
  let check := fun candidate =>
    let term := InitKernelPort.translate InitKernelPort.portName candidate
    match Kernel.check destination {} term with
    | .ok actual => if Kernel.isDefEqGuarded destination {} actual type then some term else none
    | .error _ => none
  if let some verified := check raw then return some verified
  let rules ← loadConstructiveRules
  let candidate := constructiveCasts source raw rules true
  if let some verified := check candidate then return some verified
  let final ← decidableProof source candidate rules
  return check final

/-- Keep the pinned type up to conversion when a proof term in a dependent index
refers to a proposition equality absent from the strict environment. -/
private def namedAlternativeType (src target : Environment) (type : Expr) : CommandElabM Expr := do
  let literal := InitKernelPort.translate InitKernelPort.portName type
  if (Kernel.check target {} literal).isOk then return literal
  let rules ← loadConstructiveRules
  let candidate ← decidableProof src (constructiveCasts src type rules true) rules
  unless (Kernel.check src {} candidate).isOk && Kernel.isDefEqGuarded src {} candidate type do
    throwError "the constructive indices do not have the pinned type"
  return InitKernelPort.translate InitKernelPort.portName candidate

/-- Keep the pinned opaque kernel value and compile the original partial recursion. -/
@[command_parser, builtin_command_parser] def portPartialDefinition := leading_parser
  "port_partial_definition " >> ident

@[builtin_command_elab portPartialDefinition] def elabPortPartialDefinition : CommandElab := fun stx => do
  let (src, .opaqueInfo d) ← officialDeclaration stx[1] | throwError "expected an opaque partial definition"
  let name := omegaName d.name
  let tr := InitKernelPort.translate InitKernelPort.portName
  let target := {d with name, type := tr d.type, value := tr d.value, all := [name]}
  let some code := pinnedPartialCode? src (.opaqueInfo target)
    | throwError "missing the original compiler recursion for {d.name}"
  liftCoreM <| withExporting do
    Lean.addDecl (.opaqueDecl target)
    compileStructuralEquation name code

/-- Restore the private kernel declaration at the lexical owner of the pinned helper. -/
@[command_parser, builtin_command_parser] def portPrivate := leading_parser
  "port_private_declaration " >> ident >> optional (" by_reflexivity" <|> " by_pointwise_recursion" <|> " by_sparse_cases" <|> " by_constructive_rules") >>
  optional " keeping_private_names" >> optional (" with_private_proofs " >> sepBy1 ident ",") >>
  optional (" using " >> termParser) >> optional (" from " >> ident) >> optional (" exposing_proof" <|> " exposing_definition") >>
  optional (" with_native_fix " >> ident) >> optional " with_native_code"

@[builtin_command_elab portPrivate] def elabPortPrivate : CommandElab := fun stx => do
  let owner ← getMainModule
  unless owner.getRoot == `OmegaInit do throwError "expected an OmegaInit module"
  let pinned := owner.replacePrefix `OmegaInit `Init
  let src ← officialEnvironment pinned
  let helper := stx[1].getId
  let sourceName := mkPrivateNameCore pinned helper
  unless src.getModuleIdxFor? sourceName == src.getModuleIdx? pinned do throwErrorAt stx[1] "invalid private owner"
  let some ci := src.find? sourceName | throwErrorAt stx[1] "unknown private declaration"
  let name := mkPrivateNameCore owner (omegaName helper)
  let exposure := stx[7][0].getAtomVal
  let expose := !stx[7].isNone
  if expose then
    let proof := exposure == "exposing_proof"
    unless (if proof then ci.isTheorem else ci.isDefinition) &&
        !stx[2].isNone && (stx[2][0].getAtomVal == "by_constructive_rules" || stx[2][0].getAtomVal == "by_sparse_cases" ||
          (proof && stx[2][0].getAtomVal == "by_reflexivity")) &&
        stx[5].isNone && stx[6].isNone do throwError "expected a checked private declaration of the requested kind"
    let visible ← pinnedEnvironment #[{module := pinned}] .exported
    unless (visible.find? sourceName).any (fun v => if proof then v.isTheorem else v.isDefinition) do
      throwError "the pinned interface hides the private declaration"
  unless stx[6].isNone do
    unless stx[2].isNone && stx[4].isNone && stx[5].isNone do
      throwError "specify only one proof implementation"
    let .thmInfo t := ci | throwErrorAt stx[1] "expected a private theorem"
    let (model, alt, body) ← checkedAlternative stx[6][1].getId helper true
    let params := (collectLevelParams {} alt.type).params.toList
    let levels := t.levelParams.map Level.param
    unless params.length == levels.length do throwError "different universe binders"
    let existing ← withoutExporting getEnv
    let type ← if stx[3].isNone then pure (InitKernelPort.translate InitKernelPort.portName t.type)
      else namedAlternativeType src existing t.type
    let named ← if stx[3].isNone then pure none else
      namedAlternativeProof? src existing stx[6][1].getId ci type
    liftCoreM <| withoutExporting do
      let value ← match named with
        | some value => pure value
        | none => translateConstructiveBody model (body.instantiateLevelParams params levels) (← loadConstructiveRules) existing
      Lean.addDecl (.thmDecl {t with name, type, value, all := [name]})
    return
  unless stx[5].isNone do
    let .thmInfo t := ci | throwErrorAt stx[1] "expected a private theorem"
    unless stx[2].isNone && stx[3].isNone && stx[4].isNone do throwError "specify only one proof implementation"
    let type := InitKernelPort.translate InitKernelPort.portName t.type
    let value ← liftTermElabM do
      let proof ← Term.elabTermEnsuringType stx[5][1] type
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    liftCoreM <| withoutExporting <| Lean.addDecl (.thmDecl {t with name, type, value, all := [name]})
    return
  let nativeFix ← if stx[8].isNone then pure none else do
    unless ci.isDefinition && !stx[3].isNone && stx[2].isNone && stx[4].isNone do
      throwError "expected a private definition with pinned dependencies"
    some <$> liftTermElabM (realizeGlobalConstNoOverloadWithInfo stx[8][1])
  liftCoreM <| withoutExporting do
    let sparse := !stx[2].isNone && stx[2][0].getAtomVal == "by_sparse_cases"
    if !stx[2].isNone && stx[2][0].getAtomVal == "by_reflexivity" then
      let .thmInfo t := ci | throwError "expected a private equation"
      let type := InitKernelPort.translate InitKernelPort.portName t.type
      let some value := elementaryProof? (← getEnv) type | throwError "expected a reflexive equation"
      let decl := Declaration.thmDecl {t with name, type, value, all := [name]}
      if expose then
        withOptions (fun o => ResolveName.backward.privateInPublic.set o true) <| Lean.addDecl decl
      else Lean.addDecl decl
      return
    let constructive := !stx[2].isNone && stx[2][0].getAtomVal == "by_constructive_rules"
    let existing ← if stx[3].isNone then pure none else some <$> withoutExporting getEnv
    let rules ← if constructive then loadConstructiveRules else pure {}
    let type ← if sparse && ci.isTheorem then sparseMatcherBody src ci.type (!stx[3].isNone)
      else if constructive then translateConstructiveBody src ci.type rules existing
      else if !stx[2].isNone && stx[2][0].getAtomVal == "by_pointwise_recursion" && existing.isSome then
        pure (InitKernelPort.translate InitKernelPort.portName ci.type)
      else sourceType src ci.type (!stx[3].isNone)
    match ci with
    | .inductInfo record =>
      unless constructive && existing.isSome && stx[4].isNone && record.all == [sourceName] &&
          record.ctors.length == 1 && record.type.getForallBody.isProp do
        throwError "expected a private proof record with pinned dependencies"
      let (decl, _) ← sourceGroup src pinned sourceName fun field =>
        pure (InitKernelPort.translate InitKernelPort.portName field)
      Lean.addDecl decl
    | .thmInfo t =>
      let value ← if sparse then sparseMatcherBody src t.value (!stx[3].isNone) else if constructive then do
          unless stx[4].isNone do throwError "constructive rules use the pinned proof"
          translateConstructiveBody src t.value rules existing
        else do
          if !stx[2].isNone && existing.isSome then
            unless stx[4].isNone do throwError "specify only one private proof mapping"
            unsafe enableInitializersExecution
            let withExtensions ← importModules #[{module := pinned, importAll := true}] {} (loadExts := true)
            let rule ← Recursion.loadRule
            let specialized ← Recursion.specialize withExtensions rule ci t.value
            let candidate := InitKernelPort.translate InitKernelPort.portName specialized
            let strict ← getEnv
            if (Kernel.check strict {} candidate).toOption.any (Kernel.isDefEqGuarded strict {} · type) then
              pure candidate
            else
              let aligned ← Recursion.specialize withExtensions rule ci t.value (alignNatBranches := true)
              translateConstructiveBody withExtensions aligned (← loadConstructiveRules) existing
          else
            let body ← if stx[2].isNone then pure t.value else do
              let rule ← Recursion.loadRule
              Recursion.specialize src rule ci t.value (alignNatBranches := true)
            sourceValue src body stx[4]
      let decl := Declaration.thmDecl {t with name, type, value, all := [name]}
      if expose then
        withOptions (fun opts => ResolveName.backward.privateInPublic.set opts true) <| Lean.addDecl decl
      else Lean.addDecl decl
    | .defnInfo d =>
      unless (sparse || constructive || stx[2].isNone) && stx[4].isNone do throwError "expected a private theorem"
      -- Well-founded mutual recursion compiles to a shared fixpoint and separate,
      -- nonrecursive projections. Each projection can be installed independently.
      unless d.safety == .safe && d.all.contains d.name &&
          !d.all.any (fun member => d.value.getUsedConstants.contains member) do
        throwError "expected a total private definition independent of its mutual group"
      let body ← if constructive then translateConstructiveBody src d.value rules existing
        else if sparse then sparseMatcherBody src d.value (!stx[3].isNone)
        else if stx[3].isNone then ofExcept (translateProofTerm src d.value)
        else pure (InitKernelPort.translate InitKernelPort.portName d.value)
      let nativeBody ← nativeFix.mapM fun wrapper => do
        let original := `Omega.WellFounded.Nat.fix
        unless isPrivateName wrapper && body.getUsedConstants.contains original do throwError "missing private fixpoint"
        let replacement := body.replace fun
          | .const n us => if n == original then some (.const wrapper us) else none
          | _ => none
        let env ← getEnv
        unless (Kernel.check env {} replacement).isOk && Kernel.isDefEqGuarded env {} body replacement do
          throwError "private fixpoint wrapper does not reduce to the pinned definition"
        pure replacement
      if isMarkedMeta src ci.name then modifyEnv (markMeta · name)
      let decl := Declaration.defnDecl {d with name, type, value := body, all := [name]}
      if expose then
        withOptions (fun opts => ResolveName.backward.privateInPublic.set opts true) <| Lean.addDecl decl
      else Lean.addDecl decl
      if !stx[3].isNone then
        let idx := (src.getModuleIdx? pinned).get!
        let matchers := Meta.Match.Extension.extension.getModuleEntries src idx (level := .private)
        if let some entry := matchers.find? (·.name == ci.name) then
          modifyEnv fun env => Meta.Match.Extension.addMatcherInfo env name entry.info
      if isSparseCasesOn src ci.name then modifyEnv (markSparseCasesOn · name)
      if isAuxRecursor src ci.name then modifyEnv (markAuxRecursor · name)
      setReducibilityStatus name (getReducibilityStatusCore src ci.name)
      if let some value := nativeBody then
        -- A private call keeps the large fixed point out of client specialization templates.
        let tmp := Compiler.mkUnsafeRecName name
        compileStructuralEquation name {d with name := tmp, type, value, all := [tmp], safety := .safe}
      else
        withOptions (fun opts => Elab.async.set opts false) do Lean.compileDecls #[name] (logErrors := !stx[9].isNone)
    | .opaqueInfo d =>
      unless !d.isUnsafe && d.all == [d.name] && stx[2].isNone && stx[4].isNone do
        throwError "expected a safe, nonmutual opaque declaration"
      let value := InitKernelPort.translate InitKernelPort.portName d.value
      let target := {d with name, type, value, all := [name]}
      Lean.addDecl (.opaqueDecl target)
      let some code := pinnedPartialCode? src (.opaqueInfo target)
        | throwError "expected the pinned private partial definition and its recursion"
      compileStructuralEquation name code
    | _ => throwError "expected a private theorem, definition, or opacity boundary"

private def annotateDefaultType (name : Name) (translated : Expr) : CoreM Expr := do
  unless AutoParam.hasDefaults name do return translated
  let annotated := AutoParam.annotate name translated
  unless !annotated.equal translated && Kernel.isDefEqGuarded (← getEnv) {} translated annotated do
    throwError "incorrect default signature for {name}"
  return annotated

/-- Keep a reserved-name theorem in the private olean under its original kernel name. -/
private def addHiddenTheorem (name : Name) (decl : Declaration) : CoreM Unit := do
  let branch ← (← getEnv).addConstAsync name .thm (exportedKind? := none) (reportExts := false)
  let opts ← getOptions
  let checked ← ofExceptKernelException <| branch.asyncEnv.addDeclCore
    (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← read).cancelTk?
  branch.commitCheckEnv checked
  setEnv branch.mainEnv

@[command_parser, builtin_command_parser] def portProof := leading_parser
  "port_proof " >> ident >> optional (" using " >> ident) >>
    optional ((" by_reflexivity" <|> " by_finite_cases" <|> " by_constructive_casts" <|> " by_constructive_rules" <|> " by_sparse_cases" <|> " by_pointwise_recursion") >>
      optional " exposing_proof") >> optional " keeping_private_names" >> optional " with_pinned_visibility"

@[builtin_command_elab portProof] def elabPortProof : CommandElab := fun stx => do
  let (src, info) ← officialDeclaration stx[1]
  let sparse := !stx[3].isNone && stx[3][0].getAtomVal == "by_sparse_cases"
  let existing ← if stx[4].isNone then pure none else some <$> withoutExporting getEnv
  unless existing.isNone || (!stx[3].isNone && stx[3][0].getAtomVal == "by_constructive_rules") do
    throwError "retaining private proofs requires constructive rules"
  let type ← liftCoreM do
    let translated ← if info.name == `Std.LawfulIteratorLoop.lawful then loopLawType src info.type
      else if sparse then sparseMatcherBody src info.type else ofExcept (translateProofTerm src info.type existing)
    annotateDefaultType info.name translated
  let target := {info.toConstantVal with name := omegaName info.name, type}
  let levels := target.levelParams.map Level.param
  let implementation ← if stx[2].isNone then pure none
    else some <$> liftTermElabM (realizeGlobalConstNoOverloadWithInfo stx[2][1])
  unless stx[5].isNone || !stx[3].isNone do throwError "pinned theorem visibility requires a proof rule"
  let publicName ← if stx[5].isNone then pure true else do
    let owner := (← getMainModule).replacePrefix `OmegaInit `Init
    pure ((← pinnedEnvironment #[{module := owner}] .exported).contains info.name)
  liftCoreM <| withExporting do
    unless ← Meta.MetaM.run' (Meta.isProp target.type) do throwError "expected a proof interface"
    if !stx[3].isNone then
      if implementation.isSome then throwError "specify only one proof implementation"
      let term ← if sparse then
        let some body := info.value? (allowOpaque := true) | throwError "expected a sparse matcher theorem"
        sparseMatcherBody src body
      else if stx[3][0].getAtomVal == "by_constructive_rules" then do
        let some body := info.value? (allowOpaque := true) | throwError "expected a proof body"
        translateConstructiveBody src body (← loadConstructiveRules) existing
      else if stx[3][0].getAtomVal == "by_constructive_casts" then do
        let some body := info.value? (allowOpaque := true) | throwError "expected a proof body"
        translateConstructiveBody src body
      else if stx[3][0].getAtomVal == "by_pointwise_recursion" then do
        let some body := info.value? (allowOpaque := true) | throwError "expected a fixed point equation"
        let rule ← Recursion.loadRule
        let specialized ← Recursion.specialize src rule info body
        let candidate ← ofExcept (translateProofTerm src specialized)
        let strict ← getEnv
        if (Kernel.check strict {} candidate).toOption.any (Kernel.isDefEqGuarded strict {} · type) then pure candidate
        else
          let pinned := (← getMainModule).replacePrefix `OmegaInit `Init
          unsafe enableInitializersExecution
          let withExtensions ← importModules #[{module := pinned, importAll := true}] {} (loadExts := true)
          let rules ← loadConstructiveRules
          let prepared ← decidableProof withExtensions (constructiveCasts withExtensions body rules true) rules
          let proof ← Recursion.specialize withExtensions rule info prepared
          let candidate := InitKernelPort.translate InitKernelPort.portName proof
          if (Kernel.check strict {} candidate).toOption.any (Kernel.isDefEqGuarded strict {} · type) then
            pure candidate
          else
            let aligned ← Recursion.specialize withExtensions rule info prepared (alignNatBranches := true)
            pure (InitKernelPort.translate InitKernelPort.portName aligned)
      else if stx[3][0].getAtomVal == "by_finite_cases" then do
        let some body ← finiteProof? src info.type | throwError "no finite case proof for {info.name}"
        ofExcept (translateProofTerm src body)
      else do
        let some body := elementaryProof? (← withoutExporting getEnv) type
          | throwError "no reflexivity or assumption proof"
        pure body
      let expose := !stx[3][1].isNone
      if expose then
        let owner := (← getMainModule).replacePrefix `OmegaInit `Init
        let publicEnv ← pinnedEnvironment #[{module := owner}] .exported
        unless (publicEnv.find? info.name).any (·.isTheorem) do
          throwError "the pinned public interface hides the proof"
      let decl := Declaration.thmDecl {target with value := term, all := [target.name]}
      if publicName then
        Lean.addDecl decl (forceExpose := expose)
      else
        addHiddenTheorem target.name decl
    else if let some proof := implementation then
      Lean.addDecl (.thmDecl {target with value := mkConst proof levels, all := [target.name]})
    else
      match info with
      | .thmInfo proof =>
        Lean.addDecl (.thmDecl {target with value := ← ofExcept (translateProofTerm src proof.value), all := [target.name]})
      | .defnInfo proof =>
        let definition := {proof with
          toConstantVal := target
          value := ← ofExcept (translateProofTerm src proof.value)
          all := proof.all.map omegaName}
        Lean.addDecl (.defnDecl definition) (forceExpose := proof.hints == .abbrev)
        setReducibilityStatus target.name (getReducibilityStatusCore src info.name)
      | _ => throwError "this proof needs a constructive implementation"
    let owner := (← getMainModule).replacePrefix `OmegaInit `Init
    let congruences := Meta.congrKindsExt
    let idx := (src.getModuleIdx? owner).get!
    if let some (_, kinds) := (congruences.getModuleEntries src idx).find? (·.1 == info.name) then
      modifyEnv fun env => congruences.insert env target.name kinds
    if isProtected src info.name then modifyEnv (addProtected · target.name)

/-- Use a checked constructive implementation of an official theorem or definition. -/
@[command_parser, builtin_command_parser] def portAlternativeProof := leading_parser
  ("port_alternative_proof " <|> "port_alternative_definition ") >> ident >> " from " >> ident >>
    optional (" with_recursor_code" <|> " with_compiled_nat_rec" <|> " exposing_proof" <|> " with_equivalent_type" <|> " at_well_founded_calls" <|> " by_constructive_rules") >>
    optional (" with_private_proofs " >> sepBy1 ident ",") >> optional (" unfolding " >> ident) >>
    optional " keeping_private_names"

@[builtin_command_elab portAlternativeProof] def elabPortAlternativeProof : CommandElab := fun stx => do
  let (src, info) ← officialDeclaration stx[1] (arrayAlternative := true)
  let scope := `OmegaChecks.InitPort.Alternatives
  let owner := stx[3].getId
  let isProof := stx[0].getAtomVal == "port_alternative_proof"
  let expose := !stx[4].isNone && stx[4][0].getAtomVal == "exposing_proof"
  let equivalent := !stx[4].isNone && stx[4][0].getAtomVal == "with_equivalent_type"
  let terminating := !stx[4].isNone && stx[4][0].getAtomVal == "at_well_founded_calls"
  let useRules := !stx[4].isNone && stx[4][0].getAtomVal == "by_constructive_rules"
  let existing ← if stx[7].isNone then pure none else some <$> withoutExporting getEnv
  unless !isProof || existing.isNone || useRules do throwError "retaining private proofs requires constructive rules"
  unless equivalent || stx[6].isNone do throwError "type unfolding requires a checked equivalent type"
  if !stx[4].isNone && isProof != (expose || equivalent || useRules || terminating) then throwError "incompatible implementation option"
  unless scope.isPrefixOf owner && info.isTheorem == isProof do throwError "unexpected alternative kind or module"
  let (model, alt, body) ← checkedAlternative owner info.name isProof
  let params := (collectLevelParams {} alt.type).params.toList
  let levels := (collectLevelParams {} info.type).params.toList.map Level.param
  unless params.length == levels.length do throwError "different universe binders"
  let pinnedType ← if equivalent then do
    let originalOwner := (← getMainModule).replacePrefix `OmegaInit `Init
    let visible ← pinnedEnvironment #[{module := originalOwner}] .exported
    let type ← if stx[6].isNone then pure alt.type else do
      let wrapper := stx[6][1].getId
      unless alt.type.getUsedConstants.contains wrapper && (src.find? wrapper).any (· matches .defnInfo _) do
        throwError "expected a pinned definition in the alternative statement"
      (Meta.deltaExpand alt.type (· == wrapper)).toIO'
        {fileName := "<alternative public type>", fileMap := default} {env := model}
    let proposed := (type.instantiateLevelParams params levels).replace fun
      | .const n us => if scope.isPrefixOf n then some (.const (n.replacePrefix scope .anonymous) us) else none
      | _ => none
    unless (visible.find? info.name).any (fun decl => decl.type.equal info.type) do
      throwError "missing pinned public type for {info.name}"
    unless (Kernel.check visible {} proposed).isOk do
      throwError "invalid public spelling for {info.name}"
    unless Kernel.isDefEqGuarded visible {} proposed info.type do
      throwError "alternative type does not convert to the pinned public type for {info.name}"
    pure proposed
  else pure info.type
  let type ← liftCoreM do
    let translated ← if terminating then loopLawType src pinnedType
      else ofExcept (translateProofTerm src pinnedType existing)
    annotateDefaultType info.name translated
  let named ← match existing with
    | some target => if isProof then namedAlternativeProof? src target owner info type else pure none
    | none => pure none
  liftCoreM do
    let body := body.instantiateLevelParams params levels
    let value ← if equivalent && info.name == InitPort.StateRunner.monotonicity then do
        let .thmInfo proof := info | throwError "expected the state runner monotonicity theorem"
        let templates ← officialEnvironment `OmegaChecks.InitPort.StateRunner
        let term ← InitPort.StateRunner.monotonicityProof src templates proof pinnedType
        pure (InitKernelPort.translate InitKernelPort.portName term)
      else if let some verified := named then pure verified else if !isProof && existing.isSome then do
        let direct := InitKernelPort.translate InitKernelPort.portName body
        let some destination := existing | throwError "expected the strict private environment"
        if (Kernel.check destination {} direct).toOption.any (Kernel.isDefEqGuarded destination {} type) then pure direct
        else ofExcept (translateProofTerm src body existing)
      else if useRules then
        unless stx[5].isNone do throwError "constructive rules require the original proof dependencies"
        translateConstructiveBody src body (← loadConstructiveRules) existing
      else sourceValue src body stx[5]
    let target := omegaName info.name
    if isProof then
      if expose then
        let original := (← getMainModule).replacePrefix `OmegaInit `Init
        let publicEnv ← pinnedEnvironment #[{module := original}] .exported
        unless (publicEnv.find? info.name).any (·.isTheorem) do throwError "the pinned public interface hides the proof"
      withExporting <| Lean.addDecl (.thmDecl {info.toConstantVal with name := target, type, value, all := [target]})
        (forceExpose := expose)
    else if info.name == `Void.mk && owner == `OmegaChecks.InitPort.Alternatives.StateToken then
      let .opaqueInfo original := info | throwError "expected the state token constructor"
      unless getExternNameFor src `c info.name == some "lean_void_mk" do throwError "unexpected token primitive"
      withExporting do
        Lean.addDecl (.opaqueDecl {original with name := target, type, value, all := [target]})
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all "lean_void_mk"]⟩)
        withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
    else
      let d : DefinitionVal ← match info with
        | .defnInfo original => pure {original with name := target, type, value, all := [target]}
        | .opaqueInfo original =>
          unless original.name == `Void.nonemptyType && owner == `OmegaChecks.InitPort.Alternatives.StateToken do
            throwError "expected the indexed state token carrier"
          pure {original.toConstantVal with name := target, type, value, hints := .regular 0, safety := .safe, all := [target]}
        | _ => throwError "expected a safe definition"
      if d.safety == .unsafe then
        unless InitPort.ArraySafety.isOriginal info false do throwError "expected a checked array operation"
        if let .error ex := InitPort.ArraySafety.verify (← getEnv).toKernelEnv (.defnDecl d) 0 then
          throwError "invalid bounded array implementation {target}: {ex.toMessageData {}}"
      withoutExporting <| Lean.addDecl (.defnDecl d)
      setReducibilityStatus target .irreducible
      withExporting do
        if stx[4].isNone then
          withOptions (fun o => Elab.async.set o false) do Lean.compileDecls #[target] (logErrors := true)
        else if stx[4][0].getAtomVal == "with_compiled_nat_rec" then
          let body := d.value.replace fun e =>
            if e.isConstOf `Nat.rec then some (mkConst `Omega.Nat.recCompiled e.constLevels!) else none
          let env ← withoutExporting getEnv
          unless body != d.value && Kernel.isDefEqGuarded env {} d.value body do
            throwError "the compiled natural recursor does not preserve {target}"
          let name := Compiler.mkUnsafeRecName target
          compileStructuralEquation target {d with name, all := [name], value := body, safety := .safe}
        else
          let body ← Meta.MetaM.run' <| directRecursorEquation d
          let name := Compiler.mkUnsafeRecName target
          compileStructuralEquation target {d with name, all := [name], value := body, safety := .safe}
    if isProtected src info.name then modifyEnv (addProtected · target)

/-- Use the pinned equation of a collector at finite calls inside a proof or its type. -/
@[command_parser, builtin_command_parser] def portFiniteProof := leading_parser
  ("port_finite_proof " <|> "port_private_finite_proof ") >> ident >> optional (" from " >> ident) >>
    optional " by_pointwise_recursion" >> optional (" lexical_module " >> ident) >> optional " with_pinned_visibility" >>
    optional (" as_certificate " >> ident >> " unfolding " >> ident) >> optional (" expanding_rule " >> ident)

private initialize finiteSources : IO.Ref (NameMap Environment) ← IO.mkRef {}

private def finiteSource (owner : Name) : IO Environment := do
  if let some src := (← finiteSources.get).find? owner then return src
  unsafe enableInitializersExecution
  let src ← importModules #[{module := owner, importAll := true}] {} (loadExts := true) (level := .private)
  let rules ← pinnedEnvironment #[{module := `OmegaChecks.InitPort.LawfulLoop, importAll := true},
    {module := `OmegaChecks.InitInventory.FiniteSliceTypes}]
  let src ← InitPort.LawfulLoop.addReferences src rules
  let src ← InitInventory.FiniteSliceTypes.addReferences src rules
  finiteSources.modify (·.insert owner src)
  return src

/-- Specialize an official definition at finite iterator calls and compile the checked result. -/
@[command_parser, builtin_command_parser] def portFiniteDefinition := leading_parser
  "port_finite_definition " >> optional "private " >> ident

@[builtin_command_elab portFiniteDefinition] def elabPortFiniteDefinition : CommandElab := fun stx => do
  let owner := (← getMainModule).replacePrefix `OmegaInit `Init
  let src ← finiteSource owner
  let localDecl := !stx[1].isNone
  let name := if localDecl then mkPrivateNameCore owner stx[2].getId else stx[2].getId
  unless src.getModuleIdxFor? name == src.getModuleIdx? owner do throwError "incorrect definition owner"
  let some (.defnInfo d) := src.find? name | throwError "missing pinned definition {name}"
  unless d.safety == .safe do throwError "expected a total definition"
  let body ← finiteCollectors src d.value (withinImplementation := true)
  let signature ← finiteCollectors src d.type
  unless body != d.value || signature != d.type do throwError "expected a finite iterator specialization in {name}"
  let target := InitKernelPort.portName name
  let type := InitKernelPort.translate InitKernelPort.portName signature
  let value := InitKernelPort.translate InitKernelPort.portName body
  let official ← pinnedEnvironment #[{module := owner}] .exported
  let expose := !localDecl && official.hasExposedBody name
  liftCoreM <| withExporting (isExporting := !localDecl) do
    withExporting (isExporting := expose) <|
      Lean.addDecl (.defnDecl {d with name := target, type, value, all := [target]}) (forceExpose := expose)
    withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
    if signature != d.type && !expose then setReducibilityStatus target .irreducible

@[builtin_command_elab portFiniteProof] def elabPortFiniteProof : CommandElab := fun stx => do
  let owner := (← getMainModule).replacePrefix `OmegaInit `Init
  let src ← finiteSource owner
  let privateProof := stx[0].getAtomVal == "port_private_finite_proof"
  unless privateProof || stx[4].isNone do throwError "expected a private kernel name"
  let info ← if privateProof then do
    let lexical := if stx[4].isNone then owner else stx[4][1].getId
    let name := mkPrivateNameCore lexical stx[1].getId
    unless src.getModuleIdxFor? name == src.getModuleIdx? owner do throwError "incorrect private proof owner"
    let some info := src.find? name | throwError "missing private proof {name}"
    pure info
  else Prod.snd <$> officialDeclaration stx[1]
  let .thmInfo proof := info | throwError "expected a pinned theorem"
  let strict ← withoutExporting getEnv
  unless stx[7].isNone || !stx[2].isNone do throwError "expected a constructive alternative for the expanded rule"
  let alternative ← if stx[2].isNone then pure none else do
    let provider := stx[2][1].getId
    unless (`OmegaChecks.InitPort.Alternatives).isPrefixOf provider do throwError "expected a constructive alternative"
    let model ← pinnedEnvironment #[{module := provider, importAll := true}, {module := owner, importAll := true}]
    let index ← InitPort.alternativesIn model
    let declName := (privateToUserName? info.name).getD info.name
    let some alt := index.find? info.name <|> index.find? declName
      | throwError "missing constructive proof {declName}"
    unless alt.isTheorem && model.getModuleIdxFor? alt.name == model.getModuleIdx? provider do
      throwError "unexpected constructive proof {alt.name} in {provider}"
    let some body := InitPort.alternativeBody? index info | throwError "missing alternative {info.name}"
    if stx[7].isNone then pure (some body) else do
      -- A private import of the defining module can also import a duplicate public equation.
      -- Inline just the selected proof while retaining the current module's equation.
      let dep := stx[7][1].getId
      let some original := src.find? dep | throwError "missing upstream theorem {dep}"
      let some rule := InitPort.alternativeBody? index original | throwError "missing constructive rule {dep}"
      unless original.isTheorem && body.getUsedConstants.contains dep do throwError "expected a theorem used by {info.name}"
      pure <| some <| body.replace fun e =>
        if e.isConstOf dep then some (rule.instantiateLevelParams original.levelParams e.constLevels!) else none
  let site ← getMainModule
  let target := if stx[6].isNone then InitKernelPort.portName info.name
    else mkPrivateNameCore site stx[6][1].getId
  -- The native certificate refers to the original fixed point even when the strict
  -- worker has a simpler logical definition. Expand only that private wrapper.
  let expandWorker ← if stx[6].isNone then pure id else do
    unless privateProof && stx[2].isNone && stx[3].isNone && stx[4].isNone && stx[5].isNone do
      throwError "expected a private proof of the original worker"
    let worker := mkPrivateNameCore owner stx[6][3].getId
    let some (.defnInfo d) := src.find? worker | throwError "missing the original worker {worker}"
    unless src.getModuleIdxFor? worker == src.getModuleIdx? owner && info.type.getUsedConstants.contains worker do
      throwError "expected a worker in the statement of {info.name}"
    pure fun (e : Expr) => e.replace fun
      | .const n us => if n == worker then some (d.value.instantiateLevelParams d.levelParams us) else none
      | _ => none
  let prepared ← finiteStatement src info
  let pinned := InitKernelPort.translate InitKernelPort.portName (expandWorker info.type)
  let specialized := InitKernelPort.translate InitKernelPort.portName (expandWorker prepared)
  let visible ← pinnedEnvironment #[{module := owner}] .exported
  let type ← if (Kernel.check strict {} pinned).isOk && Kernel.isDefEqGuarded strict {} pinned specialized then
    pure pinned
  else if !privateProof && InitInventory.FiniteSliceTypes.usesCollector info.type &&
      !Kernel.isDefEqGuarded visible {} info.type prepared then do
    -- An imported slice operation may seal its iterator. Keep its finite witness in the public signature.
    let named ← InitInventory.FiniteSliceTypes.specialize src info.type
    let lifted := InitKernelPort.translate InitKernelPort.portName named
    pure <| if (Kernel.check src {} named).isOk && Kernel.isDefEqGuarded src {} info.type named &&
        (Kernel.check strict {} lifted).isOk && Kernel.isDefEqGuarded strict {} lifted specialized then lifted else specialized
  else pure specialized
  let exposed := privateProof && (visible.find? info.name).any ConstantInfo.isTheorem
  let rules ← loadConstructiveRules
  let mut firstError := none
  let body ← if stx[3].isNone then pure proof.value else
    Recursion.specialize src (← Recursion.loadRule) info proof.value (alignNatBranches := true)
  for body in (alternative.toList ++ [body]) do
    let adjusted ← decidableProof src (constructiveCasts src body rules true) rules
    for candidate in [body, adjusted] do
      let finite ← finiteCollectors src candidate (withinImplementation := true)
      let value ← namedLogicalProjections src finite
      let term := InitKernelPort.translate InitKernelPort.portName (expandWorker value)
      let decl := Declaration.thmDecl {proof with name := target, type, value := term, all := [target]}
      match strict.addDeclCore 0 1000 decl none with
      | .ok _ =>
        if !privateProof && !stx[5].isNone && !visible.contains info.name then
          liftCoreM <| addHiddenTheorem target decl
        else
          liftCoreM <| withExporting (isExporting := !privateProof) <|
            withOptions (ResolveName.backward.privateInPublic.set · exposed) <| Lean.addDecl decl
        if !privateProof && stx[6].isNone && isProtected src info.name then
          modifyEnv (addProtected · target)
        return
      | .error ex => if firstError.isNone then firstError := some (ex.toMessageData {})
  throwError "could not specialize {target} at its finite calls: {firstError.getD m!"invalid proof"}"

@[command_parser, builtin_command_parser] def portCompilerMarkers := leading_parser "port_compiler_markers"

@[builtin_command_elab portCompilerMarkers] def elabPortCompilerMarkers : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Prelude do throwError "expected OmegaInit.Prelude"
  for name in OmegaChecks.InitPort.CompilerMarkers.names do
    let .opaqueInfo marker := OmegaChecks.InitPort.CompilerMarkers.declaration name | unreachable!
    let .ok checked := (← getEnv).addDeclCore 0 1000 (.opaqueDecl marker) none
      | throwError "kernel rejected native compiler marker {name}"
    setEnv checked

/-- Use the checked runtime symbols for the strict byte layout and native memoized thunks. -/
private def installRuntimeExtern (src : Environment) (name : Name) : CoreM Unit := do
  let spec : Option (String × String × Array (IR.IRType × Bool) × IR.IRType) := match name with
    | `Array.set! => some ("lean_array_set", "omega_word_Array_set_x21",
        #[(.erased, false), (.object, false), (.tobject, true), (.tobject, false)], .object)
    | `Array.set => some ("lean_array_fset", "omega_word_Array_set",
        #[(.erased, false), (.object, false), (.tobject, true), (.tobject, false), (.erased, false)], .object)
    | `Array.swap => some ("lean_array_fswap", "omega_word_Array_swap",
        #[(.erased, false), (.object, false), (.tobject, true), (.tobject, true), (.erased, false), (.erased, false)], .object)
    | `ShareCommon.State.shareCommon => some ("lean_state_sharecommon", "lean_state_sharecommon",
        #[(.erased, false), (.tobject, true), (.tobject, false), (.tobject, false)], .object)
    | `ShareCommon.shareCommon' => some ("lean_sharecommon_quick", name.mangle "omega_word_",
        #[(.erased, false), (.tobject, true)], .tobject)
    | `dbgSleep => some ("lean_dbg_sleep", "omega_word_dbgSleep",
        #[(.erased, false), (.uint32, false), (.tobject, false)], .tobject)
    | `Task.pure => some ("lean_task_pure", "lean_task_pure", #[(.erased, false), (.tobject, false)], .object)
    | `Task.get => some ("lean_task_get_own", "lean_task_get_own", #[(.erased, false), (.object, false)], .tobject)
    | `Task.spawn => some ("lean_task_spawn", "omega_task_spawn",
        #[(.erased, false), (.tobject, false), (.tobject, false)], .object)
    | `Task.map => some ("lean_task_map", "omega_task_map",
        #[(.erased, false), (.erased, false), (.tobject, false), (.object, false), (.tobject, false), (.uint8, false)], .object)
    | `Task.bind => some ("lean_task_bind", "omega_task_bind",
        #[(.erased, false), (.erased, false), (.object, false), (.object, false), (.tobject, false), (.uint8, false)], .object)
    | `Thunk.mk => some ("lean_mk_thunk", "lean_mk_thunk", #[(.erased, false), (.tobject, false)], .object)
    | `Thunk.pure => some ("lean_thunk_pure", "lean_thunk_pure", #[(.erased, false), (.tobject, false)], .object)
    | `Thunk.get => some ("lean_thunk_get_own", "lean_thunk_get_own", #[(.erased, false), (.object, true)], .tobject)
    | `panicCore => some ("lean_panic_fn_borrowed", "omega_panic_core", #[(.erased, false), (.tobject, true), (.object, false)], .tobject)
    | `String.ofByteArray => some ("lean_string_from_utf8_unchecked", "omega_string_of_bytes", #[(.object, false), (.erased, false)], .object)
    | `String.ofList => some ("lean_string_mk", "omega_string_of_list", #[(.tobject, false)], .object)
    | `String.push => some ("lean_string_push", "omega_string_push", #[(.object, false), (.uint32, false)], .object)
    | `String.markLinear => some ("lean_string_mark_linear", "omega_string_mark", #[(.object, false)], .object)
    | `String.propagateMark => some ("lean_string_propagate_mark", "omega_string_propagate",
        #[(.object, true), (.object, false)], .object)
    | `ByteArray.markLinear => some ("lean_sarray_mark_linear", "omega_word_ByteArray_markLinear",
        #[(.object, false)], .object)
    | `ByteArray.propagateMark => some ("lean_sarray_propagate_mark", "omega_word_ByteArray_propagateMark",
        #[(.object, true), (.object, false)], .object)
    | `ByteArray.set! => some ("lean_byte_array_set", "omega_word_ByteArray_set_x21",
        #[(.object, false), (.tobject, true), (.uint8, false)], .object)
    | `ByteArray.copySlice => some ("lean_byte_array_copy_slice", "omega_word_ByteArray_copySlice",
        #[(.object, true), (.tobject, false), (.object, false), (.tobject, false), (.tobject, false), (.uint8, false)], .object)
    | `ByteArray.get! => some ("lean_byte_array_get", "omega_word_ByteArray_get_x21", #[(.object, true), (.tobject, true)], .uint8)
    | `ByteArray.mk => some ("lean_byte_array_mk", "omega_byte_array_mk", #[(.object, false)], .object)
    | `ByteArray.emptyWithCapacity => some ("lean_mk_empty_byte_array", "omega_byte_array_empty", #[(.tobject, true)], .object)
    | `ByteArray.push => some ("lean_byte_array_push", "omega_byte_array_push", #[(.object, false), (.uint8, false)], .object)
    | _ => match InitPort.FloatArrayNative.spec? name with
      | some (upstream, args, ret, borrows, _) => some (upstream, name.mangle "omega_word_", args.zip borrows, ret)
      | none => RootNames.borrowedNatExtern? name |>.map fun (_, sym, arity) =>
        (sym, sym, Array.replicate arity (.tobject, true), .tobject)
  let some (target, symbol, args, result) := spec | return
  let some (.extern _ ps ret ⟨[.standard `all upstream]⟩) := IR.findEnvDecl src name
    | throwError "missing pinned native primitive {name}"
  unless upstream == target && ps.map (fun p => (p.ty, p.borrow)) == args && ret == result do
    throwError "incompatible pinned native primitive {name}"
  let n := omegaName name
  modifyEnv fun env => externAttr.ext.addEntry (asyncDecl := n) env (n, ⟨[.standard `all symbol]⟩)

/-- Apply the host attribute syntax to ported theorems without regenerating their iff lemmas. -/
@[command_parser, builtin_command_parser] def portExt := leading_parser "port_ext " >> many1 ident

@[builtin_command_elab portExt] def elabPortExt : CommandElab := fun stx => do
  let ids := stx[1].getArgs.map (fun id => (⟨id⟩ : Ident))
  elabCommand (← `(attribute [ext (iff := false) 1000] $ids*))

/-- Register structures for grind's constructor eta propagation in prelude modules. -/
@[command_parser, builtin_command_parser] def portGrindExt := leading_parser "port_grind_ext " >> many1 ident

@[builtin_command_elab portGrindExt] def elabPortGrindExt : CommandElab := fun stx => do
  let ids := stx[1].getArgs.map (fun id => (⟨id⟩ : Ident))
  elabCommand (← `(attribute [grind ext] $ids*))

/-- Restore eager and ordinary case splits on the corresponding strict inductives. -/
@[command_parser, builtin_command_parser] def portGrindCases := leading_parser "port_grind_cases"

@[builtin_command_elab portGrindCases] def elabPortGrindCases : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Grind.Cases do throwError "expected the grind case split module"
  let source ← officialEnvironment `Init.Grind.Cases
  let idx := (source.getModuleIdx? `Init.Grind.Cases).get!
  liftCoreM do
    for entry in Meta.Grind.grindExt.ext.getModuleEntries source idx do
      let .global (.cases decl eager) := entry | throwError "expected a global grind case split"
      let name := InitKernelPort.portName decl
      unless ((← getEnv).find? name).any (·.isInductive) do throwError "missing grind case type {name}"
      Meta.Grind.grindExt.add (.cases name eager) .global

/-- Install the pinned rule, including user-selected E-matching patterns. -/
@[command_parser, builtin_command_parser] def portGrindPattern := leading_parser
  "port_grind_pattern " >> ident >> optional " at_finite_calls"

@[builtin_command_elab portGrindPattern] def elabPortGrindPattern : CommandElab := fun stx => do
  let moduleName ← getMainModule
  unless moduleName.getRoot == `OmegaInit do throwError "expected an OmegaInit grind registration site"
  let owner := moduleName.replacePrefix `OmegaInit `Init
  let src ← officialEnvironment owner
  let name := stx[1].getId
  if isPrivateName name || name.hasMacroScopes then throwErrorAt stx[1] "expected a public grind theorem"
  let idx := (src.getModuleIdx? owner).get!
  let localDecl := src.header.moduleData[idx.toNat]!.constants.find? (·.name == name)
  let some ci := localDecl <|> src.find? name | throwErrorAt stx[1] "unknown pinned grind theorem {name}"
  let ext := Meta.Grind.grindExt
  let rules := (ext.ext.getModuleEntries src idx).filterMap fun
    | .global (.ematch t) => if t.origin == .decl ci.name then some t else none
    | _ => none
  unless !rules.isEmpty do throwError "missing global grind patterns for {ci.name}"
  let env ← getEnv
  let some proof := env.find? (omegaName ci.name) | throwError "missing grind theorem {ci.name}"
  let type ← if stx[2].isNone then pure ci.type else finiteCollectors (← finiteSource owner) ci.type
  let sameKind := (proof.isTheorem && ci.isTheorem) || (proof.isCtor && ci.isCtor)
  unless sameKind && proof.numLevelParams == ci.numLevelParams do
    throwError "grind theorem signature differs for {ci.name}"
  let pinned := type.instantiateLevelParams ci.levelParams (proof.levelParams.map Level.param)
  let expected := InitKernelPort.translate InitKernelPort.portName pinned
  unless (Kernel.check env {} expected).isOk && Kernel.isDefEqGuarded env {} proof.type expected do
    throwError "grind theorem type differs for {ci.name}"
  for original in rules do
    let rule ← if owner == `Init.Data.Iterators.Lemmas.Consumers.Loop then
      unless !stx[2].isNone && original.kind == .eqLhs false do
        throwError "expected a finite collector equality for {ci.name}"
      liftTermElabM <| Meta.Grind.mkEMatchEqTheorem proof.name
    else ofExcept (GrindPatterns.translate original)
    let operands := rule.cnstrs.filterMap fun
      | .notDefEq _ rhs => some rhs.expr
      | _ => none
    for p in rule.patterns ++ operands do
      for n in p.getUsedConstants do
        unless env.contains n || GrindPatterns.isPatternMarker n do
          throwError "missing strict constant {n} in grind pattern for {ci.name}"
    ext.add (.ematch rule) .global

/-- Register the available homomorphism rewrites and predicates at their pinned import site. -/
@[command_parser, builtin_command_parser] def portGrindHom := leading_parser "port_grind_hom_rules"

@[builtin_command_elab portGrindHom] def elabPortGrindHom : CommandElab := fun _ => do
  let owner ← getMainModule
  unless GrindHom.isModule owner do throwError "expected an Init.Grind.Homo module"
  let source := owner.replacePrefix `OmegaInit `Init
  let reference ← pinnedEnvironment #[{module := source}] .exported
  liftCoreM <| GrindHom.install (← getEnv) reference (reference.getModuleIdx? source).get!

/-- Install platform-width rewrites in both pinned int_toBitVec simplifiers. -/
@[command_parser, builtin_command_parser] def portWordConversion := leading_parser "port_int_to_bitvec_rules"

@[builtin_command_elab portWordConversion] def elabPortWordConversion : CommandElab := fun _ => do
  let owner ← getMainModule
  let source := owner.replacePrefix `OmegaInit `Init
  let reference ← pinnedEnvironment #[{module := source}] .private
  liftCoreM <| IntToBitVec.install (← getEnv) reference owner

/-- Restore both pinned reflexive rewrite attributes for theorems defined in this module. -/
@[command_parser, builtin_command_parser] def portDefeqTags := leading_parser "port_defeq_tags"

@[builtin_command_elab portDefeqTags] def elabPortDefeqTags : CommandElab := fun _ => do
  let owner ← getMainModule
  unless RootNames.defeqTagModule owner do throwError "expected a module with pinned defeq registrations"
  let source := owner.replacePrefix `OmegaInit `Init
  let reference ← pinnedEnvironment #[{module := source}] .private
  let index := (reference.getModuleIdx? source).get!
  let env ← getEnv
  for tag in #[defeqAttr, backwardDefeqAttr] do
    for original in tag.ext.getModuleEntries reference index do
      let name := InitKernelPort.portName original
      if env.containsOnBranch name then
        modifyEnv fun e => tag.ext.addEntry (asyncDecl := name) e name

/-- Restore direct simp rules with the discrimination keys of their pinned statements. -/
@[command_parser, builtin_command_parser] def portDirectSimp := leading_parser "port_direct_simp_rules"

@[builtin_command_elab portDirectSimp] def elabPortDirectSimp : CommandElab := fun _ => do
  let owner ← getMainModule
  unless RootNames.directSimpModule owner do throwError "expected a module with pinned direct simp rules"
  let source := owner.replacePrefix `OmegaInit `Init
  let reference ← pinnedEnvironment #[{module := source}] .exported
  let env ← getEnv
  let idx := (reference.getModuleIdx? source).get!
  for entry in Meta.simpExtension.ext.getModuleEntries reference idx do
    if owner == `OmegaInit.Data.Array.Basic then
      match entry with
      | .global (.toUnfold n) =>
        let target := InitKernelPort.portName n
        if env.containsOnBranch target then Meta.simpExtension.add (.toUnfold target) .global
      | .global (.toUnfoldThms n equations) =>
        let target := InitKernelPort.portName n
        let names := equations.map InitKernelPort.portName
        if env.containsOnBranch target && names.all env.containsOnBranch then
          Meta.simpExtension.add (.toUnfoldThms target names) .global
      | _ => pure ()
    let .global (.thm rule) := entry | continue
    let .decl original post inv := rule.origin | continue
    let name := InitKernelPort.portName original
    unless InitKernelPort.hasPortedSimpProof rule env.containsOnBranch do continue
    let mut port := InitKernelPort.translateSimpRule rule name post inv
    if owner == `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic ||
        #[`OmegaInit.Data.Iterators.Lemmas.Combinators.Take, `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift,
          `OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap,
          `OmegaInit.Data.Iterators.Lemmas.Combinators.Attach, `OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect, `OmegaInit.Data.Iterators.Lemmas.Consumers.Collect,
          `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop].contains owner ||
        (owner == `OmegaInit.Data.String.Lemmas.Iterate && rule.keys[0]? == some (.const `Std.Iter.toList 4)) then
      let #[finite] ← liftTermElabM <| Meta.mkSimpTheoremFromConst name post inv rule.priority
        | throwError "expected one finite collector rewrite for {name}"
      port := {port with keys := finite.keys}
    modifyEnv fun e => Meta.simpExtension.addEntry e (.thm port)

/-- Register the pinned discrimination paths for monotone list, option, and array operations. -/
@[command_parser, builtin_command_parser] def portMonotonicity := leading_parser "port_monotonicity_rules"

@[builtin_command_elab portMonotonicity] def elabPortMonotonicity : CommandElab := fun _ => do
  let owner ← getMainModule
  unless #[`OmegaInit.Internal.Order.Basic, `OmegaInit.Internal.Order.Lemmas].contains owner do
    throwError "expected a pinned internal order module"
  let source := owner.replacePrefix `OmegaInit `Init
  let ref ← pinnedEnvironment #[{module := source}] .exported
  let ext := Meta.Monotonicity.monotoneExt
  for entry in ext.ext.getModuleEntries ref (ref.getModuleIdx? source).get! do
    let .global (n, keys) := entry | throwError "expected a global monotonicity theorem"
    let target := InitKernelPort.portName n
    unless (← getEnv).containsOnBranch target do
      if owner == `OmegaInit.Internal.Order.Basic then continue
      throwError "missing monotonicity theorem {target}"
    let path := keys.map fun
      | .const name arity => .const (InitKernelPort.portName name) arity
      | .proj name field arity => .proj (InitKernelPort.portName name) field arity
      | key => key
    modifyEnv fun e => ext.addEntry e (target, path)

/-- Restore the pinned named equations for grind normalization at the defining module. -/
@[command_parser, builtin_command_parser] def portGrindNorm := leading_parser "port_grind_norm_rules"

@[builtin_command_elab portGrindNorm] def elabPortGrindNorm : CommandElab := fun _ => do
  let owner := (← getMainModule).replacePrefix `OmegaInit `Init
  let reference ← pinnedEnvironment #[{module := owner}] .exported
  let idx := (reference.getModuleIdx? owner).get!
  let ext := Meta.Grind.normExt
  for entry in ext.ext.getModuleEntries reference idx do
    let .global (.thm rule) := entry | throwError "expected a global grind normalization rule"
    let .decl original post inv := rule.origin | throwError "expected a named normalization equation"
    let name := InitKernelPort.portName original
    unless rule.proof.isConstOf original && (← getEnv).containsOnBranch name do
      throwError "missing direct grind normalization proof for {original}"
    modifyEnv fun e => ext.addEntry e (.thm (InitKernelPort.translateSimpRule rule name post inv))

/-- Restore the public matcher and structural equation data used by unfolding clients. -/
@[command_parser, builtin_command_parser] def portEquationMetadata := leading_parser
  "port_equation_metadata " >> ident

@[builtin_command_elab portEquationMetadata] def elabPortEquationMetadata : CommandElab := fun stx => do
  let (_, ci) ← officialDeclaration stx[1]
  let name := ci.name
  let target := omegaName name
  let owner := (← getMainModule).replacePrefix `OmegaInit `Init
  let source ← pinnedEnvironment #[{module := owner}] .exported
  let env ← getEnv
  unless env.contains target do throwError "missing ported definition {target}"
  if let some kind := Compiler.getInlineAttribute? source name then
    setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) target kind))
  let idx := (source.getModuleIdx? owner).get!
  if let some entry := (Meta.Match.Extension.extension.getModuleEntries source idx).find? (·.name == name) then
    modifyEnv fun env => Meta.Match.Extension.addMatcherInfo env target entry.info
  if let some (_, ind) := (Meta.funIndInfoExt.getModuleEntries source idx).find? (·.1 == name) then
    unless ind.funIndName == name && env.contains (omegaName ind.funName) do
      throwError "missing ported function for induction theorem {target}"
    liftCoreM <| Meta.setFunIndInfo {ind with funName := omegaName ind.funName, funIndName := target}
  if let some eqns := Elab.Structural.eqnInfoExt.find? source name then
    let type ← ofExcept (translateProofTerm source eqns.type)
    let value ← ofExcept (translateProofTerm source eqns.value)
    let env ← getEnv
    let .ok inferred := Kernel.check env {} value | throwError "ill-typed structural equation for {name}"
    unless Kernel.isDefEqGuarded env {} inferred type && eqns.declName == name &&
        (eqns.declNames.map omegaName).all env.contains do
      throwError "structural equation differs from the ported definition {name}"
    modifyEnv fun env => Elab.Structural.eqnInfoExt.insert env target
      {eqns with declName := target, declNames := eqns.declNames.map omegaName, type, value}
  if Meta.recExt.isTagged source name then liftCoreM (Meta.markAsRecursive target)

@[command_parser, builtin_command_parser] def portCongrKinds := leading_parser
  "port_congr_kinds " >> ident

@[builtin_command_elab portCongrKinds] def elabPortCongrKinds : CommandElab := fun stx => do
  let (src, info) ← officialDeclaration stx[1]
  let target := omegaName info.name
  unless (← getEnv).contains target && info.isTheorem do throwError "expected a ported congruence theorem"
  let some kinds := Meta.congrKindsExt.find? src info.name
    | throwError "missing pinned congruence argument kinds for {info.name}"
  modifyEnv fun env => Meta.congrKindsExt.insert env target kinds

@[command_parser, builtin_command_parser] def portDeprecation := leading_parser
  "port_deprecation " >> ident

@[builtin_command_elab portDeprecation] def elabPortDeprecation : CommandElab := fun stx => do
  let (src, info) ← officialDeclaration stx[1]
  let some entry := Linter.deprecatedAttr.getParam? src info.name
    | throwError "missing pinned deprecation for {info.name}"
  let replacement := entry.newName?.map omegaName
  let env ← getEnv
  unless env.contains (omegaName info.name) && replacement.all env.contains do
    throwError "missing ported declaration for deprecation of {info.name}"
  Linter.setDeprecated (omegaName info.name) {entry with newName? := replacement}

@[command_parser, builtin_command_parser] def portDefinition := leading_parser
  "port_definition " >> ident >> optional (" with_native_code" <|> " with_meta_code" <|> " with_erased_proof_code") >>
    optional (" by_constructive_casts" <|> " keeping_private_names") >> optional " with_pinned_visibility" >>
    optional (" using_constructor_bit " >> ident)

@[builtin_command_elab portDefinition] def elabPortDefinition : CommandElab := fun stx => do
  let (src, .defnInfo defn) ← officialDeclaration stx[1] | throwError "expected a safe definition"
  liftCoreM <| withExporting do
    let syntaxEdit := [`Lean.Syntax.setArg, `Lean.Syntax.setArgs].contains defn.name
    let keepPrivate := !stx[3].isNone && stx[3][0].getAtomVal == "keeping_private_names"
    let value ← if !stx[5].isNone then
        unless isSparseCasesOn src defn.name && stx[2].isNone && stx[3].isNone && !stx[4].isNone do
          throwError "expected a sparse matcher with only pinned visibility"
        let witness := stx[5][1].getId
        unless (← withoutExporting getEnv).contains witness do
          throwError "missing constructor bit proof {witness}"
        -- Preserve the pinned matcher and replace only the reflexive proof of a closed mask.
        -- The kernel checks the supplied proof against the unchanged comparison below.
        let raw ← ofExcept (translateProofTerm src defn.value)
        let checked := raw.replace fun e => do
          guard (e.isAppOfArity `Nat.ne_of_beq_eq_false 3 && e.appArg!.isAppOf `Eq.refl)
          let mask := e.getAppArgs[0]!
          guard (mask.isAppOfArity `Omega.Nat.land 2 && mask.appArg!.isAppOfArity `Omega.Nat.shiftRight 2)
          guard (mask.appArg!.getAppArgs.all (fun a => a matches .lit (.natVal _)))
          return mkApp e.appFn! (mkConst witness)
        unless checked != raw do throwError "no closed constructor bit to prove"
        pure checked
      else if syntaxEdit || keepPrivate then pure (InitKernelPort.translate InitKernelPort.portName defn.value)
      else if isSparseCasesOn src defn.name && (← withoutExporting getEnv).contains `Omega.Nat.one_and_eq_mod_two then
        sparseMatcherBody src defn.value
      else if stx[3].isNone then ofExcept (translateProofTerm src defn.value)
      else translateConstructiveBody src defn.value
    let translated ← sourceType src defn.type keepPrivate
    let type ← annotateDefaultType defn.name translated
    let name := omegaName defn.name
    let metaCode := !stx[2].isNone && stx[2][0].getAtomVal == "with_meta_code"
    if metaCode then
      unless isMarkedMeta src defn.name do throwError "expected an upstream meta definition"
      modifyEnv (markMeta · name)
    let expose ← if stx[4].isNone then pure true else do
      let owner := (← getMainModule).replacePrefix `OmegaInit `Init
      let publicEnv ← pinnedEnvironment #[{module := owner}] .exported
      pure (publicEnv.hasExposedBody defn.name)
    withExporting (isExporting := expose) do
      Lean.addDecl (.defnDecl {defn with name, type, value, all := defn.all.map omegaName}) (forceExpose := expose)
    if isAuxRecursor src defn.name then modifyEnv (markAuxRecursor · name)
    let constructorElim := defn.name == defn.name.getPrefix ++ `elim &&
      ((src.find? defn.name.getPrefix) matches some (.ctorInfo _))
    if isSparseCasesOn src defn.name && !constructorElim then modifyEnv (markSparseCasesOn · name)
    installRuntimeExtern src defn.name
    -- Unfold before compiling arguments, so untaken branches of the pinned ite stay lazy.
    if Compiler.hasMacroInlineAttribute src defn.name then
      setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) name .macroInline))
    -- When code generation is optional, the compiler records unsupported definitions as
    -- noncomputable. Explicit native callers require a successful compilation.
    -- The builtin thunk layout calls the named field when lowering a raw projection.
    -- Compile the field after the pinned getter implementation is available.
    if !stx[2].isNone && stx[2][0].getAtomVal == "with_erased_proof_code" then
      let .defnInfo checked ← getConstInfo name | throwError "expected a checked strict definition"
      let tmp := Compiler.mkUnsafeRecName name
      compileStructuralEquation name {checked with name := tmp, all := [tmp]}
    else if defn.name != `Thunk.fn then
      withOptions (fun opts => Elab.async.set opts false) do
        Lean.compileDecls #[name] (logErrors := !stx[2].isNone)
    -- Constructor eliminators have callable upstream code. The sparse tag makes the
    -- compiler inline calls and skip emitting the standalone entry.
    if constructorElim && isSparseCasesOn src defn.name then
      unless (IR.findEnvDecl (← getEnv) name).isSome do throwError "missing native constructor eliminator {name}"
      modifyEnv (markSparseCasesOn · name)
    let exactLegacyBody := syntaxEdit || [`Min.leftLeaningOfLE, `Max.leftLeaningOfLE].contains defn.name
    setReducibilityStatus name (if expose || exactLegacyBody then getReducibilityStatusCore src defn.name else .irreducible)
    if isProtected src defn.name then modifyEnv (addProtected · name)

/-- Compile a pointwise equation checked against the original strict function. -/
@[command_parser, builtin_command_parser] def portPointwiseCode := leading_parser
  "port_pointwise_code " >> optional "private " >> ident >> " using " >> ident

@[builtin_command_elab portPointwiseCode] def elabPortPointwiseCode : CommandElab := fun stx => do
  let owner ← getMainModule
  let name ← if stx[1].isNone then do
    let (_, info) ← officialDeclaration stx[2]
    pure (omegaName info.name)
  else do
    let pinned := owner.replacePrefix `OmegaInit `Init
    let src ← officialEnvironment pinned
    let original := mkPrivateNameCore pinned stx[2].getId
    unless src.getModuleIdxFor? original == src.getModuleIdx? pinned && (src.find? original).any ConstantInfo.isDefinition do
      throwError "missing private definition {original}"
    pure (InitKernelPort.portName original)
  let certificate ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo stx[4])
  liftCoreM <| withoutExporting do
    let .defnInfo d ← getConstInfo name | throwError "expected a strict definition"
    unless (← withoutExporting (getConstInfo certificate)).isTheorem do throwError "expected a kernel-checked pointwise theorem"
    let env ← getEnv
    let body ← Meta.MetaM.run' <| fixpointBody env d certificate
    let tmp := Compiler.mkUnsafeRecName d.name
    compileStructuralEquation d.name {d with name := tmp, all := [tmp], value := body, safety := .safe}

/-- Emit the pinned compiler replacement for a decision procedure after checking
equality at every argument in the strict kernel. Its logical definition stays available. -/
@[command_parser, builtin_command_parser] def portDecisionCode := leading_parser
  "port_decision_code " >> ident >> " using " >> ident >> optional (" from " >> ident)

@[builtin_command_elab portDecisionCode] def elabPortDecisionCode : CommandElab := fun stx => do
  let (src, original) ← officialDeclaration stx[1]
  let some owner := src.getModuleIdxFor? original.name | throwError "missing official owner"
  let some entry := (Compiler.CSimp.ext.ext.getModuleEntries src owner).findSome? (fun
    | .global e => if e.fromDeclName == original.name then some e else none
    | _ => none) | throwErrorAt stx[1] "expected a pinned compiler replacement"
  let certificate ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo stx[3])
  let algorithm? ← if stx[4].isNone then pure none else do
    let moduleName := stx[4][1].getId
    let model ← officialEnvironment moduleName
    let nativeName := `OmegaChecks.InitPort.Alternatives.Runtime ++ entry.toDeclName
    let some (.defnInfo algorithm) := model.find? nativeName | throwError "missing bounded decision implementation {nativeName}"
    unless algorithm.safety == .safe && model.getModuleIdxFor? nativeName == model.getModuleIdx? moduleName do
      throwError "unexpected owner or safety for {nativeName}"
    let localConstant := fun n => isPrivateName n && model.getModuleIdxFor? n == model.getModuleIdx? moduleName
    let body ← (Meta.deltaExpand algorithm.value localConstant (allowOpaque := true)).toIO'
      {fileName := "<bounded decision implementation>", fileMap := default} {env := model}
    pure (some (algorithm.levelParams, body))
  liftCoreM <| withoutExporting do
    let name := omegaName original.name
    let .defnInfo originalDef ← getConstInfo name | throwError "expected a strict definition"
    let levels := originalDef.levelParams.map Level.param
    let rhs ← match algorithm? with
      | some (params, body) => do
        unless params.length == levels.length do throwError "different universe binders for {entry.toDeclName}"
        ofExcept (translateProofTerm src (body.instantiateLevelParams params levels))
      | none => do
        let .defnInfo replacement ← getConstInfo (omegaName entry.toDeclName) | throwError "missing strict replacement"
        unless replacement.levelParams.length == levels.length do throwError "different replacement universes"
        pure (mkConst replacement.name levels)
    let env ← getEnv
    let .ok rhsType := Kernel.check env {} rhs | throwError "invalid bounded decision implementation for {name}"
    unless Kernel.isDefEqGuarded env {} originalDef.type rhsType do throwError "replacement type differs from {name}"
    let value ← Meta.MetaM.run' <| Meta.forallTelescopeReducing originalDef.type fun args result => do
      let result ← Meta.whnf result
      unless result.isAppOfArity `Decidable 1 do throwError "expected a decision procedure"
      let lhs := mkAppN (mkConst name levels) args
      let rhs := mkAppN rhs args
      let expected ← Meta.mkForallFVars args (← Meta.mkEq lhs rhs)
      let proof ← Meta.mkLambdaFVars args (mkApp3 (mkConst certificate) result.appArg! lhs rhs)
      let .ok actual := Kernel.check env {} proof | throwError "invalid decision procedure certificate"
      unless Kernel.isDefEqGuarded env {} actual expected do throwError "certificate proves a different equation"
      Meta.mkLambdaFVars args rhs
    let tmp := Compiler.mkUnsafeRecName name
    compileStructuralEquation name {originalDef with name := tmp, all := [tmp], value}

/-- Emit the builtin field entry using its kernel-checked forcing operation. -/
@[command_parser, builtin_command_parser] def portThunkField := leading_parser "port_thunk_field_code"
@[builtin_command_elab portThunkField] def elabPortThunkField : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Core do throwError "expected OmegaInit.Core"
  liftCoreM <| withExporting do
    let env ← getEnv
    let .defnInfo field ← getConstInfo `Thunk.fn | throwError "expected the thunk field"
    let .defnInfo impl ← getConstInfo `Omega.Thunk.fnImpl | throwError "expected the thunk getter"
    let value := impl.value.instantiateLevelParams impl.levelParams (field.levelParams.map Level.param)
    unless Kernel.isDefEqGuarded env {} field.value value do throwError "incorrect thunk field implementation"
    let tmp := Compiler.mkUnsafeRecName field.name
    let compiled ← withoutModifyingEnv do
      Lean.addDecl (.defnDecl {field with name := tmp, all := [tmp], value}) (forceExpose := true)
      withOptions (fun o => (Elab.async.set o false).setBool `compiler.postponeCompile false) do
        Lean.compileDecls #[field.name] (logErrors := true)
      return ← getEnv
    installCompiledCode compiled field.name

@[command_parser, builtin_command_parser] def portInductive := leading_parser "port_inductive " >> ident

@[builtin_command_elab portInductive] def elabPortInductive : CommandElab := fun stx => do
  let (src, info) ← officialDeclaration stx[1]
  let name := info.name
  let owner := (← getMainModule).replacePrefix `OmegaInit `Init
  liftCoreM <| withExporting do
    let (decl, ctors) ← sourceGroup src owner name
    let .inductDecl _ _ types _ := decl | unreachable!
    Lean.addDecl decl
    for exported in types.toArray.map (·.name) ++ ctors do
      if isProtected src (exported.replacePrefix `Omega .anonymous) then
        modifyEnv (addProtected · exported)
    compilerLayouts (types.toArray.map (·.name)) ctors
    if #[`ByteArray, `FloatArray, `Thunk, `String, `Task].contains name then
      let ctor := if name == `String then `String.ofByteArray else if name == `Task then `Task.pure else name ++ `mk
      installRuntimeExtern src ctor
      Lean.compileDecls #[omegaName ctor] (logErrors := true)
    for typ in types do
      let original := typ.name.replacePrefix `Omega Name.anonymous
      Meta.MetaM.run' <| mkCasesOn typ.name
      if src.contains (mkRecOnName original) then
        Meta.MetaM.run' <| mkRecOn typ.name
    let some idx := src.getModuleIdx? owner | throwError "missing owner {owner}"
    for cls in classExtension.getModuleEntries src idx do
      if types.any (·.name == omegaName cls.name) then
        -- Use the registration from the owning module, including its out parameters.
        modifyEnv fun env => classExtension.addEntry env {cls with name := omegaName cls.name}


/-- Bootstrap proof-valued records with the pinned projection-based eliminators even
before the root PUnit used by Lean's ordinary structure elaborator is available. -/
@[command_parser, builtin_command_parser] def portPropRecord := leading_parser "port_prop_record " >> ident

@[builtin_command_elab portPropRecord] def elabPortPropRecord : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let (src, ci) ← officialDeclaration id
  let some info := getStructureInfo? src ci.name | throwErrorAt id "expected an official record"
  unless info.parentInfo.isEmpty && ci.type.getForallBody.isProp do
    throwErrorAt id "expected a proof-valued record with no parent"
  elabCommand (← `(command| port_inductive $id:ident))
  let mut fields := #[]
  for field in info.fieldNames do
    let some entry := getFieldInfo? src ci.name field | throwErrorAt id "missing field {field}"
    let some proj := src.getProjectionFnInfo? entry.projFn | throwErrorAt id "missing projection {field}"
    let projection := mkIdentFrom id entry.projFn
    elabCommand (← `(command| port_proof $projection:ident))
    let strictName := omegaName entry.projFn
    modifyEnv fun env => addProjectionFnInfo env strictName (InitKernelPort.portName proj.ctorName)
      proj.numParams proj.i proj.fromClass
    fields := fields.push {entry with projFn := strictName}
  modifyEnv fun env => registerStructure env {structName := omegaName ci.name, fields}

/-- Elaborate a pinned record and compile its projections in dependency order. -/
@[command_parser, builtin_command_parser] def portNativeRecords := leading_parser
  "port_native_records " >> sepBy1 ident "," >> optional (" except_defaults " >> sepBy1 ident ",")

@[builtin_command_elab portNativeRecords] def elabPortNativeRecords : CommandElab := fun stx => do
  let omitted := stx[2][1].getSepArgs.map Syntax.getId
  let mut remaining := omitted
  for id in stx[1].getSepArgs do
    let (src, ci) ← officialDeclaration id
    let some record := getStructureInfo? src ci.name | throwErrorAt id "expected an official record"
    let type := mkIdentFrom id ci.name
    elabCommand (← `(command| port_inductive $type:ident))
    let mut fields := #[]
    for field in record.fieldNames do
      let some projection := getFieldInfo? src ci.name field | throwErrorAt id "missing projection {field}"
      fields := fields.push {projection with
        projFn := omegaName projection.projFn
        subobject? := projection.subobject?.map omegaName}
    let parents := record.parentInfo.map fun parent =>
      {parent with structName := omegaName parent.structName, projFn := omegaName parent.projFn}
    modifyEnv fun env => registerStructure env {structName := omegaName ci.name, fields}
    setStructureParents (omegaName ci.name) parents
    for projection in fields do
      let sourceName := projection.projFn.replacePrefix `Omega .anonymous
      let name := mkIdentFrom id sourceName
      if (src.find? sourceName).any (·.isTheorem) then
        elabCommand (← `(command| port_proof $name:ident))
      else
        elabCommand (← `(command| port_definition $name:ident with_native_code))
      let some info := src.getProjectionFnInfo? sourceName | throwErrorAt id "missing projection info {sourceName}"
      modifyEnv fun env => addProjectionFnInfo env (omegaName sourceName) (InitKernelPort.portName info.ctorName)
        info.numParams info.i info.fromClass
    for field in getStructureFieldsFlattened src ci.name false do
      if let some defaultFn := getEffectiveDefaultFnForField? src ci.name field then
        if omitted.contains defaultFn then
          remaining := remaining.erase defaultFn
          continue
        unless (← getEnv).contains (omegaName defaultFn) do
          let name := mkIdentFrom id defaultFn
          elabCommand (← `(command| port_definition $name:ident with_native_code))
    let flatCtor := mkFlatCtorOfStructCtorName (getStructureCtor src ci.name).name
    if src.contains flatCtor then
      let name := mkIdentFrom id flatCtor
      elabCommand (← `(command| port_definition $name:ident with_native_code))
  unless remaining.isEmpty do throwError "unknown field default {remaining}"

/-- Compile the pinned constructor index and typed elimination functions of each inductive. -/
@[command_parser, builtin_command_parser] def portConstructorEliminators := leading_parser
  "port_constructor_eliminators " >> sepBy1 ident ","

@[builtin_command_elab portConstructorEliminators] def elabPortConstructorEliminators : CommandElab := fun stx => do
  for id in stx[1].getSepArgs do
    let (_, .inductInfo info) ← officialDeclaration id | throwErrorAt id "expected an official inductive"
    let ctorIdx := mkIdentFrom id (mkCtorIdxName info.name)
    let elimType := mkIdentFrom id (info.name ++ `ctorElimType)
    let ctorElim := mkIdentFrom id (mkCtorElimName info.name)
    elabCommand (← `(command| port_definition $ctorIdx:ident with_native_code))
    elabCommand (← `(command| port_definition $elimType:ident))
    elabCommand (← `(command| port_definition $ctorElim:ident with_native_code))
    for ctor in info.ctors do
      let elim := mkIdentFrom id (ctor ++ `elim)
      elabCommand (← `(command| port_definition $elim:ident with_native_code))

@[command_parser, builtin_command_parser] def portStructuralCode := leading_parser
  "port_structural_code " >> optional "private " >> ident >> " on_arg " >> numLit >> optional (" using " >> termParser) >>
  optional (" with_private_proofs " >> sepBy1 ident ",") >> optional " keeping_private_names"

open Compiler.LCNF in
@[builtin_command_elab portStructuralCode] def elabPortStructuralCode : CommandElab := fun stx => do
  let (src, info, name) ← if stx[1].isNone then do
    let (src, info) ← officialDeclaration stx[2]
    pure (src, info, omegaName info.name)
  else do
    let owner ← getMainModule
    unless owner.getRoot == `OmegaInit do throwError "expected an OmegaInit module"
    let pinned := owner.replacePrefix `OmegaInit `Init
    let src ← officialEnvironment pinned
    let helper := stx[2].getId
    let some (.defnInfo d) := src.find? (mkPrivateNameCore pinned helper)
      | throwErrorAt stx[2] "missing private upstream definition"
    unless d.safety == .safe do throwErrorAt stx[2] "expected a total private definition"
    let name := mkPrivateNameCore owner (omegaName helper)
    liftCoreM <| withoutExporting do
      let type ← sourceType src d.type (!stx[7].isNone)
      let value ← if stx[7].isNone then sourceValue src d.value stx[6]
        else pure (InitKernelPort.translate InitKernelPort.portName d.value)
      if isMarkedMeta src d.name then modifyEnv (markMeta · name)
      Lean.addDecl (.defnDecl {d with name, type, value, all := [name]})
    pure (src, .defnInfo d, name)
  let (recFn, body, type) ← if stx[5].isNone then do
    let equationName := Compiler.mkUnsafeRecName info.name
    let some (.defnInfo recFn) := src.find? equationName | throwError "missing recursive equations"
    unless recFn.safety == .partial && recFn.all == [equationName] do throwError "expected a single recursive definition"
    let body ← if !stx[7].isNone then
      pure ((InitKernelPort.translate InitKernelPort.portName recFn.value).replace fun e =>
        if e.isConstOf (Compiler.mkUnsafeRecName name) then some (.const name e.constLevels!) else none)
      else if stx[6].isNone then ofExcept (translateRecursiveBody src recFn name) else
      withoutExporting do
        ofExcept (translateWithPrivateProofs src (← getEnv) (← getMainModule) recFn.value
          (stx[6][1].getSepArgs.map Syntax.getId) (some (recFn.name, name)))
    pure (recFn, body, ← liftCoreM (sourceType src recFn.type (!stx[7].isNone)))
  else do
    let .defnInfo d ← getConstInfo name | throwError "expected a strict definition"
    let body ← liftTermElabM do
      let term ← Term.elabTermEnsuringType stx[5][1] d.type
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars term
    pure (d, body, d.type)
  -- A public recursive function may call helpers from private imports in its compiled equation.
  liftCoreM <| withoutExporting do
    for dep in body.getUsedConstants do
      unless (← getEnv).contains dep do throwError "missing equation dependency {dep}"
    let tmp := {recFn with
      name := Compiler.mkUnsafeRecName name
      all := [Compiler.mkUnsafeRecName name]
      safety := .safe
      type, value := body}
    let some pos := stx[4].isNatLit? | throwErrorAt stx[4] "expected a structural argument position"
    if pos == 0 then throwErrorAt stx[4] "argument positions start at one"
    Meta.MetaM.run' <| checkConstructorEquations name tmp.levelParams tmp.type body (pos - 1)
    compileStructuralEquation name tmp
end OmegaChecks.InitCompiler
