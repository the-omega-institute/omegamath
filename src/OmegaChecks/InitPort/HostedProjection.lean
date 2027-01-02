import Lean
import Lean.Replay
import OmegaChecks.Interface
import OmegaChecks.InitPort.HostedBitwise
import OmegaChecks.InitCompiler.AutoParam
import OmegaChecks.InitCompiler.StrictRule

/-! Share pinned physical roots with an ordinary Lean importer. -/

open Lean

namespace OmegaChecks.HostedProjection

private def parts (path : System.FilePath) := #[path, path.addExtension "server", path.addExtension "private"]

private def frontends (names : Array Name) : Array Name :=
  if names.contains `OmegaInit.Tactics then OmegaChecks.InitCompiler.AutoParam.hostedModules else #[]

private def frontendParts (p : System.FilePath) :=
  parts p ++ #[p.withExtension "ir", (p.withExtension "ir").addExtension "sig"]

private def sameImplementation (ported pinned : ConstantInfo) : Bool := Id.run do
  unless ported.name == pinned.name && ported.levelParams == pinned.levelParams &&
      ported.type.equal pinned.type do return false
  if OmegaChecks.InitPort.CompilerMarkers.valid ported then
    return pinned.isAxiom && pinned.isUnsafe
  if let .thmInfo _ := ported then return pinned matches .thmInfo _
  unless ported == pinned do return false
  unless (ported.value? (allowOpaque := true)).map ExprStructEq.mk ==
      (pinned.value? (allowOpaque := true)).map ExprStructEq.mk do return false
  if let .recInfo a := ported then
    let .recInfo b := pinned | return false
    return (a.rules.zip b.rules).all (fun (x, y) => x.rhs.equal y.rhs)
  return true

/-- The literal enum eliminator uses the isolated implementation of False.elim.
Unfold that helper at each actual universe and check its entire body in the pinned kernel. -/
private def sameEnumEliminator (isolated pinned : Environment) (ported official : ConstantInfo) : Bool := Id.run do
  unless ported.name == `noConfusionEnum && ported.name == official.name &&
      ported.levelParams == official.levelParams && ported.type.equal official.type do return false
  let some (.defnInfo elim) := isolated.find? `Omega.False.elim | return false
  let .defnInfo raw := ported | return false
  let .defnInfo original := official | return false
  let value := raw.value.replace fun e => match e with
    | .const `Omega.False.elim us => some (elim.value.instantiateLevelParams elim.levelParams us)
    | _ => none
  let .ok type := Kernel.check pinned {} value | return false
  return Kernel.isDefEqGuarded pinned {} type original.type &&
    Kernel.isDefEqGuarded pinned {} value original.value

private def physicalRoot (name : Name) : Bool :=
  name.getRoot != `Omega && !(`_private.OmegaInit).isPrefixOf name

private def renameTerm (moved : NameSet) (value : Expr) : Expr :=
  value.replace fun e => match e with
    | .const n us => if moved.contains n then some (.const (`Omega ++ n) us) else none
    | _ => none

private def relocate (moved : NameSet) (ci : ConstantInfo) : ConstantInfo := Id.run do
  if !(moved.contains ci.name || ci.getUsedConstantsAsSet.toArray.any moved.contains) then return ci
  let name := fun n => if moved.contains n then `Omega ++ n else n
  let term := renameTerm moved
  let base (v : ConstantVal) := {v with name := name v.name, type := term v.type}
  match ci with
  | .defnInfo v => return .defnInfo {v with toConstantVal := base v.toConstantVal, all := v.all.map name, value := term v.value}
  | .opaqueInfo v => return .opaqueInfo {v with toConstantVal := base v.toConstantVal, all := v.all.map name, value := term v.value}
  | .thmInfo v => return .thmInfo {v with toConstantVal := base v.toConstantVal, all := v.all.map name, value := term v.value}
  | .axiomInfo v => return .axiomInfo {v with toConstantVal := base v.toConstantVal}
  | .inductInfo v => return .inductInfo {v with toConstantVal := base v.toConstantVal}
  | .ctorInfo v => return .ctorInfo {v with toConstantVal := base v.toConstantVal}
  | .recInfo v => return .recInfo {v with toConstantVal := base v.toConstantVal, rules := v.rules.map fun r => {r with rhs := term r.rhs}}
  | .quotInfo v => return .quotInfo {v with toConstantVal := base v.toConstantVal}

private def needsDigitTransport (ci : ConstantInfo) : Bool :=
  let n := ci.name
  -- The source library proves this bound on the isolated digit recursion. The
  -- generated Init proof uses public testBit lemmas already valid in the hosted view.
  if n == `Omega.Nat.and_le_left then
    let stepsBound := mkPrivateNameCore `OmegaInit.Data.Nat.Bitwise.Lemmas `Omega.Nat.steps_and_le
    (ci.value? (allowOpaque := true)).any fun value => value.getUsedConstantsAsSet.contains stepsBound
  else
    [`Omega.Nat.bitwise.eq_def, `Omega.Nat.one_and_eq_mod_two, `Omega.Nat.testBit_bitwise,
     `Omega.Nat.bitwise_lt_two_pow, `Omega.Nat.and_lt_two_pow].contains
      ((privateToUserName? n).getD n)

/-- Transport first-order occurrences of the digit computation one at a time. The original
proof uses the isolated division and remainder. Each substitution is an equality of naturals. -/
private def transportDigits (env : Environment) (moved : NameSet) (certificate : Expr)
    (th : TheoremVal) : IO Expr := do
  let some (.defnInfo bitwise) := env.find? `Omega.Nat.bitwise
    | throw <| IO.userError "missing isolated bitwise"
  let slow := renameTerm moved bitwise.value
  let expandAnd (e : Expr) := Meta.deltaExpand e (· == `Nat.land) (allowOpaque := true)
  let work : MetaM Expr := Meta.forallTelescope th.type fun xs target => do
    let target ← Meta.zetaReduce (← expandAnd target)
    let target := renameTerm moved target
    let proof := (← expandAnd th.value).replace fun e =>
      if e.isConstOf `Omega.Nat.bitwise then some bitwise.value else none
    let mut result := mkAppN (renameTerm moved proof) xs
    let isCall := fun (e : Expr) => e.isAppOfArity `Omega.Nat.bitwise 3
    let mut remaining := target
    let mut calls := #[]
    while let some call := remaining.find? isCall do
      calls := calls.push call
      remaining := remaining.replace fun e => if e == call then some (mkNatLit 0) else none
    if calls.isEmpty then throwError "no binary digit computation in {th.name}"
    let mut converted := target
    for call in calls do
      converted := converted.replace fun e =>
        if e == call then some (mkAppN slow call.getAppArgs) else none
    for call in calls do
      let args := call.getAppArgs
      let before := mkAppN slow args
      let after := converted.replace fun e => if e == before then some call else none
      let motive ← Meta.withLocalDeclD `value (mkConst `Nat) fun v => do
        Meta.mkLambdaFVars #[v] (after.replace fun e => if e == call then some v else none)
      let equality := mkApp4 certificate args[0]! (mkApp (mkConst `Nat.succ) args[1]!) args[1]! args[2]!
      result := mkAppN (mkConst `Eq.subst [.succ .zero]) #[mkConst `Nat, motive, before, call, equality, result]
      converted := after
    Meta.mkLambdaFVars xs result
  work.run'.toIO' {fileName := "<hosted digit computation>", fileMap := default} {env}

/-- Check the pointwise equality even for a selected module that exports no digit theorem. -/
private def checkDigitComputation (source kernel : Environment) (moved : NameSet) (certificate : Expr) : IO Unit := do
  let some (.defnInfo bitwise) := kernel.find? `Omega.Nat.bitwise
    | throw <| IO.userError "missing hosted bitwise"
  let some (.defnInfo original) := source.find? bitwise.name
    | throw <| IO.userError "missing isolated bitwise"
  let slow := renameTerm moved original.value
  let work : MetaM (Expr × Expr) := Meta.forallTelescope bitwise.type fun xs _ => do
    let #[f, n, m] := xs | throwError "unexpected bitwise interface"
    let equality := mkApp4 certificate f (mkApp (mkConst `Nat.succ) n) n m
    let claim := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat)
      (mkAppN slow xs) (mkAppN (mkConst bitwise.name) xs)
    return (← Meta.mkLambdaFVars xs equality, ← Meta.mkForallFVars xs claim)
  let (proof, expected) ← work.run'.toIO'
    {fileName := "<hosted bitwise equality>", fileMap := default} {env := kernel}
  let .ok inferred := Kernel.check kernel {} proof
    | throw <| IO.userError "invalid hosted bitwise equality"
  unless Kernel.isDefEqGuarded kernel {} inferred expected do
    throw <| IO.userError "hosted bitwise differs from the isolated digit computation"

private def standaloneSyntax (env : Environment) (name : Name) : Bool :=
  let module := (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i]!
  if let some owner := OmegaChecks.InitCompiler.AutoParam.parserModule name then
    module == some owner
  else (module == some `OmegaInit.Tactics || module == some `OmegaInit.Notation) &&
    (OmegaChecks.InitCompiler.AutoParam.helperPrefix.isPrefixOf name ||
      OmegaChecks.InitCompiler.AutoParam.carrierName name ||
      OmegaChecks.InitCompiler.AutoParam.frontendRoots.contains name)

/-- Expose the strict quotient in a pinned statement using natural-number division notation. -/
private def overloadedNatQuotient? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity `Omega.HDiv.hDiv 6)
  let #[a, b, c, inst, dividend, divisor] := e.getAppArgs | none
  guard (a.isConstOf `Nat && b == a && c == a &&
    inst == mkApp2 (mkConst `Omega.instHDiv [.zero]) a (mkConst `Omega.Nat.instDiv))
  return mkApp2 (mkConst `Nat.div) dividend divisor

/-- Move a proof about the isolated subtraction algorithm across its equation with native division. -/
private def transportDivision (env : Environment) (moved : NameSet) (certificate : Expr)
    (th : TheoremVal) : IO Expr := do
  let some (.defnInfo d) := env.find? `Nat.div | throw <| IO.userError "missing isolated Nat.div"
  let work : MetaM Expr := Meta.forallTelescope th.type fun xs target => do
    let target := target.replace overloadedNatQuotient?
    let some call := target.find? (·.isAppOfArity `Nat.div 2) | throwError "missing quotient in {th.name}"
    let args := call.getAppArgs
    let before := renameTerm moved (mkAppN d.value args)
    let after := renameTerm moved call
    let motive ← Meta.withLocalDeclD `q (mkConst `Nat) fun q =>
      Meta.mkLambdaFVars #[q] (renameTerm moved (target.replace fun e => if e == call then some q else none))
    -- The zero branches of mod_add_div use the strict quotient's reduction.
    let expanded ← Meta.deltaExpand th.value (fun n => [`Omega.Nat.zero_div, `Omega.Nat.div_zero].contains n)
      (allowOpaque := true)
    let proof := (expanded.replace overloadedNatQuotient?).replace fun e =>
      if e.isConstOf `Nat.div then some d.value else none
    let result := mkAppN (renameTerm moved proof) xs
    let equality := mkApp2 certificate (renameTerm moved args[0]!) (renameTerm moved args[1]!)
    Meta.mkLambdaFVars xs (mkAppN (mkConst `Eq.subst [.succ .zero]) #[mkConst `Nat, motive, before, after, equality, result])
  work.run'.toIO' {fileName := "<hosted division substitution>", fileMap := default} {env}

/-- In the hosted kernel Nat.mod no longer has literal reduction, but the
quotient in mod_def computes through the hosted division wrapper. Use the
strict equation only when the kernel confirms the exact closed remainder. -/
private def closedRemainder? (env : Environment) (r b : Expr) : Option Expr := do
  let #[m, k] ← if r.isAppOfArity `Nat.mod 2 then some r.getAppArgs else do
    guard (r.isAppOfArity `Omega.HMod.hMod 6)
    let #[a, b, c, inst, m, k] := r.getAppArgs | none
    guard (a.isConstOf `Nat && b == a && c == a &&
      inst == mkApp2 (mkConst `Omega.instHMod [.zero]) a (mkConst `Omega.Nat.instMod))
    pure #[m, k]
    | none
  for arg in #[m, k] do
    let n ← arg.getAppArgs[1]?.bind Expr.rawNatLit?
    guard (arg == mkNatLit n)
  let proof := mkApp2 (mkConst `Omega.Nat.mod_def) m k
  let .ok ty := Kernel.check env {} proof | none
  guard (Kernel.isDefEqGuarded env {} ty (mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) r b))
  return proof

private def transportRemainder? (env : Environment) (e : Expr) : Option Expr := do
  if e.isAppOfArity `Nat.eq_of_beq_eq_true 3 then
    let #[r, z, h] := e.getAppArgs | none
    guard (r.isAppOfArity `Nat.mod 2 && z.isConstOf `Nat.zero && h.isAppOfArity `Omega.eagerReduce 2)
    let proof ← closedRemainder? env r z
    guard (Kernel.check env {} e).isOk
    return proof
  -- In a congruence the final remainder may have been reduced implicitly.
  -- Supply that last equality instead of reducing it during type checking.
  guard (e.isAppOfArity `congrArg 6)
  let #[α, β, a, b, f, step] := e.getAppArgs | none
  guard (α.isConstOf `Nat && step.isAppOfArity `Eq.trans 6)
  let #[ty, x, _, r, _, _] := step.getAppArgs | none
  guard (ty == α && x == a && r.isAppOfArity `Omega.HMod.hMod 6)
  let n ← b.getAppArgs[1]?.bind Expr.rawNatLit?
  guard (b == mkNatLit n)
  let eq ← closedRemainder? env r b
  let proof := mkApp6 (mkConst `Eq.trans [.succ .zero]) α a r b step eq
  return mkApp6 e.getAppFn α β a b f proof

private def hostedConstant (env : Environment) (moved : NameSet) (certificate division : Expr)
    (ci : ConstantInfo) : IO ConstantInfo := do
  -- Overloaded remainders refer to Nat.mod through the instance, so transport
  -- these before relocate's fast path for terms with no direct reference.
  let ci := match ci with
    | .thmInfo th =>
      if moved.contains `Nat.mod && moved.contains `Nat.div then
        let used := th.value.getUsedConstantsAsSet
        if used.contains `Omega.eagerReduce || used.contains `Omega.HMod.hMod then
          .thmInfo {th with value := th.value.replace (transportRemainder? env)}
        else ci
      else ci
    | _ => ci
  let changed := relocate moved ci
  if ci.name == `Nat.div && moved.contains ci.name then
    let some (.defnInfo d) := env.find? ci.name | throw <| IO.userError "missing isolated Nat.div"
    let .defnInfo out := relocate moved (.defnInfo d) | unreachable!
    return .defnInfo {out with value := mkConst `Nat.div}
  if moved.contains `Nat.div && [`Omega.Nat.le_div_iff_mul_le, `Omega.Nat.div_zero,
      `Omega.Nat.zero_div, `Omega.Nat.mod_add_div].contains ci.name then
    if let .thmInfo th := ci then
      if let .thmInfo out := changed then
        return .thmInfo {out with value := ← transportDivision env moved division th}
  let original := ci.name.replacePrefix `Omega .anonymous
  if ci.name.getRoot == `Omega && OmegaChecks.InitCompiler.AutoParam.hasDefaults original then
    let type := OmegaChecks.InitCompiler.AutoParam.annotate original changed.type
    unless (type.find? fun e => e.isAppOfArity `autoParam 2 &&
        (e.appArg!.constName?).any OmegaChecks.InitCompiler.AutoParam.tactics.contains).isSome do
      throw <| IO.userError s!"unexpected strict defaults in {ci.name}"
    match changed with
    | .defnInfo d => return .defnInfo {d with type}
    | .thmInfo t => return .thmInfo {t with type}
    | .axiomInfo a => return .axiomInfo {a with type}
    | .ctorInfo c => return .ctorInfo {c with type}
    | _ => throw <| IO.userError s!"unexpected default annotation on {ci.name}"
  unless moved.contains `Nat.xor do return changed
  if ci.name == `Omega.Nat.bitwise then
    if let some (.defnInfo impl) := env.find? ci.name then
      let digitMod := mkLambda `x .default (mkConst `Nat) <| mkLambda `y .default (mkConst `Nat) <|
        mkApp2 (mkConst `Nat.sub) (.bvar 1) (mkApp2 (mkConst `Nat.mul) (.bvar 0)
          (mkApp2 (mkConst `Nat.div) (.bvar 1) (.bvar 0)))
      let body := impl.value.replace fun e => if e.isConstOf `Nat.mod then some digitMod else none
      return .defnInfo {impl with value := body}
  if ci.name == `Nat.xor then
    if let some (.defnInfo impl) := env.find? ci.name then
      return relocate moved (.defnInfo impl)
  if needsDigitTransport ci then
    if let .thmInfo th := ci then
      if let .thmInfo out := changed then
        return .thmInfo {out with value := ← transportDigits env moved certificate th}
  return changed

/-- Reindex imported simp rules when a physical arithmetic declaration moves in the hosted view. -/
private def relocateSimp (moved : NameSet) (entry : Meta.SimpEntry) : Meta.SimpEntry := Id.run do
  let rename := fun n => if moved.contains n then `Omega ++ n else n
  match entry with
  | .toUnfold n => return .toUnfold (rename n)
  | .toUnfoldThms n thms => return .toUnfoldThms (rename n) (thms.map rename)
  | .thm r =>
    let origin := match r.origin with
      | .decl n post inv => .decl (rename n) post inv
      | other => other
    let keys := r.keys.map fun
      | .const n a => .const (rename n) a
      | .proj n i a => .proj (rename n) i a
      | key => key
    return .thm {r with origin, keys, proof := renameTerm moved r.proof}

/-- Visit the public syntax dependency before a private path loads only its IR.
Otherwise the imported macro table can refer to an unavailable declaration. -/
private def parserImports (owner : Name) (imports : Array Import) : Array Import := Id.run do
  let (syntaxOwner, earlier) ← match owner with
    | `OmegaInit => pure (`OmegaInit.TacticsExtra, `OmegaInit.Data)
    | `OmegaInit.Data.List.Basic => pure (`OmegaInit.Grind.Tactics, `OmegaInit.Grind.Util)
    | _ => return imports
  let some before := imports.findIdx? (fun i => i.module == earlier && (owner == `OmegaInit || !i.isExported))
    | return imports
  let some syntaxIndex := imports.findIdx? (fun i => i.module == syntaxOwner && i.isExported)
    | return imports
  if syntaxIndex ≤ before then return imports
  return (imports.eraseIdx! syntaxIndex).insertIdx! before imports[syntaxIndex]!

/-- The module of Lean's `Init` that registers the parser `decl`, if there is one. -/
private def pinnedParser? (pinned : Environment) (decl : Name) : Option Name := do
  let owner := pinned.allImportedModuleNames[← pinned.getModuleIdxFor? decl]!
  guard (owner.getRoot == `Init)
  return owner

private def parserName : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry → Option Name
  | .global (.parser _ decl _) | .scoped _ (.parser _ decl _) => some decl
  | _ => none

/-- Leave out the parsers that Lean's `Init` registers itself. The hosted module imports their owners.
A second registration reads the same notation twice, which makes it ambiguous. -/
private def withoutPinnedParsers (env pinned : Environment) (idx : ModuleIdx) (level : OLeanLevel)
    (entries : Array (Name × Array EnvExtensionEntry)) : IO (Array (Name × Array EnvExtensionEntry)) :=
  entries.mapM fun (name, stored) => do
    let ext := Parser.parserExtension.ext
    unless name == ext.name do return (name, stored)
    let read := ext.getModuleEntries env idx (level := level)
    unless read.size == stored.size do throw <| IO.userError "unexpected parser metadata"
    return (name, (stored.zip read).filterMap fun (raw, entry) =>
      if ((parserName entry).bind (pinnedParser? pinned)).isSome then none else some raw)

/-- Whether a module that carries code under the name `n` needs Lean's attributes of `n` beside it.
A file that loads this module before Lean's `Init` takes the attributes of `n` from here. -/
private def hasPinnedAttributes (pinned : Environment) (n : Name) : Bool :=
  isMarkedMeta pinned n || isProtected pinned n ||
    !(getReducibilityStatusCore pinned n matches .semireducible)

/-- Write the hosted form of one module if it differs, and return the imports of that form. -/
private def project (source output : System.FilePath) (env pinned : Environment) (moved : NameSet) (certificate division : Expr) (owner : Name) : IO (Array Import) := do
  let raw := modToFilePath source owner "olean"
  let path := modToFilePath output owner "olean"
  let strict := (← readModuleDataParts (parts raw)).map Prod.fst
  let original := owner.replacePrefix `OmegaInit `Init
  let idx := (env.getModuleIdx? owner).get!
  let mut shared : NameSet := {}
  for ci in strict[2]!.constants do
    if standaloneSyntax env ci.name then
      shared := shared.insert ci.name
      continue
    unless owner.getRoot == `OmegaInit && physicalRoot ci.name && !moved.contains ci.name do continue
    if let some target := pinned.find? ci.name then
      unless sameImplementation ci target || sameEnumEliminator env pinned ci target do throw <| IO.userError s!"incompatible physical root {owner}/{ci.name}"
      shared := shared.insert ci.name
  let affected := strict[2]!.constants.any fun ci =>
    moved.contains ci.name || ci.getUsedConstantsAsSet.toArray.any moved.contains ||
    (moved.contains `Nat.xor && (ci.name == `Omega.Nat.bitwise || needsDigitTransport ci))
  let hasDefaults := strict[2]!.constNames.any fun n =>
    n.getRoot == `Omega && OmegaChecks.InitCompiler.AutoParam.hasDefaults (n.replacePrefix `Omega .anonymous)
  let simp := Meta.simpExtension.ext
  let hasSimp := !(simp.getModuleEntries env idx (level := .private)).isEmpty
  let terminationSyntax := #[`OmegaInit.WFTactics, `OmegaInit.Data.Array.Mem].contains owner
  let syntaxModule := if owner == `OmegaInit.Grind.Annotated then some `Init.Grind.Annotated
    else if terminationSyntax then some `OmegaChecks.InitCompiler.TerminationSyntax
    else if owner == `OmegaInit.Data.Array.Subarray then some `OmegaChecks.InitCompiler.SubarraySyntax
    else if #[`OmegaInit.RCases, `OmegaInit.Grind.Propagator, `OmegaInit.Grind.Lint, `OmegaInit.Grind.Attr, `OmegaInit.Grind.Interactive, `OmegaInit.Grind.Tactics, `OmegaInit.Sym.Simp.SimprocDSL, `OmegaInit.Sym.DSimp.DSimprocDSL, `OmegaInit.Internal.Order.Tactic].contains owner then some (owner.replacePrefix `OmegaInit `Init)
    else if #[`OmegaInit.Simproc, `OmegaInit.CbvSimproc].contains owner then some `OmegaChecks.InitCompiler.SimprocSyntax
    else if owner == `OmegaInit.MacroTrace then some `OmegaChecks.InitCompiler.HostedInterpolation
    else if owner == `OmegaInit.Try then some `Init.Try
    else if owner == `OmegaInit.Guard then some `Init.Guard
    else if owner == `OmegaInit.Meta then some `Init.Meta
    else if #[`OmegaInit.GetElem, `OmegaInit.Control.Basic].contains owner then some `OmegaChecks.InitCompiler.OperatorSyntax
    else if owner == `OmegaInit.Data.List.Notation then some `OmegaChecks.InitCompiler.ListLiteralSyntax
    else if owner == `OmegaInit.BinderPredicates then some `OmegaChecks.InitCompiler.BinderSyntax
    else if owner == `OmegaInit.NotationExtra then some `OmegaChecks.InitCompiler.ExplicitBinderSyntax
    else if owner == `OmegaInit.TacticsExtra then some `OmegaChecks.InitCompiler.ExtraTacticSyntax
    else if #[`OmegaInit.Data.Array.Perm, `OmegaInit.Data.Vector.Perm].contains owner then
      some `OmegaChecks.InitCompiler.ArrayPermSyntax
    else if owner == `OmegaInit.Data.Range.Polymorphic.PRange then some `OmegaChecks.InitCompiler.PolymorphicRangeSyntax
    else if owner == `OmegaInit.Data.Range.Basic then some `OmegaChecks.InitCompiler.RangeSyntax else none
  let syntaxModule := syntaxModule.filter fun _ => !(Parser.parserExtension.ext.getModuleEntries env idx).isEmpty
  let hasRangeMacro := OmegaChecks.InitCompiler.AutoParam.polymorphicRangeMacros.any (·.1 == owner) &&
    !(Elab.macroAttribute.ext.ext.getModuleEntries env idx).isEmpty
  let syntaxModule := if hasRangeMacro then some `OmegaChecks.InitCompiler.RangeSyntax else syntaxModule
  let hasBitVecNotation := owner == `OmegaInit.Data.BitVec.Basic &&
    !(Parser.parserExtension.ext.getModuleEntries env idx).isEmpty
  let hasInterpolation := #[`OmegaInit.Data.ToString.Macro, `OmegaInit.Data.Format.Macro].contains owner &&
    !(Parser.parserExtension.ext.getModuleEntries env idx).isEmpty
  let parserOwners := (Parser.parserExtension.ext.getModuleEntries env idx (level := .private)).foldl (init := #[])
    fun owners entry => match (parserName entry).bind (pinnedParser? pinned) with
      | some module => if owners.contains module then owners else owners.push module
      | none => owners
  let described := strict[2]!.extraConstNames.filter (hasPinnedAttributes pinned)
  let reorder := parserImports owner strict[2]!.imports != strict[2]!.imports
  if shared.isEmpty && !affected && !hasDefaults && !hasSimp && !hasBitVecNotation &&
      !hasInterpolation && syntaxModule.isNone && parserOwners.isEmpty && described.isEmpty && !reorder then return strict[2]!.imports
  IO.FS.createDirAll path.parent.get!
  let mut outputParts := #[]
  let mut hostedImports := #[]
  for data in strict, file in parts path, level in #[OLeanLevel.exported,.server,.private] do
    let remaining := data.constants.filter fun ci => !shared.contains ci.name
    let constants ← remaining.mapM (hostedConstant env moved certificate division)
    let mut metadata := (← mkEmptyEnvironment).setMainModule owner
    for (aliasName, target) in aliasExtension.getModuleEntries env idx (level := level) do
      let target := if moved.contains target then `Omega ++ target else target
      if aliasName != target then metadata := addAlias metadata aliasName target
    let renamed := fun n => if moved.contains n then `Omega ++ n else n
    for n in protectedExt.getModuleEntries env idx (level := level) do
      metadata := addProtected metadata (renamed n)
    for (n, status) in reducibilityCoreExt.getModuleEntries env idx (level := level) do
      -- A hosted modulo uses its checked recurrence in place of the kernel's literal reduction.
      let expose := (moved.contains `Nat.div && n == `Nat.div) ||
        (moved.contains `Nat.xor && [`Nat.xor, `Omega.Nat.bitwise].contains n) ||
        (moved.contains `Nat.mod && n == `Omega.Nat.modCore)
      let status := if expose then .semireducible else status
      metadata := reducibilityCoreExt.addEntry (asyncDecl := renamed n) metadata (renamed n, status)
    for n in described do
      if isMarkedMeta pinned n then metadata := markMeta metadata n
      if isProtected pinned n then metadata := addProtected metadata n
      metadata := reducibilityCoreExt.addEntry (asyncDecl := n) metadata (n, getReducibilityStatusCore pinned n)
    unless described.isEmpty do
      for n in data.constNames ++ data.extraConstNames do
        if isMarkedMeta env n then metadata := markMeta metadata n
    let native := Compiler.implementedByAttr.ext
    for (decl, impl) in native.getModuleEntries env idx (level := level) do
      metadata := native.addEntry (asyncDecl := decl) metadata (decl, impl)
    for entry in simp.getModuleEntries env idx (level := level) do
      let entry := match entry with
        | .global e => .global (relocateSimp moved e)
        | .scoped ns e => .scoped ns (relocateSimp moved e)
      metadata := simp.addEntry metadata entry
    let replaced := #[aliasExtension.name, protectedExt.name, reducibilityCoreExt.name, native.name, simp.name]
    let replaced := if described.isEmpty then replaced else replaced.push OmegaChecks.InitCompiler.AutoParam.metaTable
    -- The host has already imported the pinned global parser. Re-registering it builds
    -- two identical parse trees. Only the strict namespace's scoped parser is additional.
    let replaced ← if #[`OmegaInit.RCases, `OmegaInit.Grind.Annotated, `OmegaInit.Grind.Propagator, `OmegaInit.Grind.Lint, `OmegaInit.Grind.Attr, `OmegaInit.Grind.Tactics, `OmegaInit.Sym.Simp.SimprocDSL, `OmegaInit.Sym.DSimp.DSimprocDSL, `OmegaInit.Simproc, `OmegaInit.CbvSimproc, `OmegaInit.MacroTrace, `OmegaInit.Try, `OmegaInit.Guard, `OmegaInit.Meta, `OmegaInit.Tactics, `OmegaInit.Data.List.Notation, `OmegaInit.GetElem, `OmegaInit.Control.Basic, `OmegaInit.Data.Range.Polymorphic.PRange].contains owner || hasInterpolation || terminationSyntax then
      pure (replaced.push Parser.parserExtension.ext.name)
    else if hasBitVecNotation || owner == `OmegaInit.Grind.Interactive then do
      let ext := Parser.parserExtension
      for entry in ext.ext.getModuleEntries env idx (level := level) do
        let .scoped ns stored := entry | continue
        let active : Parser.ParserExtension.Entry ← match stored with
          | .token value => pure (.token value)
          | .parser cat decl prio => do
            let (leading, p) ← (Parser.mkParserOfConstant (ext.getState pinned).categories decl)
              {env := pinned, opts := {}}
            pure (.parser cat decl leading p prio)
          | _ => throw <| IO.userError "unexpected scoped bitvector parser metadata"
        metadata := ext.addScopedEntry metadata ns active
      pure (replaced.push ext.ext.name)
    else pure replaced
    let replaced := if #[`OmegaInit.Grind.Tactics, `OmegaInit.Grind.Propagator, `OmegaInit.Grind.Interactive, `OmegaInit.Simproc, `OmegaInit.CbvSimproc, `OmegaInit.MacroTrace, `OmegaInit.Try, `OmegaInit.Meta].contains owner then replaced.push Elab.macroAttribute.ext.ext.name else replaced
    let mut redirects := #[]
    for n in data.constNames do
      if moved.contains n && (env.find? n).any (· matches .defnInfo _) then
        metadata := native.addEntry (asyncDecl := `Omega ++ n) metadata (`Omega ++ n, n)
        redirects := redirects.push (`Omega ++ n)
    -- Parametric attributes use binary search on import. Export the redirections
    -- together with the original entries so Lean sorts the entire table.
    let dataMeta ← mkModuleData metadata .private
    let entries := (← withoutPinnedParsers env pinned idx level data.entries).filter (fun e => !replaced.contains e.1) ++
      dataMeta.entries.filter (fun e => replaced.contains e.1 && !e.2.isEmpty)
    let imports := if shared.isEmpty && redirects.isEmpty then data.imports else data.imports.push {module := original}
    let imports := if hasBitVecNotation then
      imports.push {module := `OmegaChecks.InitCompiler.HostedBitVec, isMeta := true}
    else imports
    let imports := if hasInterpolation then imports.push {module := `OmegaChecks.InitCompiler.HostedInterpolation, isMeta := true} else imports
    let imports := if hasDefaults then
      imports.push {module := `OmegaChecks.InitCompiler.HostedLexDefault, isMeta := true}
    else imports
    let imports := if let some module := syntaxModule then imports.push {module, isMeta := true} else imports
    let imports := parserOwners.foldl (init := imports) fun imports module =>
      if imports.any (·.module == module) then imports else imports.push {module, isMeta := true}
    let result := { data with
      constants
      constNames := constants.map (·.name)
      entries
      imports := parserImports owner imports
      extraConstNames := data.extraConstNames.filter (!shared.contains ·) }
    outputParts := outputParts.push (file, result)
    hostedImports := result.imports
  saveModuleDataParts owner outputParts
  return hostedImports

/-- A strict rule gives way to Lean's own rule in every file that loads the module of `hostMarker`.
The projected library must not load that module itself. Otherwise a file with `prelude` would read
the notation as Lean's. -/
private def checkHostMarker (pinned : Environment) (imports : Array Import) : IO Unit := do
  let some idx := pinned.getModuleIdxFor? OmegaChecks.InitCompiler.StrictRule.hostMarker
    | return
  let owner := pinned.allImportedModuleNames[idx]!
  let mut reached : NameSet := {}
  let mut waiting := imports.map (·.module)
  repeat
    let some name := waiting.back? | break
    waiting := waiting.pop
    if reached.contains name then continue
    reached := reached.insert name
    if let some idx := pinned.getModuleIdx? name then
      waiting := waiting ++ pinned.header.moduleData[idx]!.imports.map (·.module)
  if reached.contains owner then
    throw <| IO.userError s!"the hosted library loads {owner}, which marks the files with Lean's whole Init"

def write (source output : System.FilePath) (names : Array Name)
    (referencePath? : Option System.SearchPath := none) : IO Unit := do
  unless names.all (fun n => #[`OmegaInit, `OmegaMathlib, `OmegaMath].contains n.getRoot) do
    throw <| IO.userError "expected isolated mathematical library modules"
  if let some paths := referencePath? then searchPathRef.set paths else initSearchPath (← findSysroot)
  let certificates ← importModules #[{module := `OmegaChecks.InitPort.HostedBitwise}] {} (level := .private)
  let references ← searchPathRef.get
  let upstream := names.filter (·.getRoot == `OmegaInit)
  let imports := upstream.map fun n => {module := n.replacePrefix `OmegaInit `Init, importAll := true : Import}
  let toolchain ← getLibDir (← findSysroot)
  searchPathRef.set (toolchain :: references)
  let pinnedImports := imports ++ (frontends names).map fun m => {module := m, importAll := true}
  -- The scoped grind and bitvector descriptors are rebuilt using the pinned grammar.
  -- Their referenced syntax categories are installed by parser environment extensions.
  unsafe enableInitializersExecution
  let pinned ← importModules pinnedImports {} (level := .private) (loadExts := true)
  for mod in frontends names do
    let src ← findOLean mod
    let dst := modToFilePath output mod "olean"
    IO.FS.createDirAll dst.parent.get!
    for part in frontendParts src, dest in frontendParts dst do
      IO.FS.writeBinFile dest (← IO.FS.readBinFile part)
  searchPathRef.set [source]
  let env ← importModules (names.map fun n => {module := n, importAll := true}) {} (level := .private)
  let mut moved : NameSet := {}
  for n in #[`Nat.div, `Nat.mod, `Nat.gcd, `Nat.land, `Nat.xor] do
    if let some raw := env.find? n then
      let some host := pinned.find? n | throw <| IO.userError s!"missing official {n}"
      unless sameImplementation raw host do
        unless raw.type.equal host.type && raw matches .defnInfo _ do throw <| IO.userError s!"invalid arithmetic interface for {n}"
        OmegaChecks.Interface.checkInstalledEquation env certificates n
        moved := moved.insert n
  let some (.thmInfo same) := certificates.find? `OmegaChecks.InitPort.HostedBitwise.sameSteps
    | throw <| IO.userError "missing hosted bitwise certificate"
  let localProof := fun n => [`OmegaChecks.InitPort.HostedBitwise, `OmegaChecks.Interface.Equations.Division].any fun mod =>
    certificates.getModuleIdx? mod == certificates.getModuleIdxFor? n
  let certificate ← (Meta.deltaExpand same.value localProof (allowOpaque := true)).toIO'
    {fileName := "<hosted bitwise certificate>", fileMap := default} {env := certificates}
  let some (.thmInfo divEq) := certificates.find? `OmegaChecks.InitPort.HostedBitwise.sameDiv
    | throw <| IO.userError "missing division equation"
  let axioms ← (collectAxioms divEq.name : CoreM _).toIO'
    {fileName := "<hosted division>", fileMap := default} {env := certificates}
  unless axioms.isEmpty do throw <| IO.userError s!"hosted division certificate depends on {axioms}"
  let division ← (Meta.deltaExpand divEq.value localProof (allowOpaque := true)).toIO'
    {fileName := "<hosted division>", fileMap := default} {env := certificates}
  let certificate := mkApp2 certificate (renameTerm moved (mkConst `Nat.mod)) (mkConst `Omega.Nat.mod_def)
  let operations := moved
  for (n, ci) in env.constants.toList do
    if ci.isTheorem && operations.toArray.any (·.isPrefixOf n) then moved := moved.insert n
  let mut terms := {}
  for (n,ci) in env.constants.toList do
    if !standaloneSyntax env n && (moved.contains n || !pinned.contains n) then
      let changed ← hostedConstant env moved certificate division ci
      terms := terms.insert changed.name changed
  let checked ← pinned.toKernelEnv.replay terms
  let kernel := Environment.ofKernelEnv checked
  for (n, ci) in env.constants.toList do
    if n.getRoot == `Omega && OmegaChecks.InitCompiler.AutoParam.hasDefaults (n.replacePrefix `Omega .anonymous) then
      let some hosted := kernel.find? n | throw <| IO.userError s!"missing hosted {n}"
      unless Kernel.isDefEqGuarded kernel {} hosted.type (renameTerm moved ci.type) do
        throw <| IO.userError s!"hosted {n} differs from its isolated type"
  if moved.contains `Nat.xor then
    checkDigitComputation env (Environment.ofKernelEnv checked) moved certificate
  -- Each physical proof occurrence has a body, including duplicated public equations.
  for data in env.header.moduleData do
    for ci in data.constants do
      if let .thmInfo t := ci then
        let name := if moved.contains t.name then `Omega ++ t.name else t.name
        let some canonical := terms[name]? | continue
        let some body := (← hostedConstant env moved certificate division ci).value? (allowOpaque := true) | unreachable!
        if (canonical.value? (allowOpaque := true)).any (·.equal body) then continue
        let kernel := Environment.ofKernelEnv checked
        let .ok type := Kernel.check kernel {} body | throw <| IO.userError s!"invalid hosted proof {name}"
        unless Kernel.isDefEqGuarded kernel {} type (renameTerm moved t.type) do
          throw <| IO.userError s!"hosted proof type mismatch for {name}"
  let mut imports := #[]
  for name in names do
    imports := imports ++ (← project source output env pinned moved certificate division name)
  checkHostMarker pinned imports


/-- Compare imported foundation bytes with the kernel-replayed projection of the isolated library. -/
def verify (source view : System.FilePath) (names : Array Name) (referencePath : System.SearchPath) : IO Unit :=
  IO.FS.withTempDir fun tmp => do
    write source tmp names (some referencePath)
    for frontend in frontends names do
      for file in frontendParts (modToFilePath "." frontend "olean") do
        unless (← IO.FS.readBinFile (tmp / file)) == (← IO.FS.readBinFile (view / file)) do
          throw <| IO.userError s!"hosted frontend differs from the checked implementation for {file}"
    for owner in names do
      let rel := modToFilePath "." owner "olean"
      for file in parts rel do
        let generated := tmp / file
        let expected := if ← generated.pathExists then generated else source / file
        unless (← IO.FS.readBinFile expected) == (← IO.FS.readBinFile (view / file)) do
          throw <| IO.userError s!"hosted projection differs from isolated source for {file}"

end OmegaChecks.HostedProjection
