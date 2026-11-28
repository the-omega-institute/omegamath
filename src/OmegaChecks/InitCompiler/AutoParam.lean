module
public import Lean
import all Lean.Compiler.MetaAttr
import OmegaChecks.InitCompiler.HostedLexDefault

/-! Keep the syntax read by the Lean elaborator in its native representation. -/

open Lean
namespace OmegaChecks.InitCompiler.AutoParam

public def tactic := `OmegaChecks.InitCompiler.HostedLexDefault.tactic
public def helperPrefix := mkPrivateNameCore `OmegaInit.Tactics `OmegaInitFrontend
public def carrierName (name : Name) :=
  name == `autoParam || (`Lean.Syntax).isPrefixOf name

private def rename (original isolated : Environment) (name : Name) : Name :=
  if carrierName name || name == tactic then name
  else if isolated.contains (helperPrefix ++ name) then helperPrefix ++ name
  else if let some a := original.find? name then
    if isolated.getModuleIdxFor? name == isolated.getModuleIdx? `OmegaInit.Prelude &&
        isolated.find? name == some a then name else helperPrefix ++ name
  else helperPrefix ++ name

private partial def translate (mapName : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (mapName n) us)
    | .proj n i x => some (.proj (mapName n) i (translate mapName x))
    | .lit (.strVal s) =>
      let chars := mkConst (mapName `Char)
      let nil := mkApp (mkConst (mapName `List.nil) [.zero]) chars
      let list := s.toList.foldr (init := nil) fun c xs =>
        mkApp3 (mkConst (mapName `List.cons) [.zero]) chars
          (mkApp (mkConst (mapName `Char.ofNat)) (mkRawNatLit c.toNat)) xs
      some (mkApp (mkConst (mapName `String.ofList)) list)
    | _ => none

private def copyConstant (mapName : Name → Name) (ci : ConstantInfo) : ConstantInfo := Id.run do
  let term := translate mapName
  let base (v : ConstantVal) := {v with name := mapName v.name, type := term v.type}
  match ci with
  | .defnInfo v => return .defnInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName, value := term v.value}
  | .thmInfo v => return .thmInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName, value := term v.value}
  | .opaqueInfo v => return .opaqueInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName, value := term v.value}
  | .inductInfo v => return .inductInfo {v with
      toConstantVal := base v.toConstantVal
      ctors := v.ctors.map mapName, all := v.all.map mapName}
  | .ctorInfo v => return .ctorInfo {v with toConstantVal := base v.toConstantVal, induct := mapName v.induct}
  | .recInfo v => return .recInfo {v with
      toConstantVal := base v.toConstantVal
      all := v.all.map mapName
      rules := v.rules.map fun r => {r with ctor := mapName r.ctor, rhs := term r.rhs}}
  | _ => return ci

private abbrev Decls := Std.HashMap Name ConstantInfo

private def syntaxClosure (original isolated : Environment) (checkInstalled := false) : CoreM Decls := do
  let mapName := rename original isolated
  let mut todo := [tactic, `autoParam]
  let mut seen : NameSet := {}
  let mut decls := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := original.find? n | throwError "missing syntax dependency {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial then throwError "invalid syntax dependency {n}"
    let installed := mapName n
    let support := installed == tactic || carrierName installed || helperPrefix.isPrefixOf installed
    if isolated.contains installed && !(checkInstalled && support) then continue
    if checkInstalled then
      if let .inductInfo i := ci then
        let nested := (List.range' 1 i.numNested).map (mkRecName i.all.head!).appendIndexAfter
        todo := i.all.map mkRecName ++ nested ++ i.ctors ++ todo
    let copied := copyConstant mapName ci
    decls := decls.insert copied.name copied
    let terms := ci.type :: (ci.value? (allowOpaque := true)).toList
    if terms.any (fun e => (e.find? fun v => v matches .lit (.strVal _)).isSome) then
      todo := [`List.nil, `List.cons, `Char, `Char.ofNat, `String.ofList] ++ todo
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  return decls

private partial def addSyntaxConstant (decls : Decls) (n : Name) : StateT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := decls[n]? | return
  for dep in ci.getUsedConstantsAsSet do addSyntaxConstant decls dep
  if (← getEnv).contains n then return
  let decl ← match ci with
    | .defnInfo d => pure (.defnDecl d)
    | .thmInfo t => pure (.thmDecl t)
    | .opaqueInfo d => pure (.opaqueDecl d)
    | .inductInfo d =>
      let types ← d.all.mapM fun ind => do
        let i := decls[ind]!.inductiveVal!
        let ctors ← i.ctors.mapM fun c => do
          let .ctorInfo ctor := decls[c]! | throwError "missing constructor {c}"
          for dep in ctor.type.getUsedConstants do addSyntaxConstant decls dep
          return {name := c, type := ctor.type : Constructor}
        return {name := ind, type := i.type, ctors : InductiveType}
      pure (.inductDecl d.levelParams d.numParams types false)
    | .ctorInfo _ | .recInfo _ => return
    | _ => throwError "unsupported syntax dependency {n}"
  Lean.addDecl decl (forceExpose := true)

private def nativeClosure (original : Environment) : IO (NameMap IR.Decl) := do
  let mut pending := [tactic]
  let mut result : NameMap IR.Decl := {}
  while let n :: rest := pending do
    pending := rest
    if result.contains n then continue
    let some code := IR.findEnvDecl original n | throw <| IO.userError s!"missing native syntax operation {n}"
    if let .extern .. := code then
      let some idx := original.getModuleIdxFor? n | throw <| IO.userError s!"missing native owner {n}"
      unless (original.getModulePackageByIdx? idx).isNone do throw <| IO.userError s!"unexpected native package {n}"
    result := result.insert n code
    pending := (IR.collectUsedDecls original [code]).toList ++ pending
  return result

/-- Install a checked copy of the literal syntax type and the closed interpreter expression. -/
public def install : CoreM Unit := do
  let original ← importModules #[{module := `OmegaChecks.InitCompiler.HostedLexDefault, importAll := true}]
    {} (level := .private)
  let isolated ← getEnv
  let decls ← syntaxClosure original isolated
  let _ ← isolated.toKernelEnv.replay decls
  let _ ← (decls.toList.forM fun (n, _) => addSyntaxConstant decls n).run {}
  for (n, expected) in decls do
    unless ((← getEnv).setExporting false).find? n == some expected do throwError "syntax declaration differs at {n}"
  -- The interpreter resolves pinned external calls by their original, unprefixed native symbols.
  -- This prelude module contains type annotations and interpreter code only.
  modifyEnv fun e => markMeta (e.setModulePackage none) tactic
  for (n, code) in ← nativeClosure original do
    modifyEnv fun env => IR.declMapExt.addEntry (setDeclMeta env n) code

public def annotateLex (type : Expr) : Expr :=
  type.replace fun e => do
    guard (e.isAppOfArity `Omega.autoParam 2 && e.appArg!.isConstOf `Omega.List.lex._auto_1)
    return mkApp2 (mkConst `autoParam e.getAppFn.constLevels!) e.appFn!.appArg! (mkConst tactic)

/-- Frontend declarations checked against the translated pinned syntax and its dependencies. -/
public def checkedSupport (strict reference : Environment) : IO NameSet := do
  let closure ← (syntaxClosure reference strict true).toIO'
    {fileName := "<isolated frontend syntax>", fileMap := default} {env := strict}
  let owner := strict.getModuleIdx? `OmegaInit.Tactics
  let mut checked : NameSet := {}
  for (name, expected) in closure do
    let some present := strict.find? name | throw <| IO.userError s!"missing syntax {name}"
    unless strict.getModuleIdxFor? name == owner && present == expected &&
        present.type.equal expected.type &&
        (present.value? (allowOpaque := true)).map ExprStructEq.mk ==
          (expected.value? (allowOpaque := true)).map ExprStructEq.mk do
      throw <| IO.userError s!"incorrect isolated syntax dependency {name}"
    checked := checked.insert name
  return checked

private def checkNativeSyntax (strict reference : Environment) : IO Unit := do
  let some owner := strict.getModuleIdx? `OmegaInit.Tactics | throw <| IO.userError "missing strict tactic owner"
  let expected ← nativeClosure reference
  let exported := IR.declMapExt.getModuleEntries strict owner
  let marked := declMetaExt.getModuleEntries strict owner (level := .private)
  unless marked == (expected.toList.toArray.map Prod.fst).qsort Name.quickLt &&
      (metaExt.getModuleEntries strict owner) == #[tactic] do
    throw <| IO.userError "incorrect native frontend declaration set"
  for (name, code) in expected do
    let #[actual] := exported.filter (·.name == name)
      | throw <| IO.userError s!"expected a unique native frontend operation {name}"
    -- Hash-cons both trees together. Shared identity then checks every IR field,
    -- including annotations the compiler omits when comparing function bodies.
    let pair := ShareCommon.shareCommon' (actual, code)
    unless (unsafe ptrEq pair.1 pair.2) do throw <| IO.userError s!"incorrect native frontend operation {name}"

public def checkedNames (strict : Environment) : IO NameSet := do
  if !strict.contains tactic then return {}
  let reference ← importModules #[{module := `OmegaChecks.InitCompiler.HostedLexDefault, importAll := true}]
    {} (level := .private)
  checkNativeSyntax strict reference
  checkedSupport strict reference

/-- Recover the strict signature for comparison with the pinned constant. Its frontend
annotation, syntax expression and ordinary original signature must independently check. -/
public def originalInterface (strict reference : Environment) (actual : ConstantInfo)
    (originalType : Expr) : IO ConstantInfo := do
  let .defnInfo d := actual | throw <| IO.userError "expected a List.lex definition"
  if d.type.equal originalType then return actual
  unless d.type.equal (annotateLex originalType) && (Kernel.check strict {} originalType).isOk &&
      Kernel.isDefEqGuarded strict {} d.type originalType do
    throw <| IO.userError "incorrect strict List.lex comparator annotation"
  discard <| checkedSupport strict reference
  return .defnInfo {d with type := originalType}

end OmegaChecks.InitCompiler.AutoParam
