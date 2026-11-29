module
public import Lean
import all Lean.Compiler.MetaAttr
import OmegaChecks.InitCompiler.HostedLexDefault

/-! Keep the syntax read by the Lean elaborator in its native representation. -/

open Lean
namespace OmegaChecks.InitCompiler.AutoParam

public def tactic := `OmegaChecks.InitCompiler.HostedLexDefault.tactic
public def bitwiseTactics := #[
  `Nat.bitwise_div_two_pow._auto_9, `Nat.bitwise_mod_two_pow._auto_9,
  `Nat.bitwise_mul_two_pow._auto_9, `Nat.shiftLeft_bitwise_distrib._auto_5,
  `Nat.shiftRight_bitwise_distrib._auto_5]
public def reflexivity := `OmegaChecks.InitCompiler.HostedLexDefault.reflexivity
private def ringFields := #[
  (`Lean.Grind.Semiring.ofNat_succ._autoParam, `ringUnary),
  (`Lean.Grind.Semiring.ofNat_eq_natCast._autoParam, `ringUnary),
  (`Lean.Grind.Semiring.nsmul_eq_natCast_mul._autoParam, `ringBinary),
  (`Lean.Grind.Ring.zsmul_natCast_eq_nsmul._autoParam, `ringBinary),
  (`Lean.Grind.Ring.intCast_ofNat._autoParam, `ringUnary),
  (`Lean.Grind.Ring.intCast_neg._autoParam, `ringUnary),
  (`Lean.Grind.CommSemiring.one_mul._autoParam, `ringOneMul),
  (`Lean.Grind.CommSemiring.mul_zero._autoParam, `ringMulZero),
  (`Lean.Grind.CommSemiring.right_distrib._autoParam, `ringRightDistrib)]

private def hostedRingField (n : Name) := `OmegaChecks.InitCompiler.HostedLexDefault ++ n

public def tacticNames :=
  (#[tactic, reflexivity] ++ ringFields.map (hostedRingField ∘ Prod.snd)).toList.eraseDups.toArray.qsort Name.quickLt

public def annotateRing (type : Expr) : Expr :=
  type.replace fun e => do
    guard (e.isAppOfArity `Omega.autoParam 2)
    let .const ported _ := e.appArg! | none
    let some (_, native) := ringFields.find? (fun (n, _) => ported == `Omega ++ n) | none
    return mkApp2 (mkConst `autoParam e.getAppFn.constLevels!) e.appFn!.appArg! (mkConst (hostedRingField native))


private def sources : Array Import := #[
  {module := `OmegaChecks.InitCompiler.HostedLexDefault, importAll := true},
  {module := `Init.Data.Nat.Bitwise.Lemmas, importAll := true}]

/-- Use the strict equality constructor for the pinned reflexivity default. -/
public def annotateBitwise (type : Expr) : Expr :=
  type.replace fun e => do
    guard (e.isAppOfArity `Omega.autoParam 2)
    let .const ported _ := e.appArg! | none
    let original := ported.replacePrefix `Omega .anonymous
    guard (bitwiseTactics.contains original)
    return mkApp2 (mkConst `autoParam e.getAppFn.constLevels!) e.appFn!.appArg! (mkConst reflexivity)

public def helperPrefix := mkPrivateNameCore `OmegaInit.Tactics `OmegaInitFrontend
public def carrierName (name : Name) :=
  name == `autoParam || (`Lean.Syntax).isPrefixOf name

private def rename (original isolated : Environment) (name : Name) : Name :=
  if carrierName name || tacticNames.contains name then name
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
  let mut todo := tacticNames.toList ++ [`autoParam]
  let mut seen : NameSet := {}
  let mut decls := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := original.find? n | throwError "missing syntax dependency {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial then throwError "invalid syntax dependency {n}"
    let installed := mapName n
    let support := tacticNames.contains installed || carrierName installed || helperPrefix.isPrefixOf installed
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
  let mut pending := tacticNames.toList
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
  let original ← importModules sources
    {} (level := .private)
  let isolated ← getEnv
  let decls ← syntaxClosure original isolated
  let _ ← isolated.toKernelEnv.replay decls
  let _ ← (decls.toList.forM fun (n, _) => addSyntaxConstant decls n).run {}
  for (n, expected) in decls do
    unless ((← getEnv).setExporting false).find? n == some expected do throwError "syntax declaration differs at {n}"
  -- The interpreter resolves pinned external calls by their original, unprefixed native symbols.
  -- This prelude module contains type annotations and interpreter code only.
  for name in tacticNames do
    modifyEnv fun e => markMeta (e.setModulePackage none) name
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
      (metaExt.getModuleEntries strict owner).qsort Name.quickLt == tacticNames do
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
  let reference ← importModules sources
    {} (level := .private)
  checkNativeSyntax strict reference
  checkedSupport strict reference

/-- Check the native syntax annotation and recover the original strict binder for dependency checks. -/
public def originalInterface (strict reference : Environment) (actual : ConstantInfo)
    (originalType : Expr) : IO ConstantInfo := do
  if actual.type.equal originalType then return actual
  let expected := if actual.name == `Omega.List.lex then annotateLex originalType else annotateRing (annotateBitwise originalType)
  unless actual.type.equal expected && (Kernel.check strict {} originalType).isOk &&
      Kernel.isDefEqGuarded strict {} actual.type originalType do
    throw <| IO.userError s!"incorrect strict default argument annotation on {actual.name}"
  if let some defaultTactic := bitwiseTactics.find? (fun n => actual.name == `Omega ++ n.getPrefix) then
    unless Kernel.isDefEqGuarded reference {} (mkConst defaultTactic)
        (mkConst `Nat.bitwise_div_two_pow._auto_9) do
      throw <| IO.userError s!"unexpected upstream default tactic for {actual.name}"
  discard <| checkedSupport strict reference
  match actual with
  | .defnInfo d => return .defnInfo {d with type := originalType}
  | .thmInfo t => return .thmInfo {t with type := originalType}
  | .ctorInfo c => return .ctorInfo {c with type := originalType}
  | .recInfo r => return .recInfo {r with type := originalType}
  | _ => throw <| IO.userError s!"unexpected declaration with a default argument: {actual.name}"

end OmegaChecks.InitCompiler.AutoParam
