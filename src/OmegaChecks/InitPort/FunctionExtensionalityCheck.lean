module
meta import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitInventory.Reductions
import OmegaChecks.InitInventory.Reductions

open Lean InitKernelPort OmegaChecks.InitPort

private def sourceLevels (rule proof : ConstantInfo) : MetaM (List Level) := do
  -- These reader proofs use a constructive traversal whose type reduces to the pinned type in the strict kernel.
  if [`List.forIn'_congr, `Array.forIn'_congr, `Vector.forIn'_congr].contains rule.name then
    let [u, v] := proof.levelParams.map Level.param | throwError "expected two universes in {proof.name}"
    let w := Level.max (.succ .zero) (.max u v)
    return [w, w, .zero]
  let .forallE _ input _ _ := proof.type | throwError "missing premise in {proof.name}"
  let fresh ← Meta.mkFreshLevelMVarsFor rule
  unless ← Meta.isDefEq input (rule.type.instantiateLevelParams rule.levelParams fresh) do
    throwError "cannot specialize the official signature of {rule.name}"
  let levels ← fresh.mapM instantiateLevelMVars
  if levels.any Level.hasMVar then throwError "unresolved source universe in {proof.name}"
  return levels

/-- The generated range instance uses the finite loop itself. The kernel must accept
the translated instance comparison by reflexivity at every argument. -/
private def forallRefl? : Expr → Option Expr
  | .forallE n d b bi => return .lam n d (← forallRefl? b) bi
  | type => do
    let .const `Eq levels := type.getAppFn | none
    let #[t, x, _] := type.getAppArgs | none
    return mkApp2 (.const `Eq.refl levels) t x

private def rangeHelper? (owner : Name) (proof : ConstantInfo) : Option Expr := do
  if owner == `OmegaChecks.InitPort.Alternatives.RangeLoop then
    return ← proof.value? (allowOpaque := true)
  guard (owner == `OmegaChecks.Interface.Equations.RangeLoop && proof.isTheorem)
  forallRefl? proof.type

private def suppliedOrder? (name : Name) : Option (Name × Name) :=
  match name with
  | `Lean.Order.instMonoBindReaderT =>
    some (`Lean.Order.instPartialOrderReaderT, `OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedReader)
  | `Lean.Order.instMonoBindStateT =>
    some (`Lean.Order.instPartialOrderStateT, `OmegaChecks.InitBoundaries.TransformerBindOrder.suppliedState)
  | _ => none

/-- Replay each inventory witness at the official signature and arbitrary universes of dependent funext. -/
public def main (args : List String) : IO Unit := do
  let lib :: input :: output :: owners := args | throw <| IO.userError "expected library, sites, output and strict roots"
  let request ← IO.ofExcept <| Json.parse (← IO.FS.readFile input)
  let sites ← IO.ofExcept (fromJson? request : Except String (Array (Array String)))
  let source ← importModules #[{module := `OmegaChecks.InitInventory, importAll := true}] {} (level := .private)
  searchPathRef.set [lib]
  let strict ← importModules (owners.toArray.map fun owner => {module := owner.toName}) {} (level := .private)
  let mut kernel := strict.toKernelEnv
  let some ext := source.find? `funext | throw <| IO.userError "missing pinned funext"
  let mut rows := #[]
  let mut roots := #[]
  for site in sites do
    let #[owner, name, witness] := site.map String.toName | throw <| IO.userError "invalid witness request"
    let some rule := source.find? name | throw <| IO.userError s!"missing {name}"
    let some original := source.find? witness | throw <| IO.userError s!"missing {witness}"
    let levels ← ((sourceLevels rule original).run').toIO' {fileName := "<source signature>", fileMap := default} {env := source}
    let orderInfo := suppliedOrder? name
    let witnessName := orderInfo.map (·.2) |>.getD witness
    let range := owner == `Init.Data.Range.Polymorphic.Lemmas
    let restore := if range then restoreEvidenceWith rangeHelper? else restoreEvidence
    kernel ← restore source kernel witnessName
    let port := portName witnessName
    let some proof := kernel.find? port | throw <| IO.userError s!"missing {port}"
    let [u, v] := proof.levelParams.map Level.param | throw <| IO.userError s!"expected two universes in {port}"
    let premise := rule.type.instantiateLevelParams rule.levelParams levels
    let conclusion := ext.type.instantiateLevelParams ext.levelParams [u, v]
    let pinned := Expr.forallE .anonymous premise conclusion .default
    unless rule.isTheorem && proof.isTheorem && rule.levelParams.length == levels.length &&
        ext.levelParams.length == 2 && source.getModuleIdxFor? name == source.getModuleIdx? owner do
      throw <| IO.userError s!"wrong declaration or owner for {name}"
    let mut row := #[owner.toString, name.toString, "funext", port.toString]
    let expected ← match orderInfo with
      | none => pure (translate portName pinned)
      | some (orderName, generic) => do
        let some order := source.find? orderName | throw <| IO.userError s!"missing pinned order {orderName}"
        let some general := source.find? generic | throw <| IO.userError s!"missing {generic}"
        let .forallE _ domain body _ := general.type | throw <| IO.userError s!"missing order argument at {generic}"
        let orderType := order.type.instantiateLevelParams order.levelParams levels
        let instantiated := body.instantiate1 (mkConst orderName levels)
        unless premise.getUsedConstants.contains orderName && body.hasLooseBVar 0 &&
            Kernel.isDefEqGuarded source {} domain orderType &&
            (Kernel.check source {} instantiated).isOk && Kernel.isDefEqGuarded source {} instantiated pinned &&
            Kernel.isDefEqGuarded source {} pinned original.type do
          throw <| IO.userError s!"supplying {orderName} does not recover the pinned implication for {name}"
        row := row.push orderName.toString
        pure (translate portName general.type)
    let env := Environment.ofKernelEnv kernel
    unless (Kernel.check env {} expected).isOk && Kernel.isDefEqGuarded env {} expected proof.type do
      throw <| IO.userError s!"incorrect strict implication for {name}"
    if range then
      let .str (.str `Std kind) "forIn'_congr" := name | throw <| IO.userError s!"unexpected range law {name}"
      let scope := `OmegaChecks.InitBoundaries.RangeCongruence
      let iffName := scope.str (kind.toLower ++ "Ext")
      kernel ← restore source kernel iffName
      let some eqv := kernel.find? (portName iffName) | throw <| IO.userError s!"missing {iffName}"
      let [level] := eqv.levelParams.map Level.param | throw <| IO.userError "expected one common universe"
      let site := translate portName (rule.type.instantiateLevelParams rule.levelParams [level, level])
      let cond := mkConst (portName (scope.str "EndomorphismExtensionality")) [level]
      let expected := mkApp2 (mkConst `Omega.Iff) site cond
      unless rule.levelParams.length == 2 && eqv.isTheorem &&
          Kernel.isDefEqGuarded (.ofKernelEnv kernel) {} eqv.type expected do
        throw <| IO.userError s!"incorrect same-universe equivalence for {name}"
      roots := roots.push (portName iffName)
      if kind == "Roi" then
        for container in ["List", "Array"] do
          let suffix := "forIn'_eq_forIn'_to" ++ container
          let witness := scope ++ `RoiFromClosed ++ (container.toLower ++ "OfClosed").toName
          kernel ← restore source kernel witness
          let some reduction := kernel.find? (portName witness) | throw <| IO.userError s!"missing {witness}"
          let levels := reduction.levelParams.map Level.param
          let types ← [`Std.Rci, `Std.Roi].mapM fun owner => do
            let some site := source.find? (owner.str suffix) | throw <| IO.userError s!"missing {owner}.{suffix}"
            unless site.isTheorem && site.levelParams.length == levels.length do
              throw <| IO.userError s!"wrong signature at {owner}.{suffix}"
            pure (translate portName (site.type.instantiateLevelParams site.levelParams levels))
          let [closed, opened] := types | throw <| IO.userError "expected a pair of range laws"
          unless reduction.isTheorem && Kernel.isDefEqGuarded (.ofKernelEnv kernel) {} reduction.type
              (.forallE .anonymous closed opened .default) do
            throw <| IO.userError s!"incorrect endpoint reduction {witness}"
          roots := roots.push (portName witness)
    roots := roots.push port
    rows := rows.push row
  let count ← replayStrict kernel roots
  IO.FS.writeFile output (toJson rows).compress
  IO.println s!"Replayed {rows.size} function extensionality witnesses over {count} declarations, zero axioms."
