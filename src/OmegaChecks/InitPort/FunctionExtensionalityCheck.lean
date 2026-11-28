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
    kernel ← restoreEvidence source kernel witness
    let port := portName witness
    let some proof := kernel.find? port | throw <| IO.userError s!"missing {port}"
    let [u, v] := proof.levelParams.map Level.param | throw <| IO.userError s!"expected two universes in {port}"
    let premise := translate portName (rule.type.instantiateLevelParams rule.levelParams levels)
    let target := translate portName (ext.type.instantiateLevelParams ext.levelParams [u, v])
    let expected := Expr.forallE .anonymous premise target .default
    let env := Environment.ofKernelEnv kernel
    unless rule.isTheorem && proof.isTheorem && rule.levelParams.length == levels.length &&
        ext.levelParams.length == 2 && source.getModuleIdxFor? name == source.getModuleIdx? owner &&
        (Kernel.check env {} expected).isOk && Kernel.isDefEqGuarded env {} expected proof.type do
      throw <| IO.userError s!"incorrect strict implication for {name}"
    roots := roots.push port
    rows := rows.push #[owner.toString, name.toString, "funext", port.toString]
  let count ← replayStrict kernel roots
  IO.FS.writeFile output (toJson rows).compress
  IO.println s!"Replayed {rows.size} strict implications of dependent function extensionality over {count} declarations, zero axioms."
