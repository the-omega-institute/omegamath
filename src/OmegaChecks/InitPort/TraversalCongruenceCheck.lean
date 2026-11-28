module
meta import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitInventory.Traversal
import OmegaChecks.InitInventory.Traversal

open Lean InitKernelPort OmegaChecks.InitPort

/-- Check that a proof of the pinned loop signature yields full dependent function extensionality. -/
public def main (args : List String) : IO Unit := do
  let lib :: output :: owners := args | throw <| IO.userError "expected strict library, output and owners"
  let owners := owners.toArray.map String.toName
  let source ← importModules #[{module := `OmegaChecks.InitInventory.Traversal, importAll := true}] {} (level := .private)
  searchPathRef.set [lib]
  let strict ← importModules (owners.map fun owner => {module := owner.replacePrefix `Init `OmegaInit}) {} (level := .private)
  let mut kernel := strict.toKernelEnv
  let some ext := source.find? `funext | throw <| IO.userError "missing pinned funext"
  let mut roots := #[]
  let mut rows := #[]
  let array := `OmegaChecks.InitBoundaries.ArrayLoopCongruence
  let list := `OmegaChecks.InitBoundaries.MonadicTraversal
  let iter := `OmegaChecks.InitBoundaries.IteratorLoopCongruence
  let monadic := `Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop
  let pureLoop := `Init.Data.Iterators.Lemmas.Consumers.Loop
  let u := Level.param `u
  let v := Level.param `v
  let w := Level.max (.succ .zero) (.max u v)
  for (owner, name, witness, levels) in [
      (`Init.Data.Array.Lemmas, `Array.foldlM_congr, array ++ `foldlCongr, [w, .zero, w]),
      (`Init.Data.Array.Lemmas, `Array.foldrM_congr, array ++ `foldrCongr, [.zero, w, w]),
      (`Init.Data.Array.Monadic, `Array.forIn'_congr, array ++ `forInCongr, [w, w, .zero]),
      (`Init.Data.Array.Monadic, `Array.foldlM_subtype, list ++ `fromArrayFoldl, [w, w, .zero]),
      (`Init.Data.Array.Monadic, `Array.foldrM_subtype, list ++ `fromArrayFoldr, [w, w, .zero]),
      (`Init.Data.Vector.Monadic, `Vector.forIn'_congr, array ++ `vectorForInCongr, [w, w, .zero]),
      (`Init.Data.List.Monadic, `List.forIn'_congr, array ++ `listForInCongr, [w, w, .zero]),
      (`Init.Data.List.Monadic, `List.forIn'_loop_congr, array ++ `fromListForInLoop, [w, w, .zero]),
      (`Init.Data.List.Monadic, `List.foldlM_subtype, list ++ `fromListFoldl, [w, w, .zero]),
      (`Init.Data.List.Monadic, `List.foldrM_subtype, list ++ `fromListFoldr, [w, w, .zero]),
      (monadic, `Std.IterM.forIn_congr, iter ++ `funextFromMonadicCongr, [w, w, w]),
      (monadic, `Std.IterM.forIn'_congr, iter ++ `funextFromMonadicCongr', [w, w, w]),
      (pureLoop, `Std.Iter.forIn_congr, iter ++ `funextFromCongr, [w, w]),
      (pureLoop, `Std.Iter.forIn'_congr, iter ++ `funextFromCongr', [w, w])] do
    unless owners.contains owner do continue
    let some rule := source.find? name | throw <| IO.userError s!"missing {name}"
    kernel ← restoreEvidence source kernel witness
    let port := portName witness
    let some proof := kernel.find? port | throw <| IO.userError s!"missing {port}"
    let dom := translate portName (rule.type.instantiateLevelParams rule.levelParams levels)
    let cod := translate portName (ext.type.instantiateLevelParams ext.levelParams [u,v])
    let expected := Expr.forallE .anonymous dom cod .default
    let env := Environment.ofKernelEnv kernel
    unless rule.isTheorem && proof.isTheorem && rule.levelParams.length == levels.length &&
        proof.levelParams.length == 2 && ext.levelParams.length == 2 &&
        source.getModuleIdxFor? name == source.getModuleIdx? owner &&
        (Kernel.check env {} expected).isOk && Kernel.isDefEqGuarded env {} expected (proof.type.instantiateLevelParams proof.levelParams [u, v]) do
      throw <| IO.userError s!"incorrect strict implication for {name}"
    roots := roots.push port
    rows := rows.push #[owner.toString, name.toString, "funext", port.toString]
  let count ← replayStrict kernel roots
  IO.FS.writeFile output (toJson rows).compress
  IO.println s!"Replayed {rows.size} loop reductions to function extensionality over {count} declarations, zero axioms."
