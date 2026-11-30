module
meta import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitPort.Translation
import OmegaChecks.InitPort.Translation
import OmegaChecks.InitInventory.SplitPositive

open Lean InitKernelPort

/-- Compare the complete translated types and replay the implications before emitting evidence. -/
public def main (args : List String) : IO Unit := do
  let [lib, evidence, output] := args | throw <| IO.userError "expected strict library, proof directory, and output"
  let owner := `Init.Data.String.Lemmas.Pattern.Basic
  let target := `Classical.em
  let official ← importModules #[{module := owner}] {} (level := .private)
  let some em := official.find? target | throw <| IO.userError "missing official excluded middle"
  let positiveSource ← importModules #[{module := `OmegaChecks.InitInventory.SplitPositive, importAll := true}]
    {} (level := .private)
  searchPathRef.set [evidence, lib]
  let proofModule := `StrictStringLongest
  let env ← importModules #[{module := proofModule}] {} (level := .private)
  unless env.allImportedModuleNames.all (fun n => n == proofModule || n.getRoot == `OmegaInit) do
    throw <| IO.userError "unexpected import in strict string evidence"
  let implications := #[
    (`String.Slice.Pattern.Model.IsMatch.exists_isLongestMatch, `OmegaStrictString.excludedMiddleOfLongest),
    (`String.Slice.Pattern.Model.IsRevMatch.exists_isLongestRevMatch, `OmegaStrictString.excludedMiddleOfRevLongest)]
  for (name, witness) in implications do
    let some source := official.find? name | throw <| IO.userError s!"missing official theorem {name}"
    let some proof := env.find? witness | throw <| IO.userError s!"missing strict proof {witness}"
    let expected := Expr.forallE .anonymous (translate portName source.type) (translate portName em.type) .default
    unless source matches .thmInfo _ do throw <| IO.userError s!"expected official theorem {name}"
    unless source.levelParams.isEmpty && proof.levelParams.isEmpty && em.levelParams.isEmpty &&
        official.getModuleIdxFor? name == official.getModuleIdx? owner &&
        env.getModuleIdxFor? witness == env.getModuleIdx? proofModule &&
        Kernel.isDefEqGuarded env {} proof.type expected do
      throw <| IO.userError s!"incorrect strict implication for {owner}/{name}"
  let count ← OmegaChecks.InitPort.replayStrict env.toKernelEnv (implications.map Prod.snd)
  for (root, observation) in [
      (``OmegaChecks.InitInventory.SplitPositive.weakEMOfPositive, "positive split implies weak excluded middle"),
      (``OmegaChecks.InitInventory.SplitPositive.endAndMissAllowIncorrectSplit, "endpoint and miss laws admit an incorrect split")] do
    let withProof ← OmegaChecks.InitPort.restoreEvidence positiveSource env.toKernelEnv root
    let proofCount ← OmegaChecks.InitPort.replayStrict withProof #[portName root]
    IO.println s!"Replayed {observation} with {proofCount} declarations and zero axioms."
  let mut rows := implications.map fun (name, witness) => #[owner.toString, name.toString, target.toString, witness.toString]
  for (statement, root) in [
      (`String.Slice.Pattern.Model.matchesAt_iff_exists_isMatch,
        ``OmegaChecks.InitInventory.StringPatterns.excludedMiddleOfMatchesAt),
      (`String.Slice.Pattern.Model.revMatchesAt_iff_exists_isRevMatch,
        ``OmegaChecks.InitInventory.StringPatterns.excludedMiddleOfRevMatchesAt)] do
    let some (.thmInfo source) := official.find? statement | throw <| IO.userError s!"missing theorem {statement}"
    let kernel ← OmegaChecks.InitPort.restoreEvidence positiveSource env.toKernelEnv root
    let witness := portName root
    let some (.thmInfo proof) := kernel.find? witness | throw <| IO.userError s!"missing {witness}"
    let expected := Expr.forallE .anonymous (translate portName source.type) (translate portName em.type) .default
    unless official.getModuleIdxFor? statement == official.getModuleIdx? owner &&
        source.levelParams.isEmpty && proof.levelParams.isEmpty &&
        (Kernel.check env {} proof.type).isOk && Kernel.isDefEqGuarded env {} proof.type expected do
      throw <| IO.userError s!"incorrect strict implication for {statement}"
    let proofCount ← OmegaChecks.InitPort.replayStrict kernel #[witness]
    rows := rows.push #[owner.toString, statement.toString, target.toString, witness.toString]
    IO.println s!"Replayed {statement} implying excluded middle with {proofCount} declarations and zero axioms."
  -- These four signatures mention the unconstructible selector. Abstract it on both sides
  -- before comparing, so a special implementation cannot stand in for the model operation.
  let mut parameters := #[]
  for (selector, statement, consequence, root) in [
      (`String.Slice.Pattern.Model.matchAt?, `String.Slice.Pattern.Model.matchAt?_eq_some_iff,
        target, ``OmegaChecks.InitInventory.StringPatterns.excludedMiddleOfForwardResult),
      (`String.Slice.Pattern.Model.revMatchAt?, `String.Slice.Pattern.Model.revMatchAt?_eq_some_iff,
        target, ``OmegaChecks.InitInventory.StringPatterns.excludedMiddleOfBackwardResult),
      (`String.Slice.Pattern.Model.matchAt?, `String.Slice.Pattern.Model.matchAt?_eq_none_iff,
        ``OmegaChecks.InitInventory.StringPatterns.WeakExcludedMiddle,
        ``OmegaChecks.InitInventory.StringPatterns.weakExcludedMiddleOfForwardFailure),
      (`String.Slice.Pattern.Model.revMatchAt?, `String.Slice.Pattern.Model.revMatchAt?_eq_none_iff,
        ``OmegaChecks.InitInventory.StringPatterns.WeakExcludedMiddle,
        ``OmegaChecks.InitInventory.StringPatterns.weakExcludedMiddleOfBackwardFailure)] do
    let some op := official.find? selector | throw <| IO.userError s!"missing selector {selector}"
    let some (.thmInfo law) := official.find? statement | throw <| IO.userError s!"missing {statement}"
    let some (.thmInfo source) := positiveSource.find? root | throw <| IO.userError s!"missing {root}"
    let f := Expr.fvar ⟨`patternSelector⟩
    let predicate := law.type.replace fun e => if e.isConstOf selector then some f else none
    let targetType := if consequence == target then em.type else mkConst consequence
    let expected := Expr.forallE `find op.type
      ((Expr.forallE .anonymous predicate targetType .default).abstract #[f]) .default
    unless official.getModuleIdxFor? selector == official.getModuleIdx? owner &&
        official.getModuleIdxFor? statement == official.getModuleIdx? owner && !predicate.equal law.type &&
        (Kernel.check positiveSource {} expected).isOk && Kernel.isDefEqGuarded positiveSource {} source.type expected do
      throw <| IO.userError s!"incorrect parameterized reduction for {statement}"
    let kernel ← OmegaChecks.InitPort.restoreEvidence positiveSource env.toKernelEnv root
    let witness := portName root
    let some proof := kernel.find? witness | throw <| IO.userError s!"missing {witness}"
    unless proof.type.equal (translate portName source.type) do throw <| IO.userError s!"strict type differs for {root}"
    let proofCount ← OmegaChecks.InitPort.replayStrict kernel #[witness]
    parameters := parameters.push #[owner.toString, statement.toString, selector.toString, consequence.toString, witness.toString]
    IO.println s!"Replayed {statement} for a supplied {selector} implying {consequence} with {proofCount} declarations and zero axioms."
  IO.FS.writeFile output (Json.mkObj [("statements", toJson rows), ("selectors", toJson parameters)]).compress
  IO.println s!"Replayed {implications.size} strict longest-match implications of excluded middle with {count} declarations and zero axioms."
