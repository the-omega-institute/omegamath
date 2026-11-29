module
meta import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitPort.Translation
import OmegaChecks.InitPort.Translation
meta import OmegaChecks.InitInventory.NatOffsetReflection
import OmegaChecks.InitInventory.NatOffsetReflection
meta import OmegaChecks.InitInventory.OrderedAlgebra
import OmegaChecks.InitInventory.OrderedAlgebra
meta import OmegaChecks.InitInventory.TransformerLaws
import OmegaChecks.InitInventory.TransformerLaws
meta import OmegaChecks.InitInventory.ConstraintReflection
import OmegaChecks.InitInventory.ConstraintReflection
meta import OmegaChecks.InitInventory.FinAddition
import OmegaChecks.InitInventory.FinAddition
meta import OmegaChecks.InitInventory.FiniteSequence
import OmegaChecks.InitInventory.FiniteSequence
meta import OmegaChecks.InitInventory.RangeCongruence
import OmegaChecks.InitInventory.RangeCongruence
meta import OmegaChecks.InitInventory.EqualityNormalization
import OmegaChecks.InitInventory.EqualityNormalization
meta import OmegaChecks.InitInventory.RangeIndex
import OmegaChecks.InitInventory.RangeIndex
meta import OmegaChecks.InitInventory.Traversal
import OmegaChecks.InitInventory.Traversal
meta import OmegaChecks.InitInventory.StringTraversal
import OmegaChecks.InitInventory.StringTraversal
meta import OmegaChecks.InitInventory.VectorProjection
import OmegaChecks.InitInventory.VectorProjection

open Lean InitKernelPort OmegaChecks.InitBoundaries

/-- Replay both directions at the full pinned types using the generated implementations. -/
public def main (args : List String) : IO Unit := do
  let lib :: output :: owners := args | throw <| IO.userError "expected strict library, JSON output and owners"
  let owners := if owners.isEmpty then [`Init.Data.Range.Polymorphic.NatLemmas] else owners.map String.toName
  let source ← importModules #[{module := `OmegaChecks.InitInventory.EqualityNormalization, importAll := true},
    {module := `OmegaChecks.InitInventory.RangeIndex},
    {module := `OmegaChecks.InitInventory.RangeCongruence, importAll := true},
    {module := `OmegaChecks.InitInventory.FiniteSequence, importAll := true},
    {module := `OmegaChecks.InitInventory.FinAddition, importAll := true},
    {module := `OmegaChecks.InitInventory.VectorProjection, importAll := true},
    {module := `OmegaChecks.InitInventory.ConstraintReflection, importAll := true},
    {module := `OmegaChecks.InitInventory.OrderedAlgebra, importAll := true},
    {module := `OmegaChecks.InitInventory.NatOffsetReflection, importAll := true},
    {module := `OmegaChecks.InitInventory.Traversal, importAll := true},
    {module := `OmegaChecks.InitInventory.StringTraversal, importAll := true},
    {module := `OmegaChecks.InitInventory.TransformerLaws, importAll := true}] {} (level := .private)
  searchPathRef.set [lib]
  let strict ← importModules (owners.toArray.map fun owner => {module := owner.replacePrefix `Init `OmegaInit}) {} (level := .private)
  if owners.contains `Init.Data.String.Lemmas.Iterate then
    StringTraversal.replay source strict
  let mut kernel := strict.toKernelEnv
  let laws := (``BitVec.getElem_of_getLsbD_eq_true, ``BooleanReflection.TrueBit, ``BooleanReflection.successfulBitIff) ::
    (``BitVec.getElem_extractLsb'_eq_decide_getElem, ``BooleanReflection.BoundedBitReflection,
      ``BooleanReflection.extractIffBoundedBitReflection) ::
    (``Fin.natAdd_zero, ``FinAddition.BoundedZeroAddition, ``FinAddition.equivalence) ::
    (``Sum.forall_sum, ``SumFunctionEta, ``sumForallIffEta) ::
    (``Lean.Omega.Constraint.combine_sat, ``ConstraintReflection.AndReflection,
    ``ConstraintReflection.equivalence) :: (FiniteSequence.equivalences ++ MonadicCollectionEquations.comparisons ++
      RangeIndex.equivalences ++ TransformerLaws.ReturnImage.equivalences ++ IntegerCancellation.equivalences ++
      WeakRingOrder.stabilityEquivalences ++ NatOffsetReflection.equivalences ++ VectorCount.equivalences)
  let entries := laws.filter fun (name, _, _) =>
    owners.any fun owner => source.getModuleIdxFor? name == source.getModuleIdx? owner
  let mut rows := #[]
  let mut roots := #[]
  for (name, condition, witness) in entries do
    let some ownerIdx := source.getModuleIdxFor? name | throw <| IO.userError s!"missing owner {name}"
    let sourceOwner := source.header.moduleNames[ownerIdx]!
    let some src := source.find? name | throw <| IO.userError s!"missing official {name}"
    if name == ``Fin.natAdd_zero then
      if let some (.thmInfo installed) := kernel.find? (portName name) then
        if Kernel.isDefEqGuarded (.ofKernelEnv kernel) {} installed.type (translate portName src.type) then
          continue
    kernel ← OmegaChecks.InitPort.restoreEvidence source kernel witness
    let some proof := kernel.find? (portName witness) | throw <| IO.userError s!"missing {witness}"
    let levels := proof.levelParams.map Level.param
    let original := src.type.instantiateLevelParams src.levelParams levels
    -- A comparison between two unported laws uses the second law's proposition.
    let rhs ← if MonadicCollectionEquations.comparisons.lookup name == some (condition, witness) then do
      let some target := source.find? condition | throw <| IO.userError s!"missing pinned law {condition}"
      unless target.isTheorem && target.levelParams.length == levels.length &&
          source.getModuleIdxFor? condition == some ownerIdx do
        throw <| IO.userError s!"invalid pinned law {condition}"
      pure (translate portName (target.type.instantiateLevelParams target.levelParams levels))
    else do
      let some target := kernel.find? (portName condition) | throw <| IO.userError s!"missing {condition}"
      unless target.levelParams.length == levels.length do throw <| IO.userError s!"invalid universes for {condition}"
      pure (mkConst (portName condition) levels)
    let expected := mkApp2 (mkConst `Omega.Iff) (translate portName original) rhs
    unless src.isTheorem && proof.isTheorem && src.levelParams.length == levels.length &&
        Kernel.isDefEqGuarded (.ofKernelEnv kernel) {} proof.type expected do
      throw <| IO.userError s!"incorrect complete equivalence {name}"
    rows := rows.push #[sourceOwner.toString, name.toString, condition.toString, (portName witness).toString]
    roots := roots.push (portName witness)
  if owners.contains `Init.Data.Array.OfFn then
    for name in [``FiniteSequence.Arrays.firstOfBindCongruence, ``FiniteSequence.Arrays.lastOfBindCongruence,
        ``FiniteSequence.Arrays.additionOfBindCongruence, ``FiniteSequence.Arrays.toListOfBindCongruence,
        ``FiniteSequence.Arrays.singleton, ``FiniteSequence.Arrays.toListSingleton] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel name
      roots := roots.push (portName name)
  if owners.contains `Init.Data.Vector.OfFn then
    for name in [``FiniteSequence.Vectors.vectorListOfArray, ``FiniteSequence.Vectors.vectorArrayOfList,
        ``FiniteSequence.Vectors.arrayListOfVector] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel name
      roots := roots.push (portName name)
  if owners.contains `Init.Data.List.OfFn then
    for name in [``FiniteSequence.additionEquivalence, ``FiniteSequence.singleton, ``FiniteSequence.lastAtZero] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel name
      roots := roots.push (portName name)
  if owners.contains `Init.Data.Range.Polymorphic.Lemmas then
    for name in [``RangeCongruence.RoiDecision.equalityFromFiniteLT, ``RangeCongruence.RoiDecision.finiteLTFromEquality,
      ``RangeCongruence.RoiDecision.listForwardOfReverse, ``RangeCongruence.RoiDecision.arrayForwardOfReverse] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel name
      roots := roots.push (portName name)
    for kind in ["Rcc", "Rco", "Rci", "Roc", "Roo", "Roi", "Ric", "Rio", "Rii"] do
      for container in ["List", "Array"] do
        let suffix := if kind == "Roi" then "ReverseOfForward" else "Directions"
        let witness := Name.str `OmegaChecks.InitBoundaries.RangeCongruence (kind.toLower ++ container ++ suffix)
        let owner := Name.str `Std kind
        let fstLaw := Name.str owner ("forIn'_eq_forIn'_to" ++ container)
        let sndLaw := Name.str owner ("forIn'_to" ++ container ++ "_eq_forIn'")
        kernel ← OmegaChecks.InitPort.restoreEvidence source kernel witness
        let some eqv := kernel.find? (portName witness) | throw <| IO.userError s!"missing {witness}"
        let levels := eqv.levelParams.map Level.param
        let lawType (name : Name) := do
          let some info := source.find? name | throw <| IO.userError s!"missing {name}"
          unless info.isTheorem && info.levelParams.length == levels.length do
            throw <| IO.userError s!"incorrect theorem {name}"
          return translate portName (info.type.instantiateLevelParams info.levelParams levels)
        let fstType ← lawType fstLaw
        let sndType ← lawType sndLaw
        let expected := if kind == "Roi" then .forallE .anonymous fstType sndType .default
          else mkApp2 (mkConst `Omega.Iff) fstType sndType
        unless eqv.isTheorem && Kernel.isDefEqGuarded (.ofKernelEnv kernel) {} eqv.type expected do
          throw <| IO.userError s!"incorrect traversal implication {witness}"
        roots := roots.push (portName witness)
  if owners.any ([`Init.Data.Range.Polymorphic.NatLemmas, `Init.Data.Range.Polymorphic.IntLemmas].contains ·) then
    for (condition, witness, law) in [
        (``RangeIndex.LEReflection, ``RangeIndex.leReflectionIffBle, ``Nat.ble_eq),
        (``RangeIndex.LTReflection, ``RangeIndex.ltReflectionIffBlt, ``Nat.blt_eq)] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel witness
      let some proof := kernel.find? (portName witness) | throw <| IO.userError s!"missing {witness}"
      let some original := source.find? law | throw <| IO.userError s!"missing {law}"
      let expected := mkApp2 (mkConst `Omega.Iff) (mkConst (portName condition)) (translate portName original.type)
      unless Kernel.isDefEqGuarded (.ofKernelEnv kernel) {} proof.type expected do
        throw <| IO.userError s!"incorrect arithmetic reflection law for {condition}"
      roots := roots.push (portName witness)
    kernel ← OmegaChecks.InitPort.restoreEvidence source kernel ``RangeIndex.bleIffPositiveAndZero
    roots := roots.push (portName ``RangeIndex.bleIffPositiveAndZero)
  if roots.contains (portName ``FinAddition.equivalence) then
    for name in [``FinAddition.pointwise, ``FinAddition.ofZeroAddition] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel name
      roots := roots.push (portName name)
  if owners.contains `Init.Data.Vector.Count then
    for name in [``VectorCount.agreement, ``VectorCount.ofArrayFalse] do
      kernel ← OmegaChecks.InitPort.restoreEvidence source kernel name
      roots := roots.push (portName name)
  let count ← OmegaChecks.InitPort.replayStrict kernel roots
  IO.FS.writeFile output (toJson rows).compress
  IO.println s!"Fresh kernel replay of {rows.size} exact equivalences, {count} declarations, zero axioms."
