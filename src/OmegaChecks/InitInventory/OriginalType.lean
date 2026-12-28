module
public import Lean
import OmegaChecks.InitPort.Translation
import OmegaChecks.InitPort.LawfulLoop
import OmegaChecks.InitPort.PatternMatch
import OmegaChecks.InitCompiler.FiniteCollectors
import OmegaChecks.InitInventory.EnvelopePublicTypes
import OmegaChecks.InitInventory.FiniteSliceTypes
import OmegaChecks.InitInventory.FiniteStringFolds

open Lean
namespace OmegaChecks.InitInventory

/-- The proof in `fun i h => Fin.mk i proof`, and the single occurrence where it is used. -/
private structure FinBoundSite where
  proof : Expr
  closedProof : Expr
  replaceProof : Expr → Expr

private def finBoundSite? (rename : Name → Name) (type : Expr) : Option FinBoundSite := do
  if let .forallE n d b bi := type then
    let site ← finBoundSite? rename b
    return {site with
      closedProof := .lam n d site.closedProof bi
      replaceProof := fun proof => .forallE n d (site.replaceProof proof) bi}
  let .app lhs rhs := type | none
  guard (type.isAppOfArity (rename ``Eq) 3 && rhs.isAppOfArity (rename ``Option.pmap) 6)
  let args := rhs.getAppArgs
  let .lam i idom (.lam h hdom (.app mkFin proof) hbi) ibi := args[3]! | none
  guard (mkFin.isAppOfArity (rename ``Fin.mk) 2 && mkFin.appArg! == .bvar 1)
  let bind := fun body => Expr.lam i idom (.lam h hdom body hbi) ibi
  let replaceProof := fun p => mkApp lhs (mkAppN rhs.getAppFn (args.set! 3 (bind (.app mkFin p))))
  return { proof, closedProof := bind proof, replaceProof }

/-- The two search equations use choice inside the proof of a Fin bound. Compare the
complete, binder-closed proof types and recheck the single replacement in both kernels. -/
private def checkedFinBound (official strict : Environment) (owner name : Name)
    (pinned target : Expr) : Bool := (Option.isSome <| do
  guard ((owner == `Init.Data.Array.Find && name == ``Array.findFinIdx?_eq_pmap_findIdx?) ||
    (owner == `Init.Data.List.Find && name == ``List.findFinIdx?_eq_pmap_findIdx?))
  let src ← finBoundSite? id pinned
  let dst ← finBoundSite? InitKernelPort.portName target
  let prop ← (Kernel.check official {} src.closedProof).toOption
  let strictProp ← (Kernel.check strict {} dst.closedProof).toOption
  guard ((← (Kernel.check official {} prop).toOption).isProp &&
    (← (Kernel.check strict {} strictProp).toOption).isProp)
  let translate := InitKernelPort.translate InitKernelPort.portName
  guard (Kernel.isDefEqGuarded strict {} (translate prop) strictProp)
  let revised := src.replaceProof (InitKernelPort.translate InitKernelPort.originalName dst.proof)
  guard ((Kernel.check official {} revised).isOk && Kernel.isDefEqGuarded official {} pinned revised)
  let expected := translate revised
  guard ((Kernel.check strict {} expected).isOk && Kernel.isDefEqGuarded strict {} expected target))

/-- The public `npow a 0` branch reduces for an arbitrary `a`. Check the application
in the exported upstream environment, then check both translated endpoints in the strict one. -/
private def checkedEnvelopePowZero (visible strict : Environment) (owner : Name) (source : ConstantInfo)
    (pinned target : Expr) : Bool := (Option.isSome <| do
  guard (owner == `Init.Grind.Ring.Envelope && source.name == `Lean.Grind.Ring.OfSemiring.pow_zero)
  let entry ← visible.find? source.name
  guard (source.isTheorem && entry.levelParams == source.levelParams && entry.type.equal source.type &&
    pinned.getForallArity == 3)
  let (_, lhs, rhs) ← pinned.getForallBody.eq?
  guard (lhs.isAppOfArity `Lean.Grind.Ring.OfSemiring.npow 4 &&
    rhs.isAppOfArity `Lean.Grind.Ring.OfSemiring.natCast 3)
  let args := lhs.getAppArgs
  guard (args.extract 0 3 == #[.bvar 2, .bvar 1, .bvar 0] &&
    rhs.getAppArgs.extract 0 2 == #[.bvar 2, .bvar 1])
  guard (Kernel.isDefEqGuarded visible {} lhs.appArg! (mkRawNatLit 0) &&
    Kernel.isDefEqGuarded visible {} rhs.appArg! (mkRawNatLit 1))
  let reduced := pinned.replace fun e => if e.equal lhs then some rhs else none
  guard ((Kernel.check visible {} pinned).isOk && (Kernel.check visible {} reduced).isOk &&
    Kernel.isDefEqGuarded visible {} pinned reduced)
  let translated := InitKernelPort.translate InitKernelPort.portName reduced
  guard ((Kernel.check strict {} translated).isOk && Kernel.isDefEqGuarded strict {} translated target))

/-- The Boolean projection discards the proof used by the classical decision transfer. -/
private def checkedDecisionProjection (visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : Bool :=
  owner == `Init.Classical && source.name == `Classical.decide_not && source.isTheorem &&
  visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
  missing == #[InitKernelPort.portName `Classical.decidable_of_decidable_not] && Id.run do
    let common := InitKernelPort.translate InitKernelPort.originalName target
    let lifted := InitKernelPort.translate InitKernelPort.portName common
    return (Kernel.check visible {} common).isOk && Kernel.isDefEqGuarded visible {} pinned common &&
      (Kernel.check strict {} lifted).isOk && Kernel.isDefEqGuarded strict {} lifted target

/-- String slices traverse their character iterator through the exported ForIn instance.
Use the instance projection for the second traversal and compare the complete public law. -/
private def checkedSliceForIn (visible strict : Environment) (owner : Name) (src : ConstantInfo)
    (pinned target : Expr) (missing : Array Name) : Bool := Id.run do
  unless owner == `Init.Data.String.Lemmas.Iterate && src.name == `String.Slice.forIn_eq_forIn_chars &&
      src.isTheorem && missing == #[InitKernelPort.portName `Std.Iterators.Types.Map.instIteratorLoop] &&
      visible.getModuleIdxFor? src.name == visible.getModuleIdx? owner do return false
  let common := InitKernelPort.translate InitKernelPort.originalName target
  let lifted := InitKernelPort.translate InitKernelPort.portName common
  return (Kernel.check visible {} common).isOk && Kernel.isDefEqGuarded visible {} pinned common &&
    (Kernel.check strict {} lifted).isOk && Kernel.isDefEqGuarded strict {} lifted target

/-- The order of functions uses the pointwise relation. Its antisymmetry proof is
absent from the strict library. A theorem projecting just the relation can still
have a common public type. Reduce only subterms involving the missing instances,
then check the whole type in each exported environment. -/
private def checkedOrderFields (visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : Bool := Id.run do
  let orderInstances := [`Lean.Order.instOrderPi, `Lean.Order.ImplicationOrder.instOrder,
    `Lean.Order.ReverseImplicationOrder.instOrder, `Lean.Order.instPartialOrderStateT,
    `Lean.Order.instPartialOrderStateRefT', `Lean.Order.instPartialOrderReaderT,
    `Lean.Grind.Ring.OfSemiring.instLEQOfOrderedAdd, `Lean.Grind.Ring.OfSemiring.instLTQOfOrderedAdd]
  let absent := missing.map InitKernelPort.originalName
  unless source.isTheorem && absent.all orderInstances.contains &&
      (visible.find? source.name).any (fun ci => ci.type.equal source.type) &&
      visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner do return false
  let usesMissing := fun (e : Expr) => e.getUsedConstants.any absent.contains
  let mut reduced := pinned
  for _ in [:16] do
    let step := reduced.replace fun e => do
      guard ((e.isApp || e.isProj) && usesMissing e && !e.getAppFn.constName?.any absent.contains)
      let simplified ← (Kernel.whnf visible {} e).toOption
      guard (!simplified.equal e)
      return simplified
    if step.equal reduced then break
    reduced := step
  let translated := InitKernelPort.translate InitKernelPort.portName reduced
  return !usesMissing reduced && (Kernel.check visible {} pinned).isOk &&
    (Kernel.check visible {} reduced).isOk && Kernel.isDefEqGuarded visible {} pinned reduced &&
    (Kernel.check strict {} translated).isOk && Kernel.isDefEqGuarded strict {} translated target

/-- The lawfulness field supplies termination even for an iterator with infinite paths.
Check the entire record interface with a transparent reference to the pinned default loop. -/
private def lawfulRecordType? (official visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) : IO (Option Expr) := do
  let helper := OmegaChecks.InitPort.LawfulLoop.publicForIn
  unless owner == OmegaChecks.InitPort.LawfulLoop.owner &&
      source.name.getPrefix == ``Std.LawfulIteratorLoop &&
      (visible.find? source.name).any (fun ci => ci.type.equal source.type) &&
      visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      strict.getModuleIdxFor? (InitKernelPort.portName helper) == strict.getModuleIdx? (owner.replacePrefix `Init `OmegaInit) do
    return none
  let reference ← OmegaChecks.InitPort.LawfulLoop.withReference visible helper
  let elaborator ← OmegaChecks.InitPort.LawfulLoop.withReference official helper
  let rewrite := Lean.Meta.transform pinned (pre := fun term => do
    let some call ← OmegaChecks.InitPort.LawfulLoop.projectDefault? term helper | return .continue
    return .done (← instantiateMVars call))
  let .ok common ← (rewrite.run' |>.toIO' {fileName := "<public lawfulness field>", fileMap := default}
      {env := elaborator}).toBaseIO | return none
  let translated := InitKernelPort.translate InitKernelPort.portName common
  unless common.getUsedConstants.contains helper && !common.hasMVar &&
      (Kernel.check visible {} pinned).isOk && (Kernel.check reference {} common).isOk &&
      Kernel.isDefEqGuarded reference {} common pinned && (Kernel.check strict {} translated).isOk &&
      Kernel.isDefEqGuarded strict {} translated target do return none
  return some translated

/-- Elaborate the termination witness at each actual use of a pinned loop.
Dropping just that witness must recover the original statement literally. -/
public def finiteInstanceType? (official visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : IO (Option Expr) := do
  let #[absent] := missing | return none
  if absent == InitKernelPort.portName ``Std.IteratorLoop.defaultImplementation then
    if let some mapped ← lawfulRecordType? official visible strict owner source pinned target then return some mapped
  let some rule := OmegaChecks.InitPort.LawfulLoop.publicOperations.find? (fun rule =>
      InitKernelPort.portName rule.trigger == absent) | return none
  let some instanceInfo := visible.find? rule.trigger | return none
  let some helperOwner := strict.getModuleIdx? (rule.owner.replacePrefix `Init `OmegaInit) | return none
  let arity := instanceInfo.type.getForallArity
  let original := rule.trigger
  let helper := rule.helper
  let direct := helper == OmegaChecks.InitPort.LawfulLoop.publicForIn
  let proofAlias := (source matches .defnInfo _) && (Kernel.check visible {} pinned).toOption.any Expr.isProp
  unless (source.isTheorem || proofAlias) &&
      (visible.find? source.name).any (fun ci => ci.type.equal source.type) &&
      visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      strict.getModuleIdxFor? (InitKernelPort.portName helper) == some helperOwner &&
      (Kernel.check visible {} pinned).isOk do return none
  let rewrite := Lean.Meta.transform pinned (pre := fun call => do
    unless call.isAppOfArity original arity do return .continue
    if direct then
      let some specialized ← OmegaChecks.InitPort.LawfulLoop.forInWithWitness? call helper | return .continue
      return .done (← instantiateMVars specialized)
    let loop ← Lean.Meta.inferType call
    unless loop.isAppOfArity ``Std.IteratorLoop 5 do return .continue
    let args := loop.getAppArgs
    let finite ← Lean.Meta.mkAppOptM ``Std.Iterators.Finite #[args[0]!, args[1]!, args[2]!, args[3]!]
    let some witness ← Lean.Meta.synthInstance? finite | return .continue
    let specialized := mkAppN (mkConst helper call.getAppFn.constLevels!) call.getAppArgs
    return .done (mkApp specialized (← instantiateMVars witness)))
  let .ok mapped ← (rewrite.run' |>.toIO' {fileName := "<finite loop>", fileMap := default} {env := official}).toBaseIO
    | return none
  unless mapped.getUsedConstants.contains helper && !mapped.hasMVar do return none
  let restored := mapped.replace fun e => do
    guard (e.isAppOfArity helper (arity + 1))
    let args := e.getAppArgs
    let operands := if direct then args.extract 0 9 ++ args.extract 10 args.size else args.pop
    return mkAppN (mkConst original e.getAppFn.constLevels!) operands
  let translated := InitKernelPort.translate InitKernelPort.portName mapped
  unless restored.equal pinned && (Kernel.check strict {} translated).isOk &&
      Kernel.isDefEqGuarded strict {} translated target do return none
  return some translated

private inductive FiniteConsumerType where
  | notApplicable
  | checked
  | gap (reason : String)

/-- At a finite use, the official total consumer projects the iterator out of its
wrapper. Elaborate the finite instance at the use in the pinned statement, then
check the complete statement in both ordinary export environments. -/
private def checkFiniteConsumer (official visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : IO FiniteConsumerType := do
  let consumers := [``Std.Iter.toList, ``Std.Iter.toListRev, ``Std.Iter.toArray, ``Std.Iter.atIdxSlow?,
    ``Std.IterM.toList, ``Std.IterM.toListRev, ``Std.IterM.toArray,
    ``Std.Slice.toList, ``Std.Slice.toListRev, ``Std.Slice.toArray]
  unless !source.isAxiom && !source.isUnsafe && !source.isPartial &&
      missing.all (fun n => consumers.contains (InitKernelPort.originalName n)) &&
      visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      (visible.find? source.name).any (fun entry => entry.type.equal source.type) do return .notApplicable
  let specialized ← OmegaChecks.InitCompiler.finiteCollectors official pinned
  if specialized.equal pinned || !(Kernel.check visible {} pinned).isOk then return .notApplicable
  let expected := InitKernelPort.translate InitKernelPort.portName specialized
  let upstreamChecks := (Kernel.check visible {} specialized).isOk
  let upstreamConverts := upstreamChecks && Kernel.isDefEqGuarded visible {} pinned specialized
  let strictConverts := (Kernel.check strict {} expected).isOk && Kernel.isDefEqGuarded strict {} expected target
  if upstreamConverts && strictConverts then return .checked
  let hiddenSlices := missing.map InitKernelPort.originalName |>.filter fun n =>
    [``Std.Slice.toList, ``Std.Slice.toListRev, ``Std.Slice.toArray].contains n &&
      (visible.find? n).any (fun ci => (ci.value? (allowOpaque := true)).isNone)
  if hiddenSlices.isEmpty || upstreamConverts || expected.getUsedConstants.any missing.contains then
    return .notApplicable
  let sourceResult := if upstreamChecks then
    "The exported upstream kernel checks the finite-iterator signature but it does not convert to the pinned type."
    else "The exported upstream kernel rejects the finite-iterator signature."
  let strictResult := if strictConverts then "It checks and converts to the exported strict signature."
    else "It fails to check or convert to the exported strict signature."
  let names := fun (ns : Array Name) => String.intercalate ", " (ns.toList.map Name.toString)
  return .gap (s!"missing type dependencies: {names missing}. The upstream public interface hides the body of " ++
    s!"{names hiddenSlices}. {sourceResult} {strictResult}")

/-- Check a public well-founded loop spelling against the complete pinned and strict propositions. -/
private def finiteLoopGap? (visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : Option String := do
  let original := missing.map InitKernelPort.originalName
  let search := original == #[`String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep] ||
    original == #[`String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorLoopIdSearchStep]
  let fold := owner == `Init.Data.String.Lemmas.Iter && [
    (`Std.Iter.joinString_eq, `Std.Iter.joinString),
    (`Std.Iter.intercalateString_eq, `Std.Iter.intercalateString)].any fun (theoremName, operation) =>
      source.name == theoremName && original.size == 2 && original.contains operation && original.contains `Std.Iter.toList
  let mapped := original == #[`Std.Iterators.Types.Map.instIteratorLoop] && (match owner with
    | `Init.Data.String.Lemmas.Iterate =>
      [`String.forIn_eq_forIn_chars, `String.Slice.forIn_eq_forIn_chars].contains source.name
    | `Init.Data.Iterators.Lemmas.Combinators.FilterMap =>
      [`Std.Iter.all_map, `Std.Iter.any_map, `Std.Iter.count_map, `Std.Iter.fold_map,
       `Std.Iter.length_map].contains source.name
    | _ => false)
  guard (search || fold || mapped)
  let proofAlias := mapped && source.name == `Std.Iter.count_map &&
    (source matches .defnInfo _) && (Kernel.check visible {} pinned).toOption.any Expr.isProp
  guard ((source.isTheorem || proofAlias) && visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
    (visible.find? source.name).any (fun ci => ci.type.equal source.type))
  let helper := OmegaChecks.InitPort.LawfulLoop.helper
  let recovered := InitKernelPort.translate InitKernelPort.originalName target
  guard (recovered.getUsedConstants.contains helper)
  let published := recovered.replace fun
    | .const n us => if n == helper then some (.const ``Std.IterM.DefaultConsumers.forIn'.wf us) else none
    | _ => none
  let translated := InitKernelPort.translate InitKernelPort.portName published
  guard ((Kernel.check visible {} pinned).isOk && (Kernel.check visible {} published).isOk &&
    (Kernel.check strict {} translated).isOk && Kernel.isDefEqGuarded strict {} translated target &&
    !Kernel.isDefEqGuarded visible {} published pinned)
  let absent := String.intercalate ", " (missing.toList.map Name.toString)
  let conclusion := if search then "The pinned public signature retains the default string search loop and fails this conversion."
    else if mapped then "The pinned map iterator loop and its finite-loop spelling fail conversion in the upstream kernel."
    else "The pinned public string fold and its finite-loop spelling fail conversion in the upstream kernel."
  guard (!fold || !published.getUsedConstants.any isPrivateName)
  return s!"missing type dependencies: {absent}. The full type using Std.IterM.DefaultConsumers.forIn'.wf " ++
    "checks in both public environments and converts to the strict signature. " ++ conclusion

/-- Spell each public matcher call using the forward or backward pattern instance resolved under its binders. -/
public def patternSkipType? (official : Environment) (pinned : Expr) (model : Name) :
    IO (Option (Name × Name × Expr)) := do
  let (operation, patternClass, lawClass) ← match model with
    | `String.Slice.Pattern.Model.matchAt? => pure (`String.Slice.Pos.skip?, `String.Slice.Pattern.ForwardPattern,
      `String.Slice.Pattern.Model.LawfulForwardPatternModel)
    | `String.Slice.Pattern.Model.revMatchAt? => pure (`String.Slice.Pos.revSkip?, `String.Slice.Pattern.BackwardPattern,
      `String.Slice.Pattern.Model.LawfulBackwardPatternModel)
    | _ => return none
  let specialize := Meta.transform pinned (pre := fun e => do
    unless e.isAppOfArity model 5 do return .continue
    let #[carrier, pat, modelInst, slice, pos] := e.getAppArgs | return .continue
    let inst ← Meta.synthInstance (mkApp2 (mkConst patternClass) carrier pat)
    -- A second language can use the same pattern and executable matcher. The law
    -- must identify that operation with this occurrence’s specific language.
    let _ ← Meta.synthInstance (mkApp4 (mkConst lawClass) carrier pat inst modelInst)
    return .done (mkAppN (mkConst operation) #[carrier, slice, pos, pat, inst]))
  let result ← (specialize.run' |>.toIO' {fileName := "<pattern skip>", fileMap := default}
    {env := official}).toBaseIO
  return result.toOption.map fun concrete => (operation, patternClass, concrete)

/-- Resolve the language, operation and law under the original binders. Unfold the reference
in the standard kernel and its executable implementation in the strict public kernel. -/
public def lawfulMatcherType? (official visible strict templates : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : IO (Option Expr) := do
  let #[absent] := missing | return none
  let some rule := OmegaChecks.InitPort.PatternMatch.lawfulMatchers.find? (fun rule =>
    InitKernelPort.portName rule.original == absent) | return none
  let some (.defnInfo impl) := templates.find? rule.implementation | return none
  unless source.isTheorem && (visible.find? source.name).any (fun entry => entry.type.equal source.type) &&
      visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner do return none
  let elaborator ← OmegaChecks.InitPort.PatternMatch.addReferences official templates [rule]
  let reference ← OmegaChecks.InitPort.PatternMatch.addReferences visible templates [rule]
  let rewrite := Meta.transform pinned (pre := fun call => do
    unless call.isAppOfArity rule.original 5 do return .continue
    let some specialized ← OmegaChecks.InitPort.PatternMatch.specialize? rule call | return .continue
    return .done (← instantiateMVars specialized))
  let .ok mapped ← (rewrite.run' |>.toIO' {fileName := "<lawful matcher>", fileMap := default}
      {env := elaborator}).toBaseIO | return none
  let concrete := mapped.replace fun e => do
    let .const n levels := e | none
    guard (n == rule.helper)
    return impl.value.instantiateLevelParams impl.levelParams levels
  let translated := InitKernelPort.translate InitKernelPort.portName concrete
  unless mapped.getUsedConstants.contains rule.helper && !mapped.hasMVar &&
      (Kernel.check visible {} pinned).isOk && (Kernel.check reference {} mapped).isOk &&
      Kernel.isDefEqGuarded reference {} mapped pinned && (Kernel.check strict {} translated).isOk &&
      Kernel.isDefEqGuarded strict {} translated target do return none
  return some translated

/-- Compare the concrete forward or backward skip call with the model call wherever it
occurs in the full signature. The character and predicate instances and the pattern
available to a generic position are resolved under the declaration's binders. -/
private def patternSkipGap? (official visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : IO (Option String) := do
  unless [`Init.Data.String.Lemmas.Pattern.Char, `Init.Data.String.Lemmas.Pattern.Pred,
      `Init.Data.String.Lemmas.Pattern.TakeDrop.Basic].contains owner do return none
  let #[absent] := missing | return none
  let model := InitKernelPort.originalName absent
  let some publicModel := visible.find? model | return none
  unless source.isTheorem && visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      (visible.find? source.name).any (fun entry => entry.type.equal source.type) &&
      (publicModel.value? (allowOpaque := true)).isNone do return none
  let some (operation, patternClass, concrete) ← patternSkipType? official pinned model | return none
  let translated := InitKernelPort.translate InitKernelPort.portName concrete
  unless !concrete.hasMVar && !concrete.getUsedConstants.contains model &&
      (Kernel.check visible {} pinned).isOk && (Kernel.check visible {} concrete).isOk &&
      (Kernel.check strict {} translated).isOk && Kernel.isDefEqGuarded strict {} translated target &&
      !Kernel.isDefEqGuarded visible {} pinned concrete do return none
  return some <| s!"missing type dependencies: {absent}. The exported upstream model has no visible body. " ++
    s!"The full type using {operation} and its resolved {patternClass} instance checks in both environments. " ++
    "It converts to the strict signature. The exported upstream signature fails this conversion."

/-- Form the complete pinned type in the strict public environment before comparing it
with the export. Checked reformulations explain which parts of an open interface work. -/
public def originalTypeGap? (official visible strict : Environment) (owner : Name)
    (source target : ConstantInfo) (witnesses? : Option Environment := none) : IO (Option String) := do
  if source.numLevelParams != target.numLevelParams then return some "universe parameter count"
  let pinned := source.type.instantiateLevelParams source.levelParams (target.levelParams.map Level.param)
  let expected := InitKernelPort.translate InitKernelPort.portName pinned
  if (Kernel.check strict {} expected).isOk &&
      (expected.equal target.type || Kernel.isDefEqGuarded strict {} expected target.type) then return none
  let missing := (expected.getUsedConstants.filter (fun n => !strict.contains n)).qsort Name.lt
  unless missing.isEmpty do
    let gap := "missing type dependencies: " ++ String.intercalate ", " (missing.toList.map Name.toString)
    if checkedDecisionProjection visible strict owner source pinned target.type missing ||
        checkedSliceForIn visible strict owner source pinned target.type missing ||
        checkedFinBound official strict owner source.name pinned target.type ||
        checkedEnvelopePowZero visible strict owner source pinned target.type ||
        checkedOrderFields visible strict owner source pinned target.type missing ||
        EnvelopePublicTypes.checked visible strict owner source pinned target.type then
      return some (gap ++ ". A definitionally equal reformulation checks in the public kernels.")
    if (← finiteInstanceType? official visible strict owner source pinned target.type missing).isSome ||
        (← FiniteSliceTypes.specializedType? official visible strict owner source pinned target.type missing).isSome ||
        (FiniteStringFolds.specializedType? visible strict owner source pinned target.type missing).isSome then
      return some (gap ++ ". The finite-iterator reformulation checks in both public kernels.")
    match ← checkFiniteConsumer official visible strict owner source pinned target.type missing with
    | .checked => return some (gap ++ ". The finite-iterator reformulation checks in both public kernels.")
    | .gap reason => return some reason
    | .notApplicable => pure ()
    if let some gap := finiteLoopGap? visible strict owner source pinned target.type missing then
      return some gap
    if let some gap ← patternSkipGap? official visible strict owner source pinned target.type missing then
      return some gap
    if let some detail := EnvelopePublicTypes.reductionGap? official visible strict owner source pinned target.type then
      let message := gap ++ ". " ++ detail
      if let some witnesses := witnesses? then
        if let some extra ← EnvelopePublicTypes.orderCoherenceGap? visible strict witnesses owner source then
          return some (message ++ " " ++ extra)
      return some message
    return some gap
  return some "pinned type does not check or convert to the exported type"

end OmegaChecks.InitInventory
