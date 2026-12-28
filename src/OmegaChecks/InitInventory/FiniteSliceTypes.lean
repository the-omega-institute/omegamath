module
public import Lean
public import OmegaChecks.InitPort.Translation
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Slice.InternalLemmas

open Lean Meta Std Std.Iterators InitKernelPort

namespace OmegaChecks.InitInventory.FiniteSliceTypes

/-- The official frontend's finite slice operations specialize the pinned collector itself. -/
@[expose] public def listReference {γ : Type u} {α β : Type v}
    [ToIterator (Slice γ) Id α β] [Iterator α Id β] (s : Slice γ) [Finite α Id] : List β :=
  s.toList

@[expose] public def arrayReference {γ : Type u} {α β : Type v}
    [ToIterator (Slice γ) Id α β] [Iterator α Id β] (s : Slice γ) [Finite α Id] : Array β :=
  s.toArray

public theorem listAgreement.{u,v} : @listReference.{u,v} =
    (fun {γ : Type u} {α β : Type v} [ToIterator (Slice γ) Id α β] [Iterator α Id β]
      (s : Slice γ) [Finite α Id] => (Iter.Total.mk (Slice.Internal.iter s)).toList) := by
  funext γ α β toIter iter s finite
  exact Slice.Internal.toList_eq_toList_iter

public theorem arrayAgreement.{u,v} : @arrayReference.{u,v} =
    (fun {γ : Type u} {α β : Type v} [ToIterator (Slice γ) Id α β] [Iterator α Id β]
      (s : Slice γ) [Finite α Id] => (Iter.Total.mk (Slice.Internal.iter s)).toArray) := by
  funext γ α β toIter iter s finite
  exact Slice.Internal.toArray_eq_toArray_iter

@[expose] public def reverseReference {γ : Type u} {α β : Type v}
    [ToIterator (Slice γ) Id α β] [Iterator α Id β] (s : Slice γ) [Finite α Id] : List β :=
  s.toListRev

public theorem reverseAgreement.{u,v} : @reverseReference.{u,v} =
    (fun {γ : Type u} {α β : Type v} [ToIterator (Slice γ) Id α β] [Iterator α Id β]
      (s : Slice γ) [Finite α Id] => (Iter.Total.mk (Slice.Internal.iter s)).toListRev) := by
  funext γ α β toIter iter s finite
  exact Slice.Internal.toListRev_eq_toListRev_iter

public def owner := `Init.Data.Slice.Operations

public def agreements : Array (Name × Name × Name) := #[
  (`Std.Slice._finiteToList, ``listReference, ``listAgreement),
  (`Std.Slice._finiteToArray, ``arrayReference, ``arrayAgreement),
  (`Std.Slice._finiteToListRev, ``reverseReference, ``reverseAgreement)]

private def consumers : Array (Name × Name) := #[
  (``Std.Slice.toList, `Std.Slice._finiteToList), (``Std.Slice.toArray, `Std.Slice._finiteToArray),
  (``Std.Slice.toListRev, `Std.Slice._finiteToListRev)]

private def iteratorCollectors : Array (Name × Name) := #[
  (``Std.Iter.toList, ``Std.Iter.Total.toList), (``Std.Iter.toArray, ``Std.Iter.Total.toArray),
  (``Std.Iter.toListRev, ``Std.Iter.Total.toListRev)]

/-- Install transparent references in the official environment used to translate declarations. -/
public def addReferences (source templates : Environment) : IO Environment := do
  let mut env := source
  for ((op, _), (helper, reference, _)) in consumers.zip agreements do
    unless source.contains op do continue
    let some (.defnInfo alias) := templates.find? reference | throw <| IO.userError s!"missing {reference}"
    let decl := Declaration.defnDecl {alias with name := helper, all := [helper]}
    match env.addDeclCore 0 1000 decl none with
    | .ok next => env := next
    | .error e => throw <| IO.userError (← e.toMessageData {} |>.toString)
  return env

public def usesCollector (e : Expr) : Bool :=
  let used := e.getUsedConstants
  consumers.any (fun (op, _) => used.contains op)

/-- Supply the termination witness at each saturated slice call, under its actual binders. -/
public def specialize (env : Environment) (pinned : Expr) : IO Expr := do
  unless usesCollector pinned do return pinned
  let rewrite := Meta.transform pinned (pre := fun call => do
    if let some (_, total) := iteratorCollectors.find? (fun (r : Name × Name) => call.isAppOfArity r.1 4) then
      let args := call.getAppArgs
      let wrapped ← mkAppOptM ``Std.Iter.Total.mk #[args[0]!, args[1]!, args[3]!]
      if let some op ← observing? (mkAppOptM total #[args[0]!, args[1]!, args[2]!, none, wrapped]) then
        return .visit (← instantiateMVars op)
      return .continue
    let some (_, helper) := consumers.find? (fun (row : Name × Name) => call.isAppOfArity row.1 6) | return .continue
    let args := call.getAppArgs
    let levels := call.getAppFn.constLevels!
    let [_, v] := levels | return .continue
    let finiteTy := mkApp4 (mkConst ``Finite [v,v]) args[1]! (mkConst ``Id [v]) args[2]! args[4]!
    let some finite ← Meta.synthInstance? finiteTy | return .continue
    return .visit (mkApp (mkAppN (mkConst helper levels) args) (← instantiateMVars finite)))
  let .ok mapped ← (rewrite.run' |>.toIO' {fileName := "<finite slice>", fileMap := default} {env}).toBaseIO
    | return pinned
  return if mapped.hasMVar then pinned else mapped

private partial def eraseWitnesses (e : Expr) : Expr :=
  e.replace fun call => do
    let (op, _) ← consumers.find? (fun (_, helper) => call.isAppOfArity helper 7)
    return mkAppN (mkConst op call.getAppFn.constLevels!) (call.getAppArgs.pop.map eraseWitnesses)

/-- Erasing only the inferred witness restores the full official type. The public strict
kernel checks the same complete signature with the computational helper at each site. -/
public def specializedType? (official visible strict : Environment) (owner : Name)
    (source : ConstantInfo) (pinned target : Expr) (missing : Array Name) : IO (Option Expr) := do
  unless source.isTheorem && !missing.isEmpty && missing.all (fun n =>
      (consumers ++ iteratorCollectors).any (fun (op, _) => portName op == n)) &&
      visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      (visible.find? source.name).any (fun ci => ci.type.equal source.type) &&
      (Kernel.check visible {} pinned).isOk do return none
  let mapped ← specialize official pinned
  if mapped.equal pinned then return none
  let lifted := translate portName mapped
  let helpers := agreements.filter (fun (helper, _, _) => mapped.getUsedConstants.contains helper)
  let restored := eraseWitnesses mapped
  -- The iterator part of a bridge equality can already unfold its Total wrapper
  -- after an ordinary official import; the slice operation itself is sealed.
  let restoredInPublic := restored.equal pinned ||
    ((Kernel.check visible {} restored).isOk && Kernel.isDefEqGuarded visible {} restored pinned)
  unless !helpers.isEmpty && helpers.all (fun (h, _, _) =>
      strict.contains (portName h) && strict.getModuleIdxFor? (portName h) ==
        strict.getModuleIdx? (FiniteSliceTypes.owner.replacePrefix `Init `OmegaInit)) &&
      restoredInPublic && (Kernel.check strict {} lifted).isOk &&
      Kernel.isDefEqGuarded strict {} lifted target do return none
  return some lifted

end OmegaChecks.InitInventory.FiniteSliceTypes
