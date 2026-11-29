module
public import Lean
import Init.Internal.Order.MonadTail
import OmegaChecks.InitInventory.Replay

namespace OmegaChecks.InitBoundaries.FlatOrderChoice
open Lean Meta Order
universe u

private abbrev idRelation {α : Type u} [h : Nonempty α] : α → α → Prop :=
  @PartialOrder.rel α (@MonadTail.instCCPO Id _ instMonadTailId α h).toPartialOrder

private abbrev exceptRelation {α : Type u} [h : Nonempty α] : Except Empty α → Except Empty α → Prop :=
  @PartialOrder.rel _ (@MonadTail.instCCPO (Except Empty) _ instMonadTailExcept α h).toPartialOrder

/-- An exception with empty error type necessarily contains its successful result. -/
public def fromExcept (pick : {α : Type u} → Nonempty α → Except Empty α) : type_of% @Classical.choice.{u+1} :=
  fun {_} h => match pick h with
    | .ok a => a
    | .error e => nomatch e

public def supports (owner name : Name) := owner == `Init.Internal.Order.MonadTail &&
  [``instMonadTailId, ``instMonadTailExcept].contains name

/-- Project just the relation, before supplying either of its two compared elements.
Its public inductive head has a data index. Abstracting the original type and
nonemptiness parameters of that index gives a selector even on an empty error type. -/
public def certify (visible official witnesses : Environment) (source : ConstantInfo) : MetaM Unit := do
  let owner := `Init.Internal.Order.MonadTail
  let idCase := source.name == ``instMonadTailId
  unless supports owner source.name && !source.isUnsafe && !source.isPartial &&
      (source matches .defnInfo _) && visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      (visible.find? source.name).any (fun ci => ci.type.equal source.type && ci.value?.isSome) do
    throwError "missing public MonadTail instance {source.name}"
  let template := if idCase then ``idRelation else ``exceptRelation
  let some projection := (witnesses.find? template).bind ConstantInfo.value? | throwError "missing {template}"
  let some decoder := witnesses.find? ``fromExcept | throwError "missing empty-exception decoder"
  let [u] := decoder.levelParams.map Level.param | throwError "expected a polymorphic selector"
  let some ax := visible.find? ``Classical.choice | throwError "missing pinned choice type"
  let expected := ax.type.instantiateLevelParams ax.levelParams [u.succ]
  unless projection.getUsedConstants.contains source.name do throwError "projection misses {source.name}"
  lambdaTelescope projection fun params field => do
    unless params.size == 2 && field.getAppFn.isConstOf ``PartialOrder.rel do
      throwError "expected a projection before either compared element is supplied"
    let ctx ← getLCtx
    let _ ← ofExceptKernelException (Kernel.check visible ctx field)
    let rel ← ofExceptKernelException (Kernel.whnf visible ctx field)
    unless rel.isAppOfArity ``FlatOrder.rel 2 do throwError "missing public data index of {source.name}"
    let point := rel.appArg!
    let chosen ← ofExceptKernelException (Kernel.whnf visible ctx point)
    unless chosen.isAppOfArity ``Classical.choice 2 &&
        Kernel.isDefEqGuarded visible ctx chosen.getAppArgs[0]! rel.getAppArgs[0]! do
      throwError "wrong selected carrier in {source.name}"
    let select ← mkLambdaFVars params point
    let input ← ofExceptKernelException (Kernel.check visible {} select)
    let decoderType := decoder.type.instantiateLevelParams decoder.levelParams [u]
    let wanted := if idCase then expected else decoderType.bindingDomain!
    unless !select.hasFVar && Kernel.isDefEqGuarded visible {} input wanted do
      throwError "the selected point requires further inputs in {source.name}"
    let result := if idCase then select else mkApp (mkConst decoder.name [u]) select
    let output ← ofExceptKernelException (Kernel.check witnesses {} result)
    unless Kernel.isDefEqGuarded witnesses {} output expected do throwError "wrong choice type in {source.name}"
  discard <| replayBoundaryDependencies official witnesses [``fromExcept]

end OmegaChecks.InitBoundaries.FlatOrderChoice
