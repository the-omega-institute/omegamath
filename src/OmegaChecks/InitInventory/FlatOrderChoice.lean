module
public import Lean
import Init.Internal.Order.MonadTail
import OmegaChecks.InitInventory.Replay
import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.EffectRun

namespace OmegaChecks.InitBoundaries.FlatOrderChoice
open Lean Meta Order InitKernelPort
universe u

private abbrev idRelation {α : Type u} [h : Nonempty α] : α → α → Prop :=
  @PartialOrder.rel α (@MonadTail.instCCPO Id _ instMonadTailId α h).toPartialOrder

private abbrev exceptRelation {α : Type u} [h : Nonempty α] : Except Empty α → Except Empty α → Prop :=
  @PartialOrder.rel _ (@MonadTail.instCCPO (Except Empty) _ instMonadTailExcept α h).toPartialOrder

private abbrev stRel (α : Type) [h : Nonempty α] (x y : ST Unit α) : Prop :=
  @PartialOrder.rel _ (@instCCPOSTOfNonempty α Unit h).toPartialOrder x y

private abbrev estRel (ε : Type) [h : Nonempty ε] (x y : EST ε Unit ε) : Prop :=
  @PartialOrder.rel _ (@instCCPOESTOfNonempty ε Unit ε h).toPartialOrder x y

private abbrev stTail (α : Type) [h : Nonempty α] (x y : ST Unit α) : Prop :=
  @PartialOrder.rel _ (@MonadTail.instCCPO (ST Unit) _ instMonadTailST α h).toPartialOrder x y

private abbrev estTail (α : Type) [h : Nonempty α] (x y : EST α Unit α) : Prop :=
  @PartialOrder.rel _ (@MonadTail.instCCPO (EST α Unit) _ instMonadTailESTOfNonempty α h).toPartialOrder x y

private abbrev eioRel (α : Type) [h : Nonempty α] (x y : EIO α α) : Prop :=
  @PartialOrder.rel _ (@instCCPOEIOOfNonempty α α h).toPartialOrder x y

private abbrev eioTail (α : Type) [h : Nonempty α] (x y : EIO α α) : Prop :=
  @PartialOrder.rel _ (@MonadTail.instCCPO (EIO α) _ instMonadTailEIOOfNonempty α h).toPartialOrder x y

private abbrev baseTail (α : Type) [h : Nonempty α] (x y : BaseIO α) : Prop :=
  @PartialOrder.rel _ (@MonadTail.instCCPO BaseIO _ instMonadTailBaseIO α h).toPartialOrder x y

/-- An exception with empty error type necessarily contains its successful result. -/
public def fromExcept (pick : {α : Type u} → Nonempty α → Except Empty α) : type_of% @Classical.choice.{u+1} :=
  fun {_} h => match pick h with
    | .ok a => a
    | .error e => nomatch e

/-- At the supplied world, both state representations contain an element of the requested type. -/
public def fromState (σ : Type) (world : Void σ)
    (pick : {α : Type} → [Nonempty α] → ST σ α) : type_of% @Classical.choice.{1} :=
  fun {α} h => (@pick α h world).val

public def fromErrorState (σ : Type) (world : Void σ)
    (pick : {α : Type} → [Nonempty α] → EST α σ α) : type_of% @Classical.choice.{1} :=
  fun {α} h => match @pick α h world with
    | .ok a _ => a
    | .error a _ => a

private def stateCases : List (Name × Name × Name × Name) := [
  (`Init.Internal.Order.Basic, ``instCCPOESTOfNonempty, ``estRel, ``fromErrorState),
  (`Init.Internal.Order.Basic, ``instCCPOEIOOfNonempty, ``eioRel, ``fromErrorState),
  (`Init.Internal.Order.Basic, ``instMonoBindEST, ``estRel, ``fromErrorState),
  (`Init.Internal.Order.Basic, ``instMonoBindEIO, ``eioRel, ``fromErrorState),
  (`Init.Internal.Order.MonadTail, ``instCCPOSTOfNonempty, ``stRel, ``fromState),
  (`Init.Internal.Order.MonadTail, ``instMonadTailST, ``stTail, ``fromState),
  (`Init.Internal.Order.MonadTail, ``instMonadTailBaseIO, ``baseTail, ``fromState),
  (`Init.Internal.Order.MonadTail, ``instMonadTailESTOfNonempty, ``estTail, ``fromErrorState),
  (`Init.Internal.Order.MonadTail, ``instMonadTailEIOOfNonempty, ``eioTail, ``fromErrorState)]

public def supports (owner name : Name) :=
  (owner == `Init.Internal.Order.MonadTail && [``instMonadTailId, ``instMonadTailExcept].contains name) ||
  stateCases.any (fun (o, n, _, _) => o == owner && n == name)

private def checkSource (visible : Environment) (owner : Name) (source : ConstantInfo) : MetaM Unit := do
  let subject := [``instMonoBindEST, ``instMonoBindEIO].contains source.name
  unless !source.isUnsafe && !source.isPartial && (if subject then source.isTheorem else source matches .defnInfo _) &&
      (visible.getModuleIdx? owner).isSome && visible.getModuleIdxFor? source.name == visible.getModuleIdx? owner &&
      (visible.find? source.name).any (fun ci => ci.type.equal source.type && (subject || ci.value?.isSome)) do
    throwError "missing public order instance {owner}/{source.name}"

/-- Read the order family from the original MonoBind type. Substituting a fresh
order changes that type even with proof irrelevance and public unfolding enabled. -/
private def subjectRelation (env : Environment) (source : ConstantInfo) (α h x y region field : Expr) : MetaM Expr := do
  let est := source.name == ``instMonoBindEST
  let order := if est then ``instCCPOESTOfNonempty else ``instCCPOEIOOfNonempty
  unless OmegaChecks.InitPort.typeNeedsConstant env source.type order do throwError "missing order in {source.name}"
  let args := if est then #[α, region, h] else #[α, h]
  let subject ← instantiateForall source.type args
  unless subject.isAppOfArity ``MonoBind 3 do throwError "missing MonoBind subject in {source.name}"
  let family := subject.appArg!
  let ctx ← getLCtx
  let familyTy ← ofExceptKernelException (Kernel.check env ctx family)
  withLocalDeclD `alternative familyTy fun other => do
    if Kernel.isDefEqGuarded env (← getLCtx) subject (mkApp subject.appFn! other) then
      throwError "irrelevant order family in {source.name}"
  let carrier := mkApp subject.getAppArgs[0]! α
  let result := mkApp4 field.getAppFn carrier (mkApp family α) x y
  unless Kernel.isDefEqGuarded env ctx result field do throwError "the order in {source.name} differs from the CCPO"
  return result

/-- With compared functions kept free, only the type, nonemptiness and world may occur
in the point index of the exported relation. The original type of choice fixes its universe. -/
private def certifyState (visible witnesses : Environment) (source : ConstantInfo) (template decoder : Name) :
    MetaM Expr := do
  let some projection := (witnesses.find? template).bind ConstantInfo.value? | throwError "missing {template}"
  let some ax := visible.find? ``Classical.choice | throwError "missing pinned choice type"
  unless source.isTheorem || projection.getUsedConstants.contains source.name do throwError "projection misses {source.name}"
  lambdaTelescope projection fun params field => do
    let #[α, h, x, y] := params | throwError "expected two parameters and two compared functions"
    unless field.isAppOfArity ``PartialOrder.rel 4 do throwError "expected public relation projection"
    let region := if [``eioRel, ``eioTail, ``baseTail].contains template then mkConst ``IO.RealWorld else mkConst ``Unit
    let field ← if source.isTheorem then subjectRelation visible source α h x y region field else pure field
    let _ ← ofExceptKernelException (Kernel.check visible (← getLCtx) field)
    let .forallE w domain pred _ ← ofExceptKernelException (Kernel.whnf visible (← getLCtx) field)
      | throwError "expected pointwise relation in {source.name}"
    unless Kernel.isDefEqGuarded visible (← getLCtx) domain (mkApp (mkConst ``Void) region) do
      throwError "wrong state region in {source.name}"
    withLocalDeclD w domain fun world => do
      let ctx ← getLCtx
      let relation ← ofExceptKernelException (Kernel.whnf visible ctx (pred.instantiate1 world))
      unless relation.isAppOfArity ``FlatOrder.rel 4 do throwError "missing public flat relation in {source.name}"
      let args := relation.getAppArgs
      unless args[2]!.eqv (mkApp x world) && args[3]!.eqv (mkApp y world) do
        throwError "wrong compared actions in {source.name}"
      let point := args[1]!
      let pick ← mkLambdaFVars #[α, h, world] point
      unless !pick.hasFVar do throwError "the selected state depends on compared actions in {source.name}"
      let input ← ofExceptKernelException (Kernel.check visible {} pick)
      let decode := mkApp2 (mkConst decoder) region world
      let shape ← ofExceptKernelException (Kernel.check witnesses ctx decode)
      unless shape.isForall && Kernel.isDefEqGuarded visible ctx input shape.bindingDomain! do
        throwError "wrong public type of the selected state in {source.name}"
      let chosen := mkApp decode pick
      let result ← ofExceptKernelException (Kernel.check witnesses ctx chosen)
      let wanted := ax.type.instantiateLevelParams ax.levelParams [.succ .zero]
      unless Kernel.isDefEqGuarded witnesses ctx result wanted do throwError "wrong choice type in {source.name}"
      return region

/-- Recover the choice type from the data index of the exported relation.
In the state cases, strict replay supplies the initial world of the selected region. -/
public def certify (visible official witnesses : Environment) (owner : Name) (source : ConstantInfo) :
    MetaM (Option (Name × Expr)) := do
  unless supports owner source.name do throwError "unsupported {owner}/{source.name}"
  checkSource visible owner source
  if let some (_, _, template, decoder) := stateCases.find? (fun (_, n, _, _) => n == source.name) then
    let region ← certifyState visible witnesses source template decoder
    return some (decoder, region)
  let idCase := source.name == ``instMonadTailId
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
  return none

/-- Apply the decoder to the actual strict initial world and replay the resulting
closed implication from the projected point family to small choice. -/
public def replayState (witnesses : Environment) (strict : Kernel.Environment) (decoder : Name) (region : Expr) :
    IO Nat := do
  let kernel ← OmegaChecks.InitPort.restoreEvidence witnesses strict decoder
  let token ← if region.isConstOf ``IO.RealWorld then OmegaChecks.InitPort.EffectRun.strictWorld kernel else do
    unless region.isConstOf ``Unit do throw <| IO.userError "unexpected state region"
    pure (translate portName (mkApp2 (mkConst ``Void.mk) region (mkConst ``Unit.unit)))
  let selected := mkApp2 (mkConst (portName decoder)) (translate portName region) token
  let env := Environment.ofKernelEnv kernel
  let .ok type := Kernel.check env {} selected | throw <| IO.userError "strict world rejected by selection decoder"
  let some choice := witnesses.find? ``Classical.choice | throw <| IO.userError "missing small choice type"
  let expected := translate portName (choice.type.instantiateLevelParams choice.levelParams [1])
  unless type.isForall && !type.bindingBody!.hasLooseBVar 0 && Kernel.isDefEqGuarded env {} type.bindingBody! expected do
    throw <| IO.userError "incorrect strict selection implication"
  let root := portName (decoder ++ region.constName!)
  let decl := Declaration.defnDecl {
    name := root
    levelParams := []
    type, value := selected
    hints := .opaque, safety := .safe }
  let .ok closed := kernel.addDeclCore 0 1000 decl none | throw <| IO.userError "invalid strict selection decoder"
  OmegaChecks.InitPort.replayStrict closed #[root]

end OmegaChecks.InitBoundaries.FlatOrderChoice
