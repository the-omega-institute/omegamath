module
public import OmegaChecks.InitCompiler.LoopProjection
public import OmegaChecks.InitPort.RangeFix
public import Init.Data.Iterators.Consumers.Monadic.Loop
public import Init.Data.Iterators.Combinators.Monadic.FilterMap
public import Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.Iterators.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.WFExtrinsicFix

open Lean Std Std.Iterators

namespace OmegaChecks.InitPort.LawfulLoop

@[expose] public def reference.{w,w',x,x'} : type_of% @IterM.DefaultConsumers.forIn'.wf.{w,w',x,x'} :=
  fun {_ _ _} _ {_} _ lift γ pl _ it init P hp f =>
    IterM.DefaultConsumers.forIn' lift γ pl it init P hp f

@[expose] public def implementation.{w,w',x,x'} : type_of% @reference.{w,w',x,x'} :=
  @IterM.DefaultConsumers.forIn'.wf

private theorem agreeOn {m : Type w → Type w'} {α : Type w} {β : Type w}
    [Iterator α m β]
    {n : Type x → Type x'} [Monad n]
    {lift : ∀ γ δ, (γ → n δ) → m γ → n δ} {γ : Type x}
    (Pl : β → γ → ForInStep γ → Prop)
    (wf : IteratorLoop.WellFounded α m Pl)
    {it : IterM (α := α) m β} {init : γ}
    {P : β → Prop} {hP : ∀ b, it.IsPlausibleIndirectOutput b → P b}
    (f : (b : β) → P b → (c : γ) → n (Subtype (Pl b c))) :
    IterM.DefaultConsumers.forIn' lift γ Pl it init P hP f =
      IterM.DefaultConsumers.forIn'.wf lift γ Pl wf it init P hP f := by
  haveI : Nonempty γ := ⟨init⟩
  rw [IterM.DefaultConsumers.forIn', WellFounded.extrinsicFix₃_eq_fix]; rotate_left
  · apply InvImage.wf
    exact wf
  · fun_induction IterM.DefaultConsumers.forIn'.wf lift γ Pl wf it init P hP f
    rename_i ihy ihs
    rw [WellFounded.fix_eq]
    congr 1; ext step
    cases step.inflate using PlausibleIterStep.casesOn
    · apply congrArg (Bind.bind (f _ _ _)); funext forInStep
      match forInStep with
      | ⟨.yield c, h⟩ => simp (discharger := assumption) [ihy]
      | ⟨.done c, h⟩ => simp
    · simp (discharger := assumption) [ihs]
    · simp

/-- The field supplies termination for this callback. Congruence of bind works for every monad. -/
public theorem agreement.{w,w',x,x'} : @reference.{w,w',x,x'} = @implementation.{w,w',x,x'} := by
  funext m α β iter n monad lift γ Pl wf it init P hp f
  exact agreeOn Pl wf f

/-- The ordinary iterator instance on a mapped state, specialized to a finite carrier. -/
@[expose, instance_reducible] public def finiteMapReference.{w,w',w'',x,x'}
    {α β γ : Type w} {m : Type w → Type w'} {n : Type w → Type w''}
    {o : Type x → Type x'} [Monad n] [Monad o] [Iterator α m β]
    {lift : ⦃δ : Type w⦄ → m δ → n δ} {f : β → PostconditionT n γ}
    [Finite (Types.Map α m n lift f) n] : IteratorLoop (Types.Map α m n lift f) n o :=
  Types.Map.instIteratorLoop

@[expose, instance_reducible] public def finiteMapImplementation.{w,w',w'',x,x'} :
    type_of% @finiteMapReference.{w,w',w'',x,x'} :=
  fun {_ _ _ _ _ _} _ _ _ {_ _} _ => {
    forIn := fun liftStep acc p it init =>
      implementation liftStep acc p IteratorLoop.wellFounded_of_finite it init _ (fun _ h => h) }

public theorem finiteMapAgreement.{w,w',w'',x,x'} :
    @finiteMapReference.{w,w',w'',x,x'} = @finiteMapImplementation.{w,w',w'',x,x'} := by
  unfold finiteMapImplementation
  rw [← agreement]
  rfl

open String.Slice.Pattern

@[expose, instance_reducible] public def forwardSearchReference.{u} {ρ : Type} (pat : ρ)
    {s : String.Slice} [ForwardPattern pat] [Finite (ToForwardSearcher.DefaultForwardSearcher pat s) Id] :
    IteratorLoop (ToForwardSearcher.DefaultForwardSearcher pat s) Id Id.{u} :=
  ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep pat

@[expose, instance_reducible] public def forwardSearchImplementation.{u} :
    type_of% @forwardSearchReference.{u} :=
  fun {_} _ {_} _ _ => {
    forIn := fun liftStep acc p it init =>
      implementation liftStep acc p IteratorLoop.wellFounded_of_finite it init _ (fun _ h => h) }

public theorem forwardSearchAgreement.{u} :
    @forwardSearchReference.{u} = @forwardSearchImplementation.{u} := by
  unfold forwardSearchImplementation
  rw [← agreement]
  rfl

@[expose, instance_reducible] public def backwardSearchReference.{u} {ρ : Type} (pat : ρ)
    {s : String.Slice} [BackwardPattern pat] [Finite (ToBackwardSearcher.DefaultBackwardSearcher pat s) Id] :
    IteratorLoop (ToBackwardSearcher.DefaultBackwardSearcher pat s) Id Id.{u} :=
  ToBackwardSearcher.DefaultBackwardSearcher.instIteratorLoopIdSearchStep pat

@[expose, instance_reducible] public def backwardSearchImplementation.{u} :
    type_of% @backwardSearchReference.{u} :=
  fun {_} _ {_} _ _ => {
    forIn := fun liftStep acc p it init =>
      implementation liftStep acc p IteratorLoop.wellFounded_of_finite it init _ (fun _ h => h) }

public theorem backwardSearchAgreement.{u} :
    @backwardSearchReference.{u} = @backwardSearchImplementation.{u} := by
  unfold backwardSearchImplementation
  rw [← agreement]
  rfl

public def finiteMapOwner := `Init.Data.Iterators.Combinators.Monadic.FilterMap
public def finiteMapHelper := `Std.Iterators.Types.Map._finiteIteratorLoop

public structure Rule where
  owner : Name
  helper : Name
  trigger : Name
  reference : Name
  implementation : Name
  agreement : Name

public def finiteInstances : List Rule := [
  ⟨finiteMapOwner, finiteMapHelper, ``Types.Map.instIteratorLoop, ``finiteMapReference,
    ``finiteMapImplementation, ``finiteMapAgreement⟩,
  ⟨`Init.Data.String.Pattern.Basic, `String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher._finiteIteratorLoop,
    ``ToForwardSearcher.DefaultForwardSearcher.instIteratorLoopIdSearchStep,
    ``forwardSearchReference, ``forwardSearchImplementation, ``forwardSearchAgreement⟩,
  ⟨`Init.Data.String.Pattern.Basic, `String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher._finiteIteratorLoop,
    ``ToBackwardSearcher.DefaultBackwardSearcher.instIteratorLoopIdSearchStep,
    ``backwardSearchReference, ``backwardSearchImplementation, ``backwardSearchAgreement⟩]

public def rules : List Rule := finiteInstances ++ [
  ⟨owner, helper, ``IteratorLoop.defaultImplementation, ``reference, ``implementation, ``agreement⟩,
  ⟨RangeFix.owner, RangeFix.helper, ``Rxc.Iterator.instIteratorLoop.loop, ``RangeFix.reference,
    ``RangeFix.implementation, ``RangeFix.agreement⟩]

/-- The reference environment uses transparent aliases of the pinned operations. -/
public def addReferences (source templates : Environment) : IO Environment := do
  let mut env := source
  for rule in rules do
    unless source.contains rule.trigger do continue
    let some (.defnInfo ref) := templates.find? rule.reference | throw <| IO.userError s!"missing {rule.reference}"
    let decl := Declaration.defnDecl {ref with name := rule.helper, all := [rule.helper]}
    match env.addDeclCore 0 1000 decl none with
    | .ok out => env := out
    | .error e => throw <| IO.userError (← e.toMessageData {} |>.toString)
  return env

end OmegaChecks.InitPort.LawfulLoop
