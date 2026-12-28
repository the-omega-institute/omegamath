module
public import Lean
public import OmegaChecks.InitPort.StrictReplay
public import OmegaChecks.InitInventory.Extensionality
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Combinators.Monadic.ULift
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.ULift
import all Init.Data.Iterators.Lemmas.Combinators.FlatMap
import all Init.Data.Iterators.Combinators.FlatMap
import all Init.Data.Iterators.Combinators.FilterMap
import all Init.Data.Iterators.Combinators.Monadic.FlatMap
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap
import all Init.Data.Iterators.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Lemmas.Combinators.FilterMap
import all Init.Data.Iterators.Lemmas.Combinators.FlatMap
import all Init.Data.Iterators.Combinators.FlatMap
import all OmegaChecks.InitPort.Alternatives.IteratorSlice

/-! Monadic mapping and filtering can expose which of two equal continuations is used. -/

public section
open Std Std.Iterators
namespace OmegaChecks.InitBoundaries.IteratorStepLift
universe u v

/-- For a pure source iterator, the map step only needs the map-before-bind law in
the target monad. The outer iterator step is eliminated before using this law. -/
theorem pureMapOfBindMapLeft (fusion : type_of% @bind_map_left.{u,v}) :
    type_of% @Std.Iter.step_mapWithPostcondition.{u,v} := by
  intro α β γ inst it n f mon law
  letI : MonadLift Id n := ⟨pure⟩
  refine (Std.Iter.step_filterMapWithPostcondition (m := Id) (it := it)
    (f := fun b => PostconditionT.map some (f b))).trans ?_
  generalize it.step = s
  cases s using PlausibleIterStep.casesOn <;> try rfl
  simp only [PostconditionT.operation_map, fusion, bind_pure_comp]
  rfl

/-- Attaching the result gives the same sufficient law for an effectful map. -/
theorem pureMapMOfBindMapLeft (fusion : type_of% @bind_map_left.{u,v}) :
    type_of% @Std.Iter.step_mapM.{u,v} := by
  intro α β γ inst it n f mon att law
  exact pureMapOfBindMapLeft fusion (it := it) (f := fun a => PostconditionT.attachLift (f a))

abbrev ContinuationExt := ∀ {A : Type u} {B : Type v} {f g : A → B}, (∀ a, f a = g a) → f = g
/-- A source action respects pointwise equality of the continuations bound to it. -/
abbrev BindCongruentAt {m : Type u → Type v} [Bind m] {A : Type u} (x : m A) :=
  ∀ {B : Type u} {f g : A → m B}, (∀ a, f a = g a) → x >>= f = x >>= g

theorem bindCongruentAtPure {m : Type u → Type v} [Monad m] [LawfulMonad m] {A : Type u} (a : A) :
    BindCongruentAt (pure (f := m) a) := by
  intro B f g h
  exact (pure_bind a f).trans ((h a).trans (pure_bind a g).symm)

/-- A failed option discards its continuation and a successful option calls it once. -/
theorem bindCongruentAtOption {A : Type u} (x : Option A) : BindCongruentAt x := by
  intro B f g agree
  cases x with
  | none => rfl
  | some a => exact agree a

/-- Pointwise equality of continuations is preserved when such actions are sequenced. -/
theorem bindCongruentAtBind {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {A B : Type u} {x : m A} {next : A → m B}
    (source : BindCongruentAt x) (steps : ∀ a, BindCongruentAt (next a)) :
    BindCongruentAt (x >>= next) := by
  intro C f g agree
  rw [bind_assoc, bind_assoc]
  exact source (fun a => steps a agree)

theorem bindCongruentAtExcept {E : Type v} {A : Type u} (x : Except E A) : BindCongruentAt x := by
  intro B f g agree
  cases x with
  | error _ => rfl
  | ok a => exact agree a

theorem bindCongruentAtExceptT {m : Type u → Type v} [Monad m] {E A : Type u}
    (x : ExceptT E m A) (underlying : BindCongruentAt x.run) : BindCongruentAt x := by
  intro B f g agree
  apply underlying
  intro value
  cases value with
  | error _ => rfl
  | ok a => exact agree a

theorem bindCongruentAtOptionT {m : Type u → Type v} [Monad m] {A : Type u}
    (x : OptionT m A) (underlying : BindCongruentAt x.run) : BindCongruentAt x := by
  intro B f g agree
  apply underlying
  intro value
  cases value with
  | none => rfl
  | some a => exact agree a

section

universe w z
variable {α β : Type u} {m : Type u → Type w} {n : Type max u v → Type z}

private theorem rawStepULift {it : IterM (α := α) m β} [Iterator α m β] [Monad n]
    [MonadLiftT m (ULiftT n)]
    (respect : BindCongruentAt ((monadLift it.step : ULiftT n _).run)) :
    type_of% (IterM.step_uLift (n := n) (it := it)) := by
  apply respect
  intro step
  dsimp only
  split <;> rename_i h
  all_goals
    apply congrArg pure
    apply congrArg Shrink.deflate
    apply Subtype.ext
    exact congrArg (fun s => Types.ULiftIterator.Monadic.modifyStep s.val) h

private theorem rawStepULiftOption {it : IterM (α := α) m β} [Iterator α m β]
    [MonadLiftT m (ULiftT.{v} Option)] : type_of% (IterM.step_uLift (n := Option) (it := it)) :=
  rawStepULift (n := Option) (it := it) (bindCongruentAtOption _)

end

private theorem rawStepFilterMap {α β γ : Type u} {m : Type u → Type v}
    [Iterator α m β] {it : IterM (α := α) m β} [Monad m] [LawfulMonad m] {f : β → Option γ}
    (atStep : BindCongruentAt it.step) : type_of% (Std.IterM.step_filterMap (it := it) (f := f)) := by
  apply atStep
  intro step
  dsimp only [IterM.filterMap, IterM.filterMapWithPostcondition, IterM.InternalCombinators.filterMap,
    IterM.map, IterM.mapWithPostcondition, IterM.InternalCombinators.map,
    Types.FilterMap.instIterator, Types.Map.instIterator, Types.Map.instIterator._aux_3]
  generalize step.inflate = q
  cases q using PlausibleIterStep.casesOn
  · simp only [PostconditionT.operation_pure, PlausibleIterStep.skip, PlausibleIterStep.yield, pure_bind]
    split <;> rename_i hx
    all_goals split <;> rename_i hy
    all_goals cases (congrArg Subtype.val hx).symm.trans hy <;> rfl
  · rfl
  · rfl

private theorem rawStepMap {α β γ : Type u} {m : Type u → Type v}
    [Iterator α m β] {it : IterM (α := α) m β} [Monad m] [LawfulMonad m] {f : β → γ}
    (atStep : BindCongruentAt it.step) : type_of% (Std.IterM.step_map (it := it) (f := f)) := by
  apply atStep
  intro step
  dsimp only [IterM.filterMap, IterM.filterMapWithPostcondition, IterM.InternalCombinators.filterMap,
    IterM.map, IterM.mapWithPostcondition, IterM.InternalCombinators.map,
    Types.FilterMap.instIterator, Types.Map.instIterator, Types.Map.instIterator._aux_3]
  generalize step.inflate = q
  cases q using PlausibleIterStep.casesOn
  · simp only [PostconditionT.map, PostconditionT.operation_pure, map_pure, pure_bind]
    rfl
  · rfl
  · rfl

private theorem rawStepFilter {α β : Type u} {m : Type u → Type v}
    [Iterator α m β] {it : IterM (α := α) m β} [Monad m] [LawfulMonad m] {f : β → Bool}
    (atStep : BindCongruentAt it.step) : type_of% (Std.IterM.step_filter (it := it) (f := f)) := by
  refine (rawStepFilterMap (it := it)
    (f := fun b => if f b then some b else none) atStep).trans ?_
  apply atStep
  intro step
  generalize step.inflate = q
  cases q using PlausibleIterStep.casesOn
  case yield next out h =>
    dsimp only
    by_cases hb : f out = true
    · rw [dite_eq_left hb]
      have select : (if f out then some out else none) = some out := ite_eq_left hb
      split <;> rename_i hx <;> cases select.symm.trans hx <;> rfl
    · rw [dite_eq_right hb]
      have select : (if f out then some out else none) = none := ite_eq_right hb
      split <;> rename_i hx <;> cases select.symm.trans hx <;> rfl
  all_goals rfl

theorem stepFilterMapOfExt (ext : ContinuationExt.{u,v}) : type_of% @Std.IterM.step_filterMap.{u,v} := by
  intros
  apply rawStepFilterMap
  intro B f g h
  exact congrArg (fun k => _ >>= k) (ext h)

theorem stepMapOfExt (ext : ContinuationExt.{u,v}) : type_of% @Std.IterM.step_map.{u,v} := by
  intros
  apply rawStepMap
  intro B f g h
  exact congrArg (fun k => _ >>= k) (ext h)

theorem stepFilterOfExt (ext : ContinuationExt.{u,v}) : type_of% @Std.IterM.step_filter.{u,v} := by
  intros
  apply rawStepFilter
  intro B f g h
  exact congrArg (fun k => _ >>= k) (ext h)

/-- Both pinned equations require the same step on an empty inner iterator. -/
theorem pureFlatMapIff :
    (type_of% @Std.Iter.step_flatMapAfterM.{u,v}) ↔ (type_of% @Std.Iter.step_flatMapM.{u,v}) := by
  constructor
  · intro law α β α₂ γ m _ _ _ _ _ _ f it
    exact law (it₁ := it) (it₂ := none) (f := f)
  · intro law α β α₂ γ m _ _ _ _ _ _ f it inner
    cases inner with
    | none => exact law (it₁ := it) (f := f)
    | some it₂ => rfl

/-- The callback at a yielded output contributes the only action whose continuations change. -/
theorem pureFlatMapAfterOfBindCongruentAt {α β α₂ γ : Type u} {m : Type u → Type v}
    [Monad m] [MonadAttach m] [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    [Iterator α Id β] [Iterator α₂ m γ] {f : β → m (IterM (α := α₂) m γ)}
    {it₁ : Iter (α := α) β} {it₂ : Option (IterM (α := α₂) m γ)}
    (respect : ∀ b, BindCongruentAt (MonadAttach.attach (f b))) :
    type_of% (Std.Iter.step_flatMapAfterM (it₁ := it₁) (it₂ := it₂) (f := f)) := by
  cases it₂ with
  | some it₂ => rfl
  | none =>
    unfold Iter.flatMapAfterM IterM.flatMapAfterM IterM.step
    dsimp only [IterM.flattenAfter, Iterator.step, Types.Flatten.instIterator, IterM.step, IterM.mapM,
      IterM.mapWithPostcondition, Iter.mapWithPostcondition, Types.Map.instIterator,
      Types.Map.instIterator._aux_3, Types.FilterMap.instIterator, Iter.toIterM,
      IterM.InternalCombinators.map, IterM.InternalCombinators.filterMap, monadLift, liftM]
    dsimp only [Iter.step, IterM.step, Iter.toIterM]
    generalize (Iterator.step (m := Id) (α := α) {internalState := it₁.internalState}).run = step
    cases hs : step.inflate using PlausibleIterStep.casesOn
    all_goals erw [LawfulMonad.pure_bind]
    all_goals erw [hs]
    all_goals dsimp only [PostconditionT.operation_pure, PostconditionT.operation_map,
      IterM.Step.toPure, IterStep.mapIterator, PlausibleIterStep.skip, PlausibleIterStep.yield,
      PlausibleIterStep.done, PostconditionT.attachLift]
    all_goals repeat (first
      | erw [PostconditionT.operation_map]
      | erw [PostconditionT.operation_pure]
      | erw [LawfulMonad.pure_bind]
      | erw [LawfulApplicative.map_pure]
      | erw [Shrink.inflate_deflate]
      ) <;> try dsimp only
    all_goals try rfl
    erw [← LawfulMonad.bind_pure_comp, bind_assoc, bind_assoc]
    apply respect
    intro a
    repeat first | erw [pure_bind] | erw [Shrink.inflate_deflate]
    rfl

/-- Failure drops the next step, and success calls it with the attached value. -/
theorem pureFlatMapAfterOption {α β α₂ γ : Type u} [Iterator α Id β] [Iterator α₂ Option γ]
    {f : β → Option (IterM (α := α₂) Option γ)} {it₁ : Iter (α := α) β} {it₂} :
    type_of% (Std.Iter.step_flatMapAfterM (it₁ := it₁) (it₂ := it₂) (f := f)) :=
  pureFlatMapAfterOfBindCongruentAt fun _ => bindCongruentAtOption _

theorem pureFlatMapExcept {ε α β α₂ γ : Type u} [Iterator α Id β] [Iterator α₂ (Except ε) γ]
    {f : β → Except ε (IterM (α := α₂) (Except ε) γ)} {it : Iter (α := α) β} :
    type_of% (Std.Iter.step_flatMapM (it₁ := it) (f := f)) :=
  pureFlatMapAfterOfBindCongruentAt (it₂ := none) (f := f) fun _ => bindCongruentAtExcept _

private theorem cancelFamilyCasts (s : {q : Type u → Type u // q = id}) :
    (fun (A : Type u) (a : A) =>
      cast (congrFun s.property A) (cast ((congrFun s.property A).symm) a)) =
      (fun (A : Type u) (a : A) => a) := by
  rcases s with ⟨q, h⟩
  cases h
  rfl

private theorem allCancel : (fun (A : Type u) (a : A) => Shrink.inflate (Shrink.deflate a)) =
    (fun (A : Type u) (a : A) => a) :=
  cancelFamilyCasts (Std.Internal.idOpaque (α := Type u))

/- Use congruence for the entire cancellation function so it can also be rewritten under a binder. -/
open Lean Meta Elab Term in
scoped elab "cancelShrinks% " h:term : term => do
  let proof ← elabTerm h none
  let type ← inferType proof
  let some sub := type.find? (fun x => x.getAppFn.isConstOf ``Shrink.inflate &&
    x.getAppArgs.back?.any (fun (y : Expr) => y.getAppFn.isConstOf ``Shrink.deflate)) | throwError "no casts"
  let .const _ us := sub.getAppFn | throwError "unexpected cast"
  let eq := Lean.mkConst ``allCancel us
  let some (_, lhs, _) := (← inferType eq).eq? | throwError "no cancellation"
  withLocalDeclD `normalize (← inferType lhs) fun nf => do
    let body := type.replace fun x => do
      guard (x.getAppFn.isConstOf ``Shrink.inflate)
      let #[ty, wrapped] := x.getAppArgs | none
      guard (wrapped.getAppFn.isConstOf ``Shrink.deflate)
      let #[_, value] := wrapped.getAppArgs | none
      return mkApp2 nf ty value
    let ctx ← mkLambdaFVars #[nf] body
    let rewrite ← mkAppM ``congrArg #[ctx, eq]
    mkAppM ``Eq.mp #[rewrite, proof]

@[instance_reducible] private def reading (T : Type u) : Iterator (ULift.{u} Unit) (ReaderM T) T where
  IsPlausibleStep _ _ := True
  step it t := .deflate ⟨.yield it t, trivial⟩

/-- Two provably equal continuations can return an observation immediately, at any result type. -/
private abbrev Branch (T A : Type u) := T → (A → T) → T
private abbrev PairedBranch (T A : Type u) := {p : Branch T A × Branch T A // p.1 = p.2}
private def twin {T A : Type u} (r : Branch T A) : PairedBranch T A := ⟨(r, r), rfl⟩

private theorem twinExists {T A : Type u} (p : PairedBranch T A) : ∃ r, p = twin r := by
  rcases p with ⟨⟨r, s⟩, h⟩
  cases h
  exact ⟨r, rfl⟩

@[instance_reducible] private def branchMonad (T : Type u) : Monad (PairedBranch T) where
  pure a := twin fun _ k => k a
  bind p g := ⟨(fun t k => p.val.1 t (fun a => (g a).val.2 t k),
    fun t k => p.val.2 t (fun a => (g a).val.2 t k)),
    congrArg (fun r t k => r t (fun a => (g a).val.2 t k)) p.property⟩
  map f p := twin fun t k => p.val.1 t (fun a => k (f a))

private theorem branchLawful (T : Type u) : letI := branchMonad T; LawfulMonad (PairedBranch T) := by
  letI := branchMonad T
  exact {
    map_const := rfl
    id_map := by intro _ x; obtain ⟨_, rfl⟩ := twinExists x; rfl
    comp_map := by intros; rfl
    pure_seq := by intros; rfl
    map_pure := by intros; rfl
    seq_pure := by intro _ _ x _; obtain ⟨_, rfl⟩ := twinExists x; rfl
    seqLeft_eq := by
      intro _ _ x y; obtain ⟨_, rfl⟩ := twinExists x; obtain ⟨_, rfl⟩ := twinExists y; rfl
    seqRight_eq := by
      intro _ _ x y; obtain ⟨_, rfl⟩ := twinExists x; obtain ⟨_, rfl⟩ := twinExists y; rfl
    seq_assoc := by
      intro _ _ _ x g h
      obtain ⟨_, rfl⟩ := twinExists x
      obtain ⟨_, rfl⟩ := twinExists g
      obtain ⟨_, rfl⟩ := twinExists h
      rfl
    bind_pure_comp := by intro _ _ _ x; obtain ⟨_, rfl⟩ := twinExists x; rfl
    bind_map := by intro _ _ _ x; obtain ⟨_, rfl⟩ := twinExists x; rfl
    pure_bind := by
      intro A B a k
      change twin (k a).val.2 = k a
      obtain ⟨r, hr⟩ := twinExists (k a)
      rw [hr]
      rfl
    bind_assoc := by intros; rfl
  }

@[instance_reducible] private def branchAttachment (T : Type u) : MonadAttach (PairedBranch T) where
  CanReturn _ _ := True
  attach {A} p := ⟨(fun t k => p.val.1 t (fun a => k ⟨a, trivial⟩),
    fun t k => p.val.2 t (fun a => k ⟨a, trivial⟩)),
    congrArg (fun (r : Branch T A) t (k : {_a : A // True} → T) => r t (fun a => k ⟨a, trivial⟩)) p.property⟩

/-- An aborted mapping can report an arbitrary value even when its declared return type is Boolean. -/
private theorem fromStep (rule : (type_of% @Std.IterM.step_mapWithPostcondition.{u,u,u}) ∨
    (type_of% @Std.IterM.step_mapM.{u,u,u}) ∨ (type_of% @Std.IterM.step_filterWithPostcondition.{u,u,u}) ∨
    (type_of% @Std.IterM.step_filterM.{u,u,u}))
    {T : Type u} {f g : T → T} (agree : ∀ t, f t = g t) : f = g := by
  letI := reading T
  letI := branchMonad T
  letI := branchLawful T
  letI := branchAttachment T
  letI : MonadLiftT (ReaderM T) (PairedBranch T) := ⟨fun r => twin (fun t k => k (r t))⟩
  let it : IterM (α := ULift.{u} Unit) (ReaderM T) T := ⟨⟨()⟩⟩
  let action (A : Type u) (t : T) : PairedBranch T A :=
    ⟨(fun _ _ => f t, fun _ _ => g t), congrArg (fun y (_ : T) (_ : A → T) => y) (agree t)⟩
  rcases rule with law | law | law | law
  all_goals
    first
    | have eq := law (it := it) (f := fun t => PostconditionT.attachLift (action T t))
    | have eq := law (it := it) (f := action T)
    | have eq := law (it := it) (f := fun t => PostconditionT.attachLift (action (ULift.{u} Bool) t))
    | have eq := law (it := it) (f := action (ULift.{u} Bool))
    have out := congrArg (fun s : PairedBranch T _ => fun t => s.val.2 t (fun _ => t)) eq
    dsimp +zetaDelta [IterM.step, IterM.mapM, IterM.mapWithPostcondition, IterM.filterM,
      IterM.filterWithPostcondition, Types.Map.instIterator._aux_3, Types.Map.instIterator,
      Types.FilterMap.instIterator, Iterator.step, it, reading, monadLift, liftM, PostconditionT.map,
      twin, branchAttachment, action, PostconditionT.attachLift, MonadAttach.attach, Functor.map,
      Bind.bind, Pure.pure, branchMonad, bind, pure, IterM.InternalCombinators.map,
      IterM.InternalCombinators.filterMap, IterM.filterMapWithPostcondition] at out
    exact cancelShrinks% out

@[instance_reducible] private def branchReading (T : Type u) :
    Iterator (ULift.{u} Unit) (PairedBranch T) T where
  IsPlausibleStep _ _ := True
  step it := twin fun t k => k (.deflate ⟨.yield it t, trivial⟩)

private theorem branchWeakAttachment (T : Type u) : letI := branchMonad T
    letI := branchAttachment T
    WeaklyLawfulMonadAttach (PairedBranch T) := by
  letI := branchMonad T
  letI := branchAttachment T
  exact ⟨by intro A x; obtain ⟨_, rfl⟩ := twinExists x; rfl⟩

/-- The outer iterator supplies the observation to the effectful callback. Flattening its
result selects the first continuation when mapping and the second when binding directly. -/
private theorem fromFlatMap (law : type_of% @Std.IterM.step_flatMapM.{u,u})
    {T : Type u} {f g : T → T} (agree : ∀ t, f t = g t) : f = g := by
  letI := branchMonad T
  letI := branchLawful T
  letI := branchAttachment T
  letI := branchWeakAttachment T
  letI := branchReading T
  let it : IterM (α := ULift.{u} Unit) (PairedBranch T) T := ⟨⟨()⟩⟩
  let Inner := IterM (α := ULift.{u} Unit) (PairedBranch T) T
  let action (t : T) : PairedBranch T Inner :=
    ⟨(fun _ _ => f t, fun _ _ => g t), congrArg (fun y (_ : T) (_ : Inner → T) => y) (agree t)⟩
  have eq := law (it₁ := it) (f := action)
  have out := congrArg (fun s : PairedBranch T _ => fun t => s.val.2 t (fun _ => t)) eq
  dsimp +zetaDelta [IterM.step, IterM.flatMapM, IterM.flatMapAfterM, IterM.flattenAfter,
    Types.Flatten.instIterator, IterM.mapM, IterM.mapWithPostcondition,
    Types.Map.instIterator._aux_3, Types.Map.instIterator, Types.FilterMap.instIterator, Iterator.step,
    it, branchReading, monadLift, liftM, PostconditionT.map, twin, branchAttachment,
    action, PostconditionT.attachLift, MonadAttach.attach, Functor.map, Bind.bind,
    Pure.pure, branchMonad, bind, pure, IterM.InternalCombinators.map] at out
  exact cancelShrinks% out

private theorem rawFlatMapM (law : type_of% @Std.IterM.step_flatMapM.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromFlatMap law)

private theorem rawFlatMapAfterM (law : type_of% @Std.IterM.step_flatMapAfterM.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := rawFlatMapM (fun {_ _ _ _ _} [_] [_] [_] [_] [_] [_] {f it} =>
      law (it₁ := it) (f := f) (it₂ := none))

private theorem rawMap (law : type_of% @Std.IterM.step_mapWithPostcondition.{max 1 u v,max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromStep (Or.inl law))

private theorem rawMapM (law : type_of% @Std.IterM.step_mapM.{max 1 u v,max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromStep (Or.inr (Or.inl law)))

private theorem rawFilter (law : type_of% @Std.IterM.step_filterWithPostcondition.{max 1 u v,max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromStep (Or.inr (Or.inr (Or.inl law))))

private theorem rawFilterM (law : type_of% @Std.IterM.step_filterM.{max 1 u v,max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromStep (Or.inr (Or.inr (Or.inr law))))

private theorem toPureStep : type_of% @Std.IterM.Step.toPure._proof_1.{u} := by
  rintro α β inst it ⟨s, h⟩
  cases s <;> exact h

/-- An initial pure flatMap step determines the equation at every optional inner iterator. -/
public theorem pureFlatMapAfterIffInitial :
    (type_of% @Iter.step_flatMapAfterM.{u,v}) ↔ (type_of% @Iter.step_flatMapM.{u,v}) := by
  constructor
  · intro after α β α₂ γ m mon att law weak outer inner f it
    exact after (f := f) (it₁ := it) (it₂ := none)
  · intro initial α β α₂ γ m mon att law weak outer inner f it current
    cases current with
    | none => exact initial (f := f) (it₁ := it)
    | some _ => rfl

/-- These transports use the equality stored in the pinned shrinking representation. -/
private def pack {A : Type u} (a : A) : Shrink A :=
  cast (congrFun (Std.Internal.idOpaque (α := Type u)).property.symm A) a
private def unpack {A : Type u} (a : Shrink A) : A :=
  cast (congrFun (Std.Internal.idOpaque (α := Type u)).property A) a

private theorem filterYield : type_of% @Std.IterM.step_filter._proof_1.{u,v} :=
  fun {_ _} [_] {_} _ h => ite_eq_left h
private theorem filterSkip : type_of% @Std.IterM.step_filter._proof_2.{u,v} :=
  fun {_ _} [_] {_} _ h => ite_eq_right h

/- Expand the pinned step bodies and replace their simplifier-generated transport proofs.
The resulting interface and proof are checked for definitional equality in the source kernel. -/
open Lean Meta Elab Term in
local elab "cleanStep% " h:term : term => withExporting (isExporting := false) do
  let exp ← instantiateMVars (← elabTerm h none)
  let expr ← deltaExpand exp (fun n =>
    [``pureFlatMapAfterIffInitial, ``rawMapM, ``rawMap, ``rawFilter, ``rawFilterM, ``rawFlatMapM, ``rawFlatMapAfterM].contains n ||
    [``rawStepFilterMap, ``rawStepMap, ``rawStepFilter, ``rawStepULift, ``rawStepULiftOption].any (·.isPrefixOf n) ||
    ([``Std.IterM.step_filter, ``Std.IterM.step_filterMap, ``Std.IterM.step_map].any (·.isPrefixOf n) &&
      n != ``Std.IterM.step_filter._proof_1 && n != ``Std.IterM.step_filter._proof_2) ||
    (``Std.IterM.step_uLift).isPrefixOf n || (``Std.Iterators.Types.ULiftIterator.instIterator).isPrefixOf n ||
    (``fromStep).isPrefixOf n || (``fromFlatMap).isPrefixOf n || n == ``branchReading ||
    (``Std.Iter.step_flatMapM).isPrefixOf n || (``Std.Iter.step_flatMapAfterM).isPrefixOf n ||
    (``Std.Iter.flatMapM).isPrefixOf n || (``Std.Iter.flatMapAfterM).isPrefixOf n ||
    (``Std.IterM.step_flatMapM).isPrefixOf n || (``Std.IterM.step_flatMapAfterM).isPrefixOf n ||
    (``Std.Iterators.Types.Flatten.instIterator).isPrefixOf n ||
    n == ``Std.Iter.step ||
    ((``Std.Iterators.Types.Flatten.IsPlausibleStep).isPrefixOf n &&
      n != ``Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM_pure) ||
    n == ``Std.IterM.flatMapM || n == ``Std.IterM.flatMapAfterM ||
    (``Std.IterM.step_filterWithPostcondition).isPrefixOf n ||
    (``Std.Iterators.Types.FilterMap.instIterator).isPrefixOf n ||
    n == ``allCancel || n == ``reading || (``Std.Iterators.Types.Map.instIterator).isPrefixOf n) true
  let yieldProof := ``OmegaChecks.InitPort.Alternatives.Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM_pure
  let withYield := expr.replace fun
    | .const n us => if n == ``Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM_pure then
        some (Lean.mkConst yieldProof us) else none
    | _ => none
  let expr ← deltaExpand withYield (fun n => n == yieldProof || n == ``Std.IterM.Step.toPure ||
    (``Std.Iterators.Types.Map.instIterator).isPrefixOf n || (``Std.Iterators.Types.FilterMap.instIterator).isPrefixOf n ||
    (``Std.Iterators.Types.Flatten.IsPlausibleStep.outerYield_flatMapM).isPrefixOf n) true
  let clean := expr.replace fun
    | .const n us =>
      if n == ``Std.IterM.Step.toPure._proof_1 then some (Lean.mkConst ``toPureStep us)
      else if n == ``Shrink.inflate then some (Lean.mkConst ``unpack us)
      else if n == ``Shrink.deflate then some (Lean.mkConst ``pack us)
      else if n == ``Std.IterM.step_filter._proof_1 then some (Lean.mkConst ``filterYield us)
      else if n == ``Std.IterM.step_filter._proof_2 then some (Lean.mkConst ``filterSkip us)
      else none
    | _ => none
  let env ← getEnv
  unless Kernel.isDefEqGuarded env {} exp clean do throwError "rewritten expression differs from its source"
  return clean

/-- The general `Std.IterM.step_uLift` remains open for arbitrary target monads. Pointwise
congruence for the single lifted source action suffices for its pinned step equation. -/
public theorem stepULiftOfBindCongruentAt.{u',v',w',z'} :
    cleanStep% (type_of% (private_decl% @rawStepULift.{u',v',w',z'})) :=
  @(cleanStep% (private_decl% @rawStepULift.{u',v',w',z'}))

/-- With an optional target action, failure drops the continuation and success supplies one step to it. -/
public theorem stepULiftOption.{u',v',w'} :
    cleanStep% (type_of% (private_decl% @rawStepULiftOption.{u',v',w'})) :=
  @(cleanStep% (private_decl% @rawStepULiftOption.{u',v',w'}))

public theorem stepFilterMapOfBindCongruentAt.{u',v'} : cleanStep% (type_of% (private_decl% @rawStepFilterMap.{u',v'})) :=
  @(cleanStep% (private_decl% @rawStepFilterMap.{u',v'}))

public theorem stepMapOfBindCongruentAt.{u',v'} : cleanStep% (type_of% (private_decl% @rawStepMap.{u',v'})) :=
  @(cleanStep% (private_decl% @rawStepMap.{u',v'}))

public theorem stepFilterOfBindCongruentAt.{u',v'} : cleanStep% (type_of% (private_decl% @rawStepFilter.{u',v'})) :=
  @(cleanStep% (private_decl% @rawStepFilter.{u',v'}))

/-- Zero-axiom replay of the equivalence at the complete pinned types. -/
public theorem pureFlatMapAfterIffInitialReplay.{u',v'} :
    cleanStep% (type_of% (@pureFlatMapAfterIffInitial.{u',v'})) :=
  cleanStep% (@pureFlatMapAfterIffInitial.{u',v'})

public theorem funextOfFlatMapM.{u',v'} : cleanStep% (type_of% (private_decl% @rawFlatMapM.{u',v'})) :=
  cleanStep% (private_decl% @rawFlatMapM.{u',v'})

public theorem funextOfFlatMapAfterM.{u',v'} : cleanStep% (type_of% (private_decl% @rawFlatMapAfterM.{u',v'})) :=
  cleanStep% (private_decl% @rawFlatMapAfterM.{u',v'})

public theorem funextOfMap.{u',v'} : cleanStep% (type_of% (private_decl% @rawMap.{u',v'})) :=
  cleanStep% (private_decl% @rawMap.{u',v'})

public theorem funextOfMapM.{u',v'} : cleanStep% (type_of% (private_decl% @rawMapM.{u',v'})) :=
  cleanStep% (private_decl% @rawMapM.{u',v'})

public theorem funextOfFilter.{u',v'} : cleanStep% (type_of% (private_decl% @rawFilter.{u',v'})) :=
  cleanStep% (private_decl% @rawFilter.{u',v'})

public theorem funextOfFilterM.{u',v'} : cleanStep% (type_of% (private_decl% @rawFilterM.{u',v'})) :=
  cleanStep% (private_decl% @rawFilterM.{u',v'})


open Lean in
run_cmd
  let env ← getEnv
  for rule in [``bindCongruentAtPure, ``bindCongruentAtOption, ``bindCongruentAtExcept,
      ``bindCongruentAtBind, ``bindCongruentAtOptionT, ``bindCongruentAtExceptT] do
    unless (← collectAxioms rule).isEmpty do throwError "unexpected axiom in {rule}"
  for (raw, witness) in [(``rawStepULift, ``stepULiftOfBindCongruentAt),
      (``rawStepULiftOption, ``stepULiftOption),
      (``rawStepFilterMap, ``stepFilterMapOfBindCongruentAt),
      (``rawStepMap, ``stepMapOfBindCongruentAt), (``rawStepFilter, ``stepFilterOfBindCongruentAt),
      (``pureFlatMapAfterIffInitial, ``pureFlatMapAfterIffInitialReplay), (``rawFlatMapM, ``funextOfFlatMapM),
      (``rawFlatMapAfterM, ``funextOfFlatMapAfterM), (``rawMap, ``funextOfMap), (``rawMapM, ``funextOfMapM),
      (``rawFilter, ``funextOfFilter), (``rawFilterM, ``funextOfFilterM)] do
    let before ← getConstInfo raw
    let after ← getConstInfo witness
    let levels := before.levelParams.map Level.param
    unless Kernel.isDefEqGuarded env {} before.type (after.type.instantiateLevelParams after.levelParams levels) &&
        (← collectAxioms witness).isEmpty do
      throwError "invalid iterator step witness {witness} with axioms {← collectAxioms witness}"

open Lean InitKernelPort OmegaChecks.InitPort in
public def replayPureFlatMap (source strict : Environment) : IO Unit := do
  let mut env := strict.toKernelEnv
  let roots := #[``pureFlatMapIff, ``pureFlatMapAfterOfBindCongruentAt, ``pureFlatMapAfterOption, ``pureFlatMapExcept]
  for root in roots do env ← restoreEvidence source env root
  discard <| replayStrict env (roots.map portName)

end OmegaChecks.InitBoundaries.IteratorStepLift
