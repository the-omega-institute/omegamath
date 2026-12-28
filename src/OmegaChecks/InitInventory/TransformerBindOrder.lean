module
public import Init.Internal.Order.Basic
public import OmegaChecks.InitInventory.TransformerLaws
import all OmegaChecks.InitInventory.TransformerLaws
meta import OmegaChecks.InitInventory.Replay

/-! For the identity monad, monotonicity of transformed bind in its continuation
forces extensionally equal readers or state computations to be equal. The target
orders may be arbitrary. -/

public section

open Lean Lean.Order
namespace OmegaChecks.InitBoundaries.TransformerBindOrder
universe u v w

@[instance_reducible, local instance] private def equalityOrder (α : Type w) : PartialOrder (Id α) :=
  ⟨Eq, rfl, Eq.trans, fun h _ => h⟩

private theorem identityBind : @MonoBind Id _ equalityOrder.{w} where
  bind_mono_left h := congrArg _ h
  bind_mono_right h := h _

/-- A family of orders and the two pinned monotonicity laws for the fixed bind. -/
@[expose] def HasOrderedBind (m : Type w → Type v) [Bind m] : Prop :=
  ∃ orders : ∀ α, PartialOrder (m α), @MonoBind m _ orders

private theorem bindAgree {m : Type w → Type v} [Bind m] (order : HasOrderedBind m)
    {α β : Type w} (x : m α) (f g : α → m β) (same : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := by
  obtain ⟨orders, law⟩ := order
  exact (orders β).rel_antisymm
    (law.bind_mono_right (fun a => @PartialOrder.rel_of_eq _ (orders β) _ _ (same a)))
    (law.bind_mono_right (fun a => @PartialOrder.rel_of_eq _ (orders β) _ _ (same a).symm))

theorem reader (lift : ∀ {m : Type (max 1 u v) → Type (max 1 u v)} {ρ} [Monad m]
    [∀ α, PartialOrder (m α)] [MonoBind m], HasOrderedBind (ReaderT ρ m)) : type_of% @funext.{u,v} := by
  apply funextFromEndomorphisms
  intro T f g h
  exact bindAgree (@lift Id T _ equalityOrder identityBind) (show ReaderT T Id T from id)
    (fun a _ => f a) (fun a _ => g a) (fun a => congrArg (fun (b : T) (_ : T) => b) (h a))

theorem state (lift : ∀ {m : Type (max 1 u v) → Type (max 1 u v)} {ρ} [Monad m]
    [∀ α, PartialOrder (m α)] [MonoBind m], HasOrderedBind (StateT ρ m)) : type_of% @funext.{u,v} := by
  apply funextFromEndomorphisms
  intro T f g h
  let computation : StateT T Id T := fun t => (t, t)
  have agree := bindAgree (@lift Id T _ equalityOrder identityBind) computation
    (fun a s => (f a, s)) (fun a s => (g a, s))
    (fun a => congrArg (fun (b : T) (s : T) => (b, s)) (h a))
  exact congrArg (fun (p : StateT T Id T) t => (p t).1) agree

theorem stateRef (lift : ∀ {m : Type → Type} {ω σ} [Monad m] [∀ α, PartialOrder (m α)] [MonoBind m],
    HasOrderedBind (StateRefT' ω σ m)) : TransformerLaws.RefArrowExt := by
  intro ω σ A f g h
  exact bindAgree (@lift Id ω σ _ equalityOrder identityBind)
    (show StateRefT' ω σ Id (ST.Ref ω σ) from id)
    (fun r _ => f r) (fun r _ => g r) (fun r => congrArg (fun (b : A) (_ : ST.Ref ω σ) => b) (h r))

/-- Monotonicity at any supplied reader order suffices. -/
theorem suppliedReader (order : type_of% @instPartialOrderReaderT.{max 1 u v, max 1 u v})
    (rule : ∀ {m : Type (max 1 u v) → Type (max 1 u v)} {ρ} [Monad m]
      [base : ∀ α, PartialOrder (m α)] [MonoBind m],
      @MonoBind (ReaderT ρ m) _ (fun α => @order m ρ α (base α))) : type_of% @funext.{u,v} :=
  reader (fun {_ _} _ _ _ => ⟨_, rule⟩)

set_option linter.defProp false in
@[expose] def pinnedReader (rule : type_of% @instMonoBindReaderT.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  suppliedReader @instPartialOrderReaderT rule

/-- Monotonicity at any supplied state order suffices. -/
theorem suppliedState (order : type_of% @instPartialOrderStateT.{max 1 u v, max 1 u v})
    (rule : ∀ {m : Type (max 1 u v) → Type (max 1 u v)} {ρ} [Monad m]
      [base : ∀ α, PartialOrder (m α)] [MonoBind m],
      @MonoBind (StateT ρ m) _ (fun α => @order m ρ α base)) : type_of% @funext.{u,v} :=
  state (fun {_ _} _ _ _ => ⟨_, rule⟩)

set_option linter.defProp false in
@[expose] def pinnedState (rule : type_of% @instMonoBindStateT.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  suppliedState @instPartialOrderStateT rule

set_option linter.defProp false in
@[expose] def pinnedStateRef (rule : type_of% @instMonoBindStateRefT') : TransformerLaws.RefArrowExt :=
  stateRef (fun {_ _ _} _ _ _ => ⟨_, rule⟩)

/-- Check the exact instance and its dependent order argument as seen by an ordinary
import. Proof irrelevance can hide the order's antisymmetry proof, so the computational
content is checked separately by replaying the reduction for *any* order. -/
private def checkPinned (visible env : Environment) (original bridge : Name) (levels : List Level) : IO Unit := do
  let some src := visible.find? original | throw (IO.userError s!"missing {original}")
  let some (.defnInfo impl) := env.find? bridge | throw (IO.userError s!"missing {bridge}")
  let .forallE _ input _ _ := impl.type | throw (IO.userError s!"expected an instance premise at {bridge}")
  unless visible.getModuleIdxFor? original == visible.getModuleIdx? `Init.Internal.Order.Basic &&
      Kernel.isDefEqGuarded visible {} input (src.type.instantiateLevelParams src.levelParams levels) do
    throw (IO.userError s!"{bridge} does not accept the public type of {original}")
  let .ok checked := Kernel.check env {} impl.value | throw (IO.userError s!"invalid bridge {bridge}")
  unless Kernel.isDefEqGuarded env {} checked impl.type do throw (IO.userError s!"wrong bridge type at {bridge}")

run_cmd
  let full ← importModules #[{module := `OmegaChecks.InitInventory.TransformerLaws, importAll := true}] {}
  let visible ← importModules #[{module := `Init.Internal.Order.Basic}] {} (level := .exported)
  let env ← getEnv
  for (src, dst) in [(``instMonoBindReaderT, ``pinnedReader), (``instMonoBindStateT, ``pinnedState)] do
    let [u, v] := (env.find? dst).get!.levelParams.map Level.param | throwError "unexpected universes at {dst}"
    let level := mkLevelMax .one (mkLevelMax u v)
    checkPinned visible env src dst [level, level]
  checkPinned visible env ``instMonoBindStateRefT' ``pinnedStateRef []
  discard <| replayBoundaryDependencies full env [``suppliedReader, ``suppliedState, ``stateRef]

end OmegaChecks.InitBoundaries.TransformerBindOrder
