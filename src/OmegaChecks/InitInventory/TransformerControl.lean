module
public import Init.Control.Lawful.Instances
import all Init.Control.Option
import all Init.Control.Except
import all Init.Control.State
import all Init.Control.Basic
public import Lean
import all Lean.Util.CollectAxioms

/-! The two control operators for each transformer have the same underlying operation.
The continuation can be replaced by a constant computation to recover the exact
base-monad round trip. State additionally restores the state returned by that computation. -/

public section
namespace OmegaChecks.InitBoundaries.TransformerControl
universe u v

/-- Map a saved value into a transformer and bind its restoration in the base monad. -/
def RoundTrip {m : Type u → Type v} [Monad m] {α β : Type u}
    (save : α → β) (resume : β → m α) : Prop :=
  ∀ x : m α, ((save <$> x) >>= resume) = x

def ExceptRoundTrip : Prop := ∀ {m : Type u → Type v} {ε α : Type u} [Monad m] [LawfulMonad m],
  RoundTrip (m := m) (Except.ok (ε := ε) (α := Except ε α)) (ExceptT.bindCont fun a => ExceptT.mk (pure a))

/-- Use the matcher that the pinned option transformer applies inside bind. -/
def optionCases {m : Type u → Type v} [Monad m] {α β : Type u} (k : α → m (Option β))
    (z : Option α) : m (Option β) :=
  OptionT.bind.match_1 (fun _ => m (Option β)) z k (fun _ => pure none)

def OptionRoundTrip : Prop := ∀ {m : Type u → Type v} {α : Type u} [Monad m] [LawfulMonad m],
  RoundTrip (m := m) (some (α := Option α)) (optionCases pure)

theorem exceptIff : (type_of% @ExceptT.run_controlAt.{u, v}) ↔ ExceptRoundTrip.{u, v} := by
  constructor
  · intro h m ε α _ _ x
    exact h (ε := ε) (α := α) (fun _ => x)
  · intro h m ε α _ _ f
    exact h (f fun x => x.run)

theorem optionIff : (type_of% @OptionT.run_controlAt.{u, v}) ↔ OptionRoundTrip.{u, v} := by
  constructor
  · intro h m α _ _ x
    exact (congrArg (· >>= optionCases pure) (bind_pure_comp some x).symm).trans
      (h (α := α) (fun _ => x))
  · intro h m α _ _ f
    let x := f fun x => x.run
    exact (congrArg (· >>= optionCases pure) (bind_pure_comp some x)).trans (h x)

theorem exceptControl : (type_of% @ExceptT.run_control.{u, v}) ↔ ExceptRoundTrip.{u, v} := exceptIff
theorem optionControl : (type_of% @OptionT.run_control.{u, v}) ↔ OptionRoundTrip.{u, v} := optionIff

theorem exceptLift (h : type_of% @ExceptT.run_bind_lift.{u, v}) : ExceptRoundTrip.{u, v} := by
  intro m ε α _ _ x
  exact (h (ε := ε) x (fun a => ExceptT.mk (pure a))).trans (bind_pure x)

theorem optionLift (h : type_of% @OptionT.run_bind_lift.{u, v}) : OptionRoundTrip.{u, v} := by
  intro m α _ _ x
  exact (congrArg (· >>= optionCases pure) (bind_pure_comp some x).symm).trans <|
    (h x (fun a => OptionT.mk (pure a))).trans (bind_pure x)

/-- Restore the saved result and state starting from the current state. -/
def restore {m : Type u → Type v} [Monad m] {α σ : Type u}
    (q : (α × σ) × σ) : m (α × σ) :=
  (restoreM (m := m) (n := StateT σ m) q.1).run q.2

def StateRoundTrip : Prop := ∀ {m : Type u → Type v} {σ α : Type u} [Monad m] [LawfulMonad m]
    (s : σ), RoundTrip (m := m) (fun p : α × σ => (p, s)) restore

private theorem stateGet {m : Type u → Type v} {σ α : Type u} [Monad m] [LawfulMonad m]
    (f : ({β : Type u} → StateT σ m β → m (β × σ)) → m (α × σ)) (s : σ) :
    (controlAt m f).run s =
      (((fun p => (p, s)) <$> f (fun x => x.run s)) >>= restore) := by
  apply congrArg (· >>= restore)
  exact (pure_bind (s, s) _).trans (bind_pure_comp (fun p => (p, s)) _)

theorem stateIff : (type_of% @StateT.run_controlAt.{u, v}) ↔ StateRoundTrip.{u, v} := by
  constructor
  · intro law m σ α _ _ s x
    exact (stateGet (fun _ => x) s).symm.trans (law (m := m) (σ := σ) (fun _ => x) s)
  · intro h m σ α _ _ f s
    exact (stateGet f s).trans (h s (f fun x => x.run s))

theorem stateControl : (type_of% @StateT.run_control.{u, v}) ↔ StateRoundTrip.{u, v} := stateIff

/-- Pushing a map of the success constructor through bind gives the exception lifting law. -/
theorem exceptLiftFromBindMap (law : type_of% @bind_map_left.{u, v}) : type_of% @ExceptT.run_bind_lift.{u, v} := by
  intro m ε α β _ _ x f
  exact law Except.ok x (ExceptT.bindCont f)

theorem optionLiftFromBindMap (law : type_of% @bind_map_left.{u, v}) : type_of% @OptionT.run_bind_lift.{u, v} := by
  intro m α β _ _ x f
  let k := optionCases f
  exact (congrArg (· >>= k) (bind_pure_comp some x)).trans (law some x k)

theorem stateLiftFromBindMap (law : type_of% @bind_map_left.{u, v}) : type_of% @StateT.run_bind_lift.{u, v} := by
  intro m β α σ _ _ x f s
  let k := fun (q : α × σ) => (f q.1).run q.2
  exact (congrArg (· >>= k) (bind_pure_comp (fun a => (a,s)) x)).trans (law (fun a => (a,s)) x k)

/-- Contract the inner pure bind beneath one pre-existing outer bind. -/
def PureBindUnderBind : Prop := ∀ {m : Type u → Type v} {α β γ : Type u} [Monad m] [LawfulMonad m]
    (f : α → β) (x : m α) (k : β → m γ),
    (x >>= fun a => pure (f a) >>= k) = (x >>= fun a => k (f a))

theorem bindMapIff : (type_of% @bind_map_left.{u, v}) ↔ PureBindUnderBind.{u, v} := by
  constructor
  · intro law m α β γ _ _ f x k
    exact (bind_assoc x (fun a => pure (f a)) k).symm.trans <|
      (congrArg (· >>= k) (bind_pure_comp f x)).trans (law f x k)
  · intro h m α β γ _ _ f x k
    exact (congrArg (· >>= k) (bind_pure_comp f x).symm).trans <|
      (bind_assoc x (fun a => pure (f a)) k).trans (h f x k)
def StateRestoreUnderBind : Prop := ∀ {m : Type u → Type v} {σ α : Type u} [Monad m] [LawfulMonad m]
    (x : m (α × σ)) (s : σ), (x >>= fun p => restore (p, s)) = x

theorem stateRestoreIff (lift : type_of% @StateT.run_bind_lift.{u, v}) :
    StateRoundTrip.{u, v} ↔ StateRestoreUnderBind.{u, v} := by
  constructor
  · intro h m σ α _ _ x s
    have lifted := lift (m := m) (σ := σ) x (fun p => restoreM (m := m) (n := StateT σ m) p) s
    exact lifted.symm.trans <| (congrArg (· >>= restore) (bind_pure_comp (fun p => (p, s)) x)).trans (h s x)
  · intro h m σ α _ _ s x
    have lifted := lift (m := m) (σ := σ) x (fun p => restoreM (m := m) (n := StateT σ m) p) s
    exact (congrArg (· >>= restore) (bind_pure_comp (fun p => (p, s)) x).symm).trans <| lifted.trans (h x s)

open Lean in
run_cmd do
  for n in [``exceptIff, ``optionIff, ``stateIff, ``exceptControl, ``optionControl, ``stateControl,
      ``exceptLift, ``optionLift, ``exceptLiftFromBindMap, ``optionLiftFromBindMap, ``stateLiftFromBindMap,
      ``bindMapIff, ``stateRestoreIff] do
    unless (← collectAxioms n).isEmpty do throwError "transformer control reduction has axioms at {n}"

end OmegaChecks.InitBoundaries.TransformerControl
