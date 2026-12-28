module
public import Init.Control.Lawful.Instances
public import Init.Control.Lawful.MonadLift.Lemmas
public import Init.Data.Iterators.Internal.LawfulMonadLiftFunction
public import Init.Control.Lawful.MonadAttach.Instances
public import Init.Control.Lawful.MonadAttach.Lemmas
public import Init.Control.StateCps
public import Init.Control.ExceptCps

/-! Monad laws for optional values and exceptions, and reduction of state operations. -/

namespace OmegaChecks.InitPort.Alternatives

private theorem seqRightBind : type_of% @_root_.seqRight_eq_bind := by
  intro m α β _ _ x y
  rw [seqRight_eq, seq_eq_bind_map, map_eq_pure_bind, bind_assoc]
  exact congrArg (fun z : m β => x >>= fun _ => z) ((pure_bind _ _).trans (id_map y))

public theorem seqRight_eq_bind : type_of% @_root_.seqRight_eq_bind := @seqRightBind

public theorem monadLift_seqRight : type_of% @_root_.monadLift_seqRight := by
  intros
  rw [seqRightBind, seqRightBind, monadLift_bind]

public theorem Std.Internal.instLawfulMonadLiftFunctionId :
    type_of% @_root_.Std.Internal.instLawfulMonadLiftFunctionId := by
  intro m _
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

public theorem Std.Internal.LawfulMonadLiftFunction.idToMonad :
    type_of% @_root_.Std.Internal.LawfulMonadLiftFunction.idToMonad := by
  intro m _ _
  constructor
  · intro α a
    rfl
  · intro α β x f
    exact (pure_bind (m := m) x.run (fun t => (pure (f t).run : m β))).symm

public theorem Std.Internal.LawfulMonadLiftBindFunction.id :
    type_of% @_root_.Std.Internal.LawfulMonadLiftBindFunction.id := by
  intro m _ _
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

public theorem Std.Internal.instLawfulMonadLiftBindFunctionBindMonadLiftOfLawfulMonadLiftTOfLawfulMonad :
    type_of% @_root_.Std.Internal.instLawfulMonadLiftBindFunctionBindMonadLiftOfLawfulMonadLiftTOfLawfulMonad := by
  intro m _ n _ _ _ _
  constructor
  · intro γ δ f a
    change monadLift (pure a : m γ) >>= f = f a
    rw [monadLift_pure, pure_bind]
  · intro β γ δ f x g
    change monadLift (x >>= g) >>= f = (monadLift x : n β) >>= fun b => (monadLift (g b) : n γ) >>= f
    rw [monadLift_bind, bind_assoc]

public theorem Std.Internal.instLawfulMonadLiftBindFunctionFlipForallBindOfLawfulMonad :
    type_of% @_root_.Std.Internal.instLawfulMonadLiftBindFunctionFlipForallBindOfLawfulMonad := by
  intro m _ _
  exact ⟨fun f a => pure_bind .., fun f x g => bind_assoc ..⟩

public theorem Std.Internal.instLawfulMonadLiftFunctionOfLawfulMonadLiftBindFunctionBindOfLawfulMonad :
    type_of% @_root_.Std.Internal.instLawfulMonadLiftFunctionOfLawfulMonadLiftBindFunctionBindOfLawfulMonad := by
  intro m n _ _ lift _ _
  constructor
  · intro γ a
    exact (bind_pure (x := lift (pure a))).symm.trans
      (_root_.Std.Internal.LawfulMonadLiftBindFunction.liftBind_pure
        (m := m) (n := n) (liftBind := fun _ _ f x => lift x >>= f) pure a)
  · intro α β x g
    have eq := _root_.Std.Internal.LawfulMonadLiftBindFunction.liftBind_bind
      (m := m) (n := n) (liftBind := fun _ _ f x => lift x >>= f) pure x g
    calc
      lift (x >>= g) = lift (x >>= g) >>= pure := (bind_pure _).symm
      _ = lift x >>= (fun b => lift (g b) >>= pure) := eq
      _ = (lift x >>= fun b => lift (g b)) >>= pure := (bind_assoc ..).symm
      _ = lift x >>= fun b => lift (g b) := bind_pure _

public theorem Std.Internal.LawfulMonadLiftFunction.lift_seqRight :
    type_of% @_root_.Std.Internal.LawfulMonadLiftFunction.lift_seqRight := by
  intros
  rw [seqRightBind, seqRightBind]
  exact _root_.Std.Internal.LawfulMonadLiftFunction.lift_bind ..

public theorem instLawfulMonadOption : LawfulMonad Option where
  map_const := rfl
  id_map x := by cases x <;> rfl
  comp_map f g x := by cases x <;> rfl
  pure_seq f x := by cases x <;> rfl
  map_pure f x := rfl
  seq_pure f x := by cases f <;> rfl
  seqLeft_eq x y := by cases x <;> cases y <;> rfl
  seqRight_eq x y := by cases x <;> cases y <;> rfl
  seq_assoc x f g := by cases g <;> cases f <;> cases x <;> rfl
  bind_pure_comp f x := by cases x <;> rfl
  bind_map f x := by cases f <;> cases x <;> rfl
  pure_bind a f := rfl
  bind_assoc x f g := by cases x <;> rfl

public theorem instLawfulMonadExcept : LawfulMonad (Except ε) where
  map_const := rfl
  id_map x := by cases x <;> rfl
  comp_map f g x := by cases x <;> rfl
  pure_seq f x := by cases x <;> rfl
  map_pure f x := rfl
  seq_pure f x := by cases f <;> rfl
  seqLeft_eq x y := by cases x <;> cases y <;> rfl
  seqRight_eq x y := by cases x <;> cases y <;> rfl
  seq_assoc x f g := by cases g <;> cases f <;> cases x <;> rfl
  bind_pure_comp f x := by cases x <;> rfl
  bind_map f x := by cases f <;> cases x <;> rfl
  pure_bind a f := rfl
  bind_assoc x f g := by cases x <;> rfl

public theorem StateT.run_liftWith [Monad m] [LawfulMonad m]
    (f : ({β : Type u} → StateT σ m β → m (stM m (StateT σ m) β)) → m α) (s : σ) :
    StateT.run (liftWith f) s = ((·, s) <$> f fun x => x.run s) := by
  dsimp [liftWith, MonadControl.liftWith, StateT.run, StateT.bind, StateT.get, StateT.lift]
  rw [pure_bind]
  exact bind_pure_comp _ _

public theorem StateT.run_restoreM [Monad m] [LawfulMonad m] (x : stM m (StateT σ m) α) (s : σ) :
    StateT.run (restoreM x) s = pure x := by
  dsimp [restoreM, MonadControl.restoreM, StateT.run, StateT.bind, StateT.lift]
  rw [pure_bind, pure_bind, pure_bind]

public theorem StateCpsT.instLawfulMonad : type_of% @_root_.StateCpsT.instLawfulMonad := by
  intros
  exact {
    map_const := rfl
    id_map := by intros; rfl
    comp_map := by intros; rfl
    pure_seq := by intros; rfl
    map_pure := by intros; rfl
    seq_pure := by intros; rfl
    seqLeft_eq := by intros; rfl
    seqRight_eq := by intros; rfl
    seq_assoc := by intros; rfl
    bind_pure_comp := by intros; rfl
    bind_map := by intros; rfl
    pure_bind := by intros; rfl
    bind_assoc := by intros; rfl
  }

public theorem ExceptCpsT.instLawfulMonad : type_of% @_root_.ExceptCpsT.instLawfulMonad := by
  intros
  exact {
    map_const := rfl
    id_map := by intros; rfl
    comp_map := by intros; rfl
    pure_seq := by intros; rfl
    map_pure := by intros; rfl
    seq_pure := by intros; rfl
    seqLeft_eq := by intros; rfl
    seqRight_eq := by intros; rfl
    seq_assoc := by intros; rfl
    bind_pure_comp := by intros; rfl
    bind_map := by intros; rfl
    pure_bind := by intros; rfl
    bind_assoc := by intros; rfl
  }

public theorem LawfulMonadAttach.canReturn_map_imp' : type_of% @_root_.LawfulMonadAttach.canReturn_map_imp' := by
  intro m α β b _ _ _ _ x f h
  let P (b : β) := ∃ a, MonadAttach.CanReturn x a ∧ f a = b
  let pack (w : Subtype (MonadAttach.CanReturn x)) : Subtype P := ⟨f w.val, w.val, w.property, rfl⟩
  have same : Subtype.val <$> (pack <$> MonadAttach.attach x) = f <$> x := calc
    _ = (Subtype.val ∘ pack) <$> MonadAttach.attach x := (comp_map ..).symm
    _ = f <$> (Subtype.val <$> MonadAttach.attach x) := comp_map Subtype.val f _
    _ = f <$> x := congrArg (f <$> ·) WeaklyLawfulMonadAttach.map_attach
  exact LawfulMonadAttach.canReturn_map_imp (P := P) (same.symm ▸ h)

public theorem instLawfulMonadAttachExcept : type_of% @_root_.instLawfulMonadAttachExcept := by
  intro ε
  refine { toWeaklyLawfulMonadAttach := inferInstance, canReturn_map_imp := ?_ }
  intro α P x a h
  cases x with
  | error e => cases h
  | ok b =>
    cases b with
    | mk v hv =>
      change Except.ok v = Except.ok a at h
      have eq : v = a := congrArg (fun z : Except ε α => match z with
        | .error _ => v
        | .ok w => w) h
      exact eq ▸ hv

public theorem instWeaklyLawfulMonadAttachOfLawfulMonad :
    type_of% @_root_.instWeaklyLawfulMonadAttachOfLawfulMonad := by
  intro m _ _
  letI : MonadAttach m := MonadAttach.trivial
  refine { map_attach := ?_ }
  intro α x
  exact (comp_map ..).symm.trans (id_map x)

end OmegaChecks.InitPort.Alternatives
