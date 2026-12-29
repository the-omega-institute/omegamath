module
public import Init.Control.Lawful.MonadAttach.Instances
public import Init.Data.Option.Attach
public import OmegaChecks.InitInventory.Scan
import all Init.Control.Except
import all Init.Control.MonadAttach
import all OmegaChecks.InitInventory.Scan

/-! Attachment of computations with an exception transformer. -/

public section
namespace OmegaChecks.InitBoundaries.ExceptTAttachment
universe u v
variable {ε : Type u} {m : Type u → Type v} [Monad m] [MonadAttach m] [LawfulMonad m]

local instance baseAttach {δ : Type u} {n : Type u → Type v} [Monad n] [MonadAttach n] :
    MonadAttach (ExceptT δ n) := instMonadAttachExceptTOfMonad.{u,0,v}

omit [MonadAttach m] in
theorem mapRun (congr : Scan.BindCongr m) {α β : Type u} (f : α → β) (x : ExceptT ε m α) :
    (f <$> x).run = Except.map f <$> x.run := by
  rw [← bind_pure_comp (Except.map f) x.run]
  apply congr
  intro r
  cases r <;> rfl

theorem weakOfCongruent [WeaklyLawfulMonadAttach m] (congr : Scan.BindCongr m) :
    WeaklyLawfulMonadAttach (ExceptT ε m : Type u → Type v) := by
  constructor
  intro α x
  change (Subtype.val <$> MonadAttach.attach x : ExceptT ε m α).run = x.run
  rw [mapRun congr]
  change (Except.map Subtype.val <$> (_ <$> MonadAttach.attach x.run)) = x.run
  refine Eq.trans (comp_map (f := m) _ _ _).symm (?_ : _ = x.run)
  refine Eq.trans ?_ (WeaklyLawfulMonadAttach.map_attach (x := x.run))
  refine (bind_pure_comp _ _).symm.trans ((congr _ _ _ ?_).trans (bind_pure_comp _ _))
  rintro ⟨r,h⟩
  cases r <;> rfl

theorem strongOfCongruent [LawfulMonadAttach m] (congr : Scan.BindCongr m) :
    LawfulMonadAttach (ExceptT ε m : Type u → Type v) := by
  refine { toWeaklyLawfulMonadAttach := weakOfCongruent congr, canReturn_map_imp := ?_ }
  intro α P x a h
  change MonadAttach.CanReturn (Subtype.val <$> x : ExceptT ε m α).run (.ok a) at h
  rw [mapRun congr] at h
  let Good (r : Except ε α) := ∀ a, r = .ok a → P a
  let certify (r : Except ε (Subtype P)) : Subtype Good :=
    ⟨r.map Subtype.val, by
      cases r with
      | error => intro _ h; cases h
      | ok b => intro _ h; exact Except.ok.inj h ▸ b.property⟩
  have mapped : Subtype.val <$> (certify <$> x.run) = Except.map Subtype.val <$> x.run :=
    (comp_map certify Subtype.val _).symm
  exact LawfulMonadAttach.canReturn_map_imp (P := Good) (mapped.symm ▸ h) a rfl

theorem option : LawfulMonadAttach (ExceptT ε Option : Type u → Type u) where
  map_attach := by intro α x; rcases x with _ | (_ | a) <;> rfl
  canReturn_map_imp := by
    intro α P x a h
    rcases x with _ | (_ | b)
    · cases h
    · cases h
    · cases h; exact b.property

theorem except {δ : Type u} :
    LawfulMonadAttach (ExceptT ε (Except δ) : Type u → Type u) where
  map_attach := by intro α x; rcases x with _ | (_ | a) <;> rfl
  canReturn_map_imp := by
    intro α P x a h
    rcases x with _ | (_ | b)
    · cases h
    · cases h
    · cases h; exact b.property

open Lean InitKernelPort OmegaChecks.InitPort in
def replay (source strict : Environment) : IO Unit := do
  let roots := #[``mapRun, ``weakOfCongruent, ``strongOfCongruent, ``option, ``except]
  let mut kernel := strict.toKernelEnv
  for name in roots do kernel ← restoreEvidence source kernel name
  discard <| replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.ExceptTAttachment
