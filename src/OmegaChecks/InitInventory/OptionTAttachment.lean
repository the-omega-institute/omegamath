module
public import OmegaChecks.InitPort.StrictReplay
import all OmegaChecks.InitInventory.TransformerLaws
public import OmegaChecks.InitInventory.FiniteSequence
import all OmegaChecks.InitInventory.FiniteSequence
import all Init.Data.Option.Attach
import all Init.Control.Option
import all Init.Control.MonadAttach

/-! Constructive cases and reader consequences of the two pinned OptionT attachment laws. -/

public section
namespace OmegaChecks.InitBoundaries.OptionTAttachment
open OmegaChecks.InitBoundaries.TransformerLaws
universe u v

@[instance_reducible] private def reach (σ : Type u) : MonadAttach (fun α : Type u => σ → α) where
  CanReturn x a := ∃ s, x s = a
  attach x s := ⟨x s, s, rfl⟩

private theorem lawfulReach (σ : Type u) :
    letI := reader σ
    letI := reach σ
    LawfulMonadAttach (fun α : Type u => σ → α) := by
  letI := reader σ
  letI := reach σ
  exact {
    map_attach := rfl
    canReturn_map_imp := by
      intro α P x a h
      obtain ⟨s, e⟩ := h
      exact e ▸ (x s).property
  }

/-- Read an optional result, attach its reachability proof, then project the value. -/
def attachResult {σ α : Type u} (x : σ → Option α) : σ → Option α := by
  letI := reader σ
  letI := reach σ
  exact (Subtype.val <$> MonadAttach.attach (m := OptionT (fun γ => σ → γ)) x)

theorem pointwise {σ α : Type u} (x : σ → Option α) (s : σ) : attachResult x s = x s := by
  unfold attachResult
  dsimp [Functor.map, Bind.bind, Pure.pure, OptionT.run, OptionT.bind, OptionT.mk, OptionT.pure,
    MonadAttach.attach, reader, reach]
  split <;> rename_i h <;> exact (congrArg Subtype.val h).symm

/-- Equality of the entire reader after projecting its optional reachable value. -/
def ReaderIdentity : Prop := ∀ {σ α : Type u} (x : σ → Option α), attachResult x = x

/-- The universal weak instance equates complete reader functions for every input. -/
theorem weakReader (rule : type_of% @OptionT.instWeaklyLawfulMonadAttachOfLawfulMonad.{u,u}) :
    ReaderIdentity.{u} := by
  intro σ α x
  letI := reader σ
  letI := readerLaws σ
  letI := reach σ
  letI := lawfulReach σ
  exact (rule (m := fun γ : Type u => σ → γ)).map_attach (x := x)

theorem strongReader (rule : type_of% @OptionT.instLawfulMonadAttachOfLawfulMonad.{u,u}) :
    ReaderIdentity.{u} := by
  intro σ α x
  letI := reader σ
  letI := readerLaws σ
  letI := reach σ
  letI := lawfulReach σ
  exact (rule (m := fun γ : Type u => σ → γ)).toWeaklyLawfulMonadAttach.map_attach (x := x)

theorem weakOfCongruent {m : Type u → Type v} [Monad m] [MonadAttach m] [LawfulMonad m]
    [WeaklyLawfulMonadAttach m] (ext : FiniteSequence.Arrays.BindCongruence m) :
    WeaklyLawfulMonadAttach (OptionT m) := by
  refine ⟨?_⟩
  intro α x
  apply OptionT.ext
  conv => rhs; rw [← WeaklyLawfulMonadAttach.map_attach (x := x.run)]
  simp only [Functor.map, OptionT.bind, OptionT.mk, MonadAttach.attach, map_eq_pure_bind, bind_assoc]
  apply ext
  rintro ⟨_ | a, h⟩ <;> exact pure_bind _ _

theorem runMapOfCongruent {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (ext : FiniteSequence.Arrays.BindCongruence m) {α β : Type u} (f : α → β) (x : OptionT m α) : (f <$> x).run = Option.map f <$> x.run := by
  rw [← bind_pure_comp (Option.map f) x.run]
  apply ext
  intro o
  cases o <;> rfl

theorem strongOfCongruent {m : Type u → Type v} [Monad m] [MonadAttach m] [LawfulMonad m]
    [LawfulMonadAttach m] (ext : FiniteSequence.Arrays.BindCongruence m) :
    LawfulMonadAttach (OptionT m) := by
  refine { toWeaklyLawfulMonadAttach := weakOfCongruent ext, canReturn_map_imp := ?_ }
  intro α P x a h
  change MonadAttach.CanReturn (Subtype.val <$> x : OptionT m α).run (some a) at h
  rw [runMapOfCongruent ext] at h
  let Good (o : Option α) := ∀ a, o = some a → P a
  let certify (o : Option (Subtype P)) : Subtype Good :=
    ⟨o.map Subtype.val, by
      cases o with
      | none => intro _ h; cases h
      | some b => intro _ h; exact Option.some.inj h ▸ b.property⟩
  have mapped : (Subtype.val <$> (certify <$> x.run)) = (Option.map Subtype.val <$> x.run) :=
    (comp_map certify Subtype.val _).symm
  exact LawfulMonadAttach.canReturn_map_imp (P := Good) (mapped.symm ▸ h) a rfl

theorem option : LawfulMonadAttach (OptionT Option) where
  map_attach := by
    intro α x
    rcases x with _ | (_ | a) <;> rfl
  canReturn_map_imp := by
    intro α P x a h
    rcases x with _ | (_ | b)
    · cases h
    · cases h
    · cases h
      exact b.property

theorem except (ε : Type u) : LawfulMonadAttach (OptionT (Except ε)) where
  map_attach := by
    intro α x
    rcases x with _ | (_ | a) <;> rfl
  canReturn_map_imp := by
    intro α P x a h
    rcases x with _ | (_ | b)
    · cases h
    · cases h
    · cases h
      exact b.property

open Lean InitKernelPort OmegaChecks.InitPort in
def replay (source strict : Environment) : IO Unit := do
  let roots := #[``weakReader, ``strongReader, ``pointwise, ``weakOfCongruent, ``runMapOfCongruent,
    ``strongOfCongruent, ``option, ``except]
  let mut env := strict.toKernelEnv
  for root in roots do env ← restoreEvidence source env root
  discard <| replayStrict env (roots.map portName)

end OmegaChecks.InitBoundaries.OptionTAttachment
