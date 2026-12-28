module
public import Init.Control.Lawful.MonadAttach.Instances
public import OmegaChecks.InitPort.StrictReplay
import all Init.Control.EState

/-! Return witnesses and attachment of an exception-state computation at its input state. -/

public section
namespace OmegaChecks.InitBoundaries.EStateAttachment
universe u
variable {ε σ α : Type u}

/-- Attachment preserves both successful and exceptional outcomes, including the final state. -/
theorem projectAt (x : EStateM ε σ α) (s : σ) :
    (Subtype.val <$> MonadAttach.attach x : EStateM ε σ α) s = x s := by
  change EStateM.map Subtype.val (MonadAttach.attach x) s = x s
  simp only [EStateM.map, MonadAttach.attach]
  split
  · next a s' h =>
    split at h
    · next a₀ s₀ hx => injection h with ha hs; subst hs; cases ha; exact hx.symm
    · cases h
  · next e s' h =>
    split at h
    · cases h
    · next e₀ s₀ hx => injection h with he hs; subst he; subst hs; exact hx.symm

/-- For a runner with a known tag the whole-function equation computes directly. -/
theorem projectOk (value : σ → α) (next : σ → σ) :
    let x : EStateM ε σ α := fun s => .ok (value s) (next s)
    (Subtype.val <$> MonadAttach.attach x) = x := rfl

theorem projectError (error : σ → ε) (next : σ → σ) :
    let x : EStateM ε σ α := fun s => .error (error s) (next s)
    (Subtype.val <$> MonadAttach.attach x) = x := rfl

/-- A projected return has a witness in the original subtype computation at the same two states. -/
theorem returnValue {P : α → Prop} (x : EStateM ε σ (Subtype P)) (s t : σ) (a : α) :
    (Subtype.val <$> x : EStateM ε σ α) s = .ok a t ↔
      ∃ b : Subtype P, b.val = a ∧ x s = .ok b t := by
  constructor
  · intro h
    change EStateM.map Subtype.val x s = .ok a t at h
    unfold EStateM.map at h
    split at h
    · next b s' hx =>
      injection h with hv hs
      exact ⟨b, hv, hs ▸ hx⟩
    · cases h
  · rintro ⟨b, rfl, hx⟩
    change EStateM.map Subtype.val x s = .ok b.val t
    unfold EStateM.map
    rw [hx]

theorem strongOfWeak (law : WeaklyLawfulMonadAttach (EStateM ε σ)) : LawfulMonadAttach (EStateM ε σ) := by
  refine { toWeaklyLawfulMonadAttach := law, canReturn_map_imp := ?_ }
  rintro α P x a ⟨s,t,h⟩
  obtain ⟨b,rfl,_⟩ := (returnValue x s t a).mp h
  exact b.property

/-- The extra field of the pinned strong attachment instance is constructive at all universes. -/
theorem strongIffWeak : (type_of% @instLawfulMonadAttachEStateM.{u}) ↔
    (type_of% @instWeaklyLawfulMonadAttachEStateM.{u}) :=
  ⟨fun h {_ _} => h.toWeaklyLawfulMonadAttach, fun h {_ _} => strongOfWeak h⟩

open Lean InitKernelPort OmegaChecks.InitPort in
def replay (source strict : Environment) : IO Unit := do
  let roots := #[``projectAt, ``projectOk, ``projectError, ``returnValue, ``strongIffWeak]
  let mut kernel := strict.toKernelEnv
  for name in roots do kernel ← restoreEvidence source kernel name
  discard <| replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.EStateAttachment
