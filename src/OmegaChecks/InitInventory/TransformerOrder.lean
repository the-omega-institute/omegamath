module
public import Init.Internal.Order.MonadTail
public import OmegaChecks.InitInventory.TransformerLaws
public import OmegaChecks.InitPort.StrictReplay
import all OmegaChecks.InitInventory.TransformerLaws

/-! Pointwise orders and certified chain suprema for transformer results. -/

public section
namespace OmegaChecks.InitBoundaries.TransformerOrder
open Lean.Order
universe u v w

/-- Pointwise comparison only needs extensionality for this specific function space. -/
@[expose, instance_reducible] def pointwise {D : Sort u} {A : Sort v} (ord : PartialOrder A)
    (ext : ∀ {f g : D → A}, (∀ t, f t = g t) → f = g) : PartialOrder (D → A) where
  rel f g := ∀ d, ord.rel (f d) (g d)
  rel_refl := fun _ => ord.rel_refl
  rel_trans h k d := ord.rel_trans (h d) (k d)
  rel_antisymm h k := ext (fun d => ord.rel_antisymm (h d) (k d))

/-- Select a supremum for each coordinate chain and combine its two bounding properties. -/
@[expose, instance_reducible] def complete {D : Sort u} {A : Sort v} [ord : CCPO A]
    (ext : ∀ {f g : D → A}, (∀ d, f d = g d) → f = g)
    (sup : (c : A → Prop) → chain c → {a : A // is_sup c a}) : CCPO (D → A) where
  toPartialOrder := pointwise ord.toPartialOrder ext
  has_csup := by
    intro c hc
    let fiber (d : D) (a : A) : Prop := ∃ f, c f ∧ f d = a
    have ordered (d : D) : chain (fiber d) := by
      rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact (hc f g hf hg).elim (fun h => .inl (h d)) (fun h => .inr (h d))
    let top (d : D) := sup (fiber d) (ordered d)
    refine ⟨fun d => (top d).val, ?_⟩
    intro g
    constructor
    · intro h f hf d
      exact ((top d).property (g d)).mp (h d) (f d) ⟨f, hf, rfl⟩
    · intro upper d
      apply ((top d).property (g d)).mpr
      rintro a ⟨f, hf, rfl⟩
      exact upper f hf d

/-- On a one-point domain, every function is definitionally its value at that point.
A scalar existence proof therefore supplies the pointwise chain supremum. -/
@[expose, instance_reducible] def unitComplete {A : Sort v} [ord : CCPO A] : CCPO (PUnit.{u} → A) where
  toPartialOrder := pointwise ord.toPartialOrder (fun h => congrArg (fun a _ => a) (h .unit))
  has_csup := by
    intro c hc
    let scalar (a : A) := c (fun _ => a)
    have ordered : chain scalar := fun a b ha hb =>
      (hc (fun _ => a) (fun _ => b) ha hb).elim (fun h => .inl (h .unit)) (fun h => .inr (h .unit))
    obtain ⟨s, hs⟩ := ord.has_csup ordered
    refine ⟨fun _ => s, ?_⟩
    intro g
    constructor
    · intro h f hf _
      exact (hs (g .unit)).mp (h .unit) (f .unit) hf
    · intro upper _
      exact (hs (g .unit)).mpr (fun a ha => upper (fun _ => a) ha .unit)

/-- Tail-recursive reader sequencing over any base tail monad at a one-point environment. -/
@[expose, instance_reducible] def unitReaderTail {m : Type v → Type w} [Monad m] [MonadTail m] :
    MonadTail (ReaderT PUnit.{v+1} m) where
  instCCPO _ := unitComplete
  bind_mono_right := by
    intro α β a f g _ h d
    exact MonadTail.bind_mono_right (m := m) (a := a d) (fun x => h x d)

/-- The state and returned value keep their pinned product representation. -/
@[expose, instance_reducible] def unitStateTail {m : Type v → Type w} [Monad m] [MonadTail m] :
    MonadTail (StateT PUnit.{v+1} m) where
  instCCPO _ := unitComplete
  bind_mono_right := by
    intro α β a f g _ h d
    apply MonadTail.bind_mono_right (m := m) (a := a d)
    intro p
    exact h p.1 p.2

/-- Equality-order inputs test the component comparison of the pinned reference transformer. -/
def RefPointwise (order : type_of% @instPartialOrderStateRefT') : Prop :=
  ∀ {ω σ A : Type} (f g : ST.Ref ω σ → A), (∀ r, f r = g r) →
    (order (ω := ω) (σ := σ) (m := Id) (α := A) (inst := ⟨Eq, rfl, Eq.trans, fun h _ => h⟩)).rel f g

example : RefPointwise @instPartialOrderStateRefT' := fun _ _ h => h

theorem refExtOfOrder (order : type_of% @instPartialOrderStateRefT') (pointwise : RefPointwise order) :
    TransformerLaws.RefArrowExt := by
  intro ω σ A f g h
  let ord : PartialOrder A := ⟨Eq, rfl, Eq.trans, fun h _ => h⟩
  exact (order (ω := ω) (σ := σ) (m := Id) (α := A) (inst := ord)).rel_antisymm
    (pointwise f g h) (pointwise g f fun r => (h r).symm)

/-- Every underlying ordered result inherits its exact pointwise reference relation. -/
@[instance_reducible] def refOrder (ext : TransformerLaws.RefArrowExt) : type_of% @instPartialOrderStateRefT' :=
  fun {_ _ _ _} ord => pointwise ord (fun h => ext h)

theorem refOrderPointwise (ext : TransformerLaws.RefArrowExt) : RefPointwise (refOrder ext) :=
  fun _ _ h => h

open Lean InitKernelPort OmegaChecks.InitPort in
def replay (source strict : Environment) : IO Unit := do
  let roots := #[``pointwise, ``complete, ``unitComplete, ``unitReaderTail, ``unitStateTail,
    ``refExtOfOrder, ``refOrder, ``refOrderPointwise]
  let mut kernel := strict.toKernelEnv
  for name in roots do kernel ← restoreEvidence source kernel name
  discard <| replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.TransformerOrder
