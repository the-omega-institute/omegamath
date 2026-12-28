module
public import Init.Data.Iterators.Combinators.Monadic.ULift
public import OmegaChecks.InitInventory.Scan
import all OmegaChecks.InitPort.Alternatives.Monad
meta import OmegaChecks.InitInventory.Replay
import all Init.Data.Iterators.Combinators.Monadic.ULift
import all OmegaChecks.InitInventory.Scan

/-! The applicative laws for sequencing lifted computations in the pinned monad. -/

public section

namespace OmegaChecks.InitBoundaries.ULiftMonad
open Std.Iterators
universe u v w
variable {n : Type (max u v) → Type w} [Monad n] [LawfulMonad n]
private abbrev M := ULiftT.{v,u} n

/-- Three sequencing equations for the lifted monad. Each equation uses the pinned operations. -/
structure Sequencing (n : Type (max u v) → Type w) [Monad n] : Prop where
  seqLeft {α β : Type u} (x : ULiftT.{v,u} n α) (y : ULiftT.{v,u} n β) :
    x <* y = Function.const β <$> x <*> y
  seqPure {α β : Type u} (g : ULiftT.{v,u} n (α → β)) (x : α) :
    g <*> pure x = (fun h => h x) <$> g
  seqAssoc {α β γ : Type u} (x : ULiftT.{v,u} n α) (g : ULiftT.{v,u} n (α → β))
      (h : ULiftT.{v,u} n (β → γ)) :
    h <*> (g <*> x) = (@Function.comp α β γ) <$> h <*> g <*> x

private theorem mapLift {α β : Type u} (f : α → β) (x : M (n := n) α) :
    (f <$> x).run = (fun a : ULift.{v} α => ULift.up.{v} (f a.down)) <$> x.run :=
  bind_pure_comp _ _

/-- The other ten functor, applicative and monad laws follow from the base monad laws. -/
theorem lawfulIff : LawfulMonad (ULiftT.{v,u} n) ↔ Sequencing.{u,v} n := by
  constructor
  · intro law
    exact ⟨law.seqLeft_eq, law.seq_pure, law.seq_assoc⟩
  · intro laws
    exact {
      map_const := rfl
      id_map := fun x => (mapLift id x).trans (id_map x.run)
      comp_map := by
        intro α β γ g h x
        change (_ <$> x).run = (_ <$> (_ <$> x)).run
        rw [mapLift, mapLift, mapLift, ← LawfulFunctor.comp_map]
        rfl
      seqLeft_eq := laws.seqLeft
      seq_pure := laws.seqPure
      seq_assoc := laws.seqAssoc
      seqRight_eq := by
        intro α β x y
        change (x.run >>= fun _ => y.run) =
          ((x.run >>= fun _ => pure (f := n) (ULift.up (id : β → β))) >>= _)
        rw [bind_assoc]
        apply congrArg (fun z : n (ULift.{v} β) => x.run >>= fun _ => z)
        exact ((pure_bind (m := n) _ _).trans (bind_pure (m := n) y.run)).symm
      pure_seq := fun g _ => pure_bind (m := n) (ULift.up.{v} g) _
      map_pure := fun _ x => pure_bind (m := n) (ULift.up.{v} x) _
      bind_pure_comp := fun _ _ => rfl
      bind_map := fun _ _ => rfl
      pure_bind := fun x _ => pure_bind (m := n) (ULift.up.{v} x) _
      bind_assoc := fun x f g => bind_assoc (m := n) x.run (fun a => (f a.down).run) (fun b => (g b.down).run)
    }

/-- Sequencing commutes with pointwise continuation equations in the base monad. -/
theorem lawfulOfBindCongr (congr : Scan.BindCongr n) : LawfulMonad (ULiftT.{v,u} n) := by
  apply lawfulIff.mpr
  constructor
  · intro α β x y
    change (x.run >>= fun a => y.run >>= fun _ => pure a) =
      ((x.run >>= fun a => pure (f := n) (ULift.up.{v} (Function.const β a.down))) >>= _)
    rw [bind_assoc]
    apply congr
    intro a
    rw [pure_bind]
    rfl
  · intro α β g x
    change (g.run >>= fun f => pure (f := n) (ULift.up.{v} x) >>= fun a => pure (ULift.up.{v} (f.down a.down))) =
      (g.run >>= fun f => pure (ULift.up.{v} (f.down x)))
    apply congr
    intro f
    exact pure_bind _ _
  · intro α β γ x g h
    change (h.run >>= fun f => (g.run >>= fun k => x.run >>= fun a => pure (f := n) (ULift.up.{v} (k.down a.down))) >>=
      fun b => pure (ULift.up.{v} (f.down b.down))) =
      (((h.run >>= fun f => pure (f := n) (ULift.up.{v} (@Function.comp α β γ f.down))) >>= _) >>= _)
    rw [bind_assoc, bind_assoc]
    apply congr
    intro f
    rw [pure_bind, bind_assoc, bind_assoc]
    apply congr
    intro k
    change ((_ >>= _) >>= _) =
      (pure (f := n) (ULift.up.{v} (f.down ∘ k.down)) >>=
        fun h => x.run >>= fun a => pure (ULift.up.{v} (h.down a.down)))
    rw [pure_bind, bind_assoc]
    apply congr
    intro a
    exact pure_bind _ _

theorem optionLawful : LawfulMonad (ULiftT.{v,u} Option) :=
  @lawfulOfBindCongr Option _ OmegaChecks.InitPort.Alternatives.instLawfulMonadOption Scan.optionBindCongr

theorem exceptLawful {ε : Type (max u v)} : LawfulMonad (ULiftT.{v,u} (Except ε)) :=
  @lawfulOfBindCongr (Except ε) _ OmegaChecks.InitPort.Alternatives.instLawfulMonadExcept (Scan.exceptBindCongr ε)

/-- The universe-polymorphic signature of the pinned instance. -/
def AllSequencing : Prop := ∀ {m : Type (max u v) → Type w} [Monad m] [LawfulMonad m],
  Sequencing.{u,v} m

theorem instanceIff : (type_of% @instLawfulMonadULiftT.{v,u,w}) ↔ AllSequencing.{u,v,w} :=
  ⟨fun law {_} _ _ => lawfulIff.mp law, fun laws {_} _ _ => lawfulIff.mpr laws⟩

theorem sequencingOfInstance (law : type_of% @instLawfulMonadULiftT.{v,u,w}) : AllSequencing.{u,v,w} :=
  instanceIff.mp law

open Lean Elab.Command in
run_cmd
  let official ← importModules #[{module := `Init}] {} (level := .private)
  discard <| replayBoundaryDependencies official (← getEnv)
    [``instanceIff, ``sequencingOfInstance, ``lawfulOfBindCongr, ``optionLawful, ``exceptLawful]

end OmegaChecks.InitBoundaries.ULiftMonad
