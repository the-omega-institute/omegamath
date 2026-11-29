module
public import Init.Data.Iterators.Combinators.Monadic.ULift
meta import OmegaChecks.InitInventory.Replay
import all Init.Data.Iterators.Combinators.Monadic.ULift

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
  discard <| replayBoundaryDependencies official (← getEnv) [``instanceIff, ``sequencingOfInstance]

end OmegaChecks.InitBoundaries.ULiftMonad
