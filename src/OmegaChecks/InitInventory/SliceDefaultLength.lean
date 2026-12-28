module
public import OmegaChecks.InitInventory.SliceCollection
import all OmegaChecks.InitInventory.SliceCollection
meta import OmegaChecks.InitInventory.Replay
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.ToIterator
import all Init.Data.Slice.Operations
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.WFExtrinsicFix

/-! The pinned slice length tests well-foundedness of the entire default loop relation. -/

open Std Std.Iterators
namespace OmegaChecks.InitBoundaries.Collector.MixedSlice

private def chooseStep (it : IterM (α := Bool) Id Unit) : IterStep (IterM (α := Bool) Id Unit) Unit :=
  if it.internalState then .skip it else .done
@[instance_reducible] private def mixed : Iterator Bool Id Unit where
  IsPlausibleStep it s := s = chooseStep it
  step it :=
    let s : {s // s = chooseStep it} := ⟨chooseStep it, rfl⟩
    pure (cast (congrFun (Std.Internal.idOpaque (α := Type)).property.symm _) s)
attribute [local instance] mixed
local instance : IteratorLoop Bool Id Id := .defaultImplementation
private def loopCount (b : Bool) := (⟨b⟩ : Iter (α := Bool) Unit).toIterM.length.run

private theorem noOutput {it : IterM (α := Bool) Id Unit} {b : Unit}
    (h : it.IsPlausibleIndirectOutput b) : False := by
  induction h with
  | @direct it out h =>
    obtain ⟨next, eq⟩ := h
    change .yield next out = chooseStep it at eq
    cases it with | mk b => cases b <;> cases eq
  | indirect _ _ ih => exact ih

private abbrev Frame (start : Bool) :=
  (it : IterM (α := Bool) Id Unit) ×' (_ : ULift Nat) ×'
    (∀ u, it.IsPlausibleIndirectOutput u → (⟨start⟩ : IterM (α := Bool) Id Unit).IsPlausibleIndirectOutput u)

private def rel (start : Bool) := InvImage
    (IteratorLoop.rel Bool Id (fun (_ : Unit) (_ : ULift Nat) (_ : ForInStep (ULift Nat)) => True))
    (fun x : Frame start => (x.1, x.2.1))

private theorem notWellFounded (b : Bool) : ¬ WellFounded (rel b) := by
  let cycle : Frame b := ⟨⟨true⟩, ⟨0⟩, fun _ h => (noOutput h).elim⟩
  have edge : rel b cycle cycle := Or.inr ⟨rfl, rfl⟩
  intro wf
  have bad {x : Frame b} (a : Acc (rel b) x) : ¬ rel b x x := by
    induction a with
    | intro x _ ih => exact fun e => ih x e e
  exact bad (wf.apply cycle) edge

open Lean Meta Elab Term in
local elab "opaqueLoop% " t:term : term => do
  let value ← elabTerm t none
  let some fix ← withTransparency .all (whnfUntil value ``WellFounded.extrinsicFix)
    | throwError "expected the default length fixpoint"
  return mkAppN (mkConst ``WellFounded.opaqueFix fix.getAppFn.constLevels!) fix.getAppArgs

/-- The global well-foundedness test takes the opaque branch even at the immediately completed state. -/
private theorem atStoppedState : loopCount false = opaqueLoop% (loopCount false) := by
  change WellFounded.extrinsicFix _ _ _ = _
  unfold WellFounded.extrinsicFix
  exact dite_eq_right (notWellFounded false)

private theorem stopsInOneStep : collectWithFuel 1 (⟨false⟩ : Iter (α := Bool) Unit) = some [] := by
  have step : nextStep (⟨false⟩ : Iter (α := Bool) Unit) = .done := by
    dsimp only [nextStep, IterM.step, mixed, Iterator.step, Iter.toIterM, pure, Id.instMonad]
    set_option backward.isDefEq.respectTransparency false in
      rw [cast_cast, cast_eq]
    rfl
  rw [collectWithFuel, step]

local instance : ToIterator (Slice Unit) Id Bool Unit := ToIterator.of Bool (fun _ => ⟨false⟩)

/-- This slice terminates in one step. Its pinned size field still observes the opaque loop
because the same iterator type admits a skip cycle at its other state. -/
private theorem rawSizeAtCompletedState [Slice.SliceSize Unit] [law : Slice.LawfulSliceSize Unit] :
    collectWithFuel 1 (ToIterator.iter (⟨()⟩ : Slice Unit)) = some [] ∧
    (⟨()⟩ : Slice Unit).size = (opaqueLoop% (loopCount false)).down :=
  ⟨stopsInOneStep, (law.lawful ⟨()⟩).trans (congrArg ULift.down atStoppedState)⟩

/-- For this completed slice the original size field returns the projection of the
default loop's opaque branch. Its numeric value is not fixed by this branch equation. -/
public theorem lawfulSizeAtCompletedState : type_of% @(private_decl% @rawSizeAtCompletedState) :=
  @(private_decl% @rawSizeAtCompletedState)

open Lean Elab.Command in
run_cmd
  let official ← importModules #[{module := `Init}] {} (level := .private)
  discard <| replayBoundaryDependencies official (← getEnv) [``notWellFounded, ``stopsInOneStep]

end OmegaChecks.InitBoundaries.Collector.MixedSlice
