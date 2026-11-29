module
public import OmegaChecks.InitInventory.Collector
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Iterators.PostconditionMonad
import Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop
/-! Counting the outputs of an identity map or an always-successful filter through
the original monadic loop suffices to locate a signal on every terminating search.
Each counter uses the specified candidate at the original unrestricted instance type. -/

public section
open Std Std.Iterators Std.Iterators.Types
namespace OmegaChecks.InitBoundaries.Collector.FilterMapEquations

abbrev MapLoop := type_of% (@Map.instIteratorLoop.{0,0,0,0,0})
abbrev FilterLoop := type_of% (@FilterMap.instIteratorLoop.{0,0,0,0,0})

open Lean Meta Elab Term in
local elab "lawAt% " theoremName:ident loop:term:max : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo theoremName
  let ci ← getConstInfo name
  let statement := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)
  let value ← elabTerm loop none
  let [replace] := [``Map.instIteratorLoop, ``FilterMap.instIteratorLoop].filter statement.getUsedConstants.contains
    | throwError "expected a single loop instance in {name}"
  let mapped := statement.replace fun x => if x.isConstOf replace then some value else none
  unless ← isDefEq (← inferType value) (← inferType (mkConst replace (List.replicate 5 .zero))) do
    throwError "incorrect replacement for {replace}"
  discard <| inferType mapped
  return mapped

abbrev Observation := ∀ {α β : Type} [Iterator α Id β], Iter (α := α) β → Nat
abbrev FiniteCount := { measure : Observation //
  ∀ {α β : Type} [Iterator α Id β] [Finite α Id] (it : Iter (α := α) β), measure it = it.toList.length }

/-- The emitted total observation has no finiteness argument. The source loop on the
right can use the pinned lawful implementation because only finite inputs are compared. -/
local macro "countWith " it:ident " using " application:term : tactic =>
  `(tactic| (
    refine ⟨?measure, ?correct⟩
    case correct =>
      intro α β inst finite $it
      letI : IteratorLoop α Id Id := .defaultImplementation
      exact (congrArg ULift.down $application).trans
        (congrArg ULift.down (Std.IterM.up_length_toList_eq_length (it := ($it).toIterM))).symm))

/-- This decision uses the count on an arbitrary Boolean stream. Its correctness
uses finite agreement only on streams that have already signalled. -/
def decideFromCount (counter : FiniteCount) (signal : Nat → Bool) : Decidable (∃ k, signal k = true) :=
  limitedOmniscienceFromLength (@counter.val) counter.property signal

private abbrev start : ULift Nat := .up 0
private abbrev inc {β : Type} (a : ULift Nat) (_ : β) := ULift.up (a.down + 1)
private abbrev incM {β : Type} (a : ULift Nat) (b : β) : Id (ULift Nat) := pure (inc a b)
private abbrev yieldInc {β : Type} (b : β) (a : ULift Nat) : Id (ForInStep (ULift Nat)) := pure (.yield (inc a b))

def length_map (loop : MapLoop) (law : lawAt% Std.IterM.length_map (@loop)) : FiniteCount := by
  countWith it using (law (it := it.toIterM) (f := id))

def count_map (loop : MapLoop) (law : lawAt% Std.IterM.count_map (@loop)) : FiniteCount := by
  countWith it using (law (it := it.toIterM) (f := id))

def fold_map (loop : MapLoop) (law : lawAt% Std.IterM.fold_map (@loop)) : FiniteCount := by
  countWith it using (law (it := it.toIterM) (f := id) (init := start) (g := inc))

def fold_mapM (loop : MapLoop) (law : lawAt% Std.IterM.fold_mapM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun b => pure b) (init := start) (g := inc))

def fold_mapWithPostcondition (loop : MapLoop) (law : lawAt% Std.IterM.fold_mapWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun b => pure b) (init := start) (g := inc))

def fold_filter (loop : FilterLoop) (law : lawAt% Std.IterM.fold_filter (@loop)) : FiniteCount := by
  countWith it using (law (it := it.toIterM) (f := fun _ => true) (init := start) (g := inc))

def fold_filterM (loop : FilterLoop) (law : lawAt% Std.IterM.fold_filterM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun _ => pure (.up true)) (init := start) (g := inc))

def fold_filterWithPostcondition (loop : FilterLoop) (law : lawAt% Std.IterM.fold_filterWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun _ => pure (.up true)) (init := start) (g := inc))

def fold_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.fold_filterMap (@loop)) : FiniteCount := by
  countWith it using (law (it := it.toIterM) (f := some) (init := start) (g := inc))

def fold_filterMapM (loop : FilterLoop) (law : lawAt% Std.IterM.fold_filterMapM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun b => pure (some b)) (init := start) (g := inc))

def fold_filterMapWithPostcondition (loop : FilterLoop) (law : lawAt% Std.IterM.fold_filterMapWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun b => pure (some b)) (init := start) (g := inc))

def foldM_map (loop : MapLoop) (law : lawAt% Std.IterM.foldM_map (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := id) (init := start) (g := incM))

def foldM_mapM (loop : MapLoop) (law : lawAt% Std.IterM.foldM_mapM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure b) (init := start) (g := incM))

def foldM_mapWithPostcondition (loop : MapLoop) (law : lawAt% Std.IterM.foldM_mapWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure b) (init := start) (g := incM))

def foldM_filter (loop : FilterLoop) (law : lawAt% Std.IterM.foldM_filter (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun _ => true) (init := start) (g := incM))

def foldM_filterM (loop : FilterLoop) (law : lawAt% Std.IterM.foldM_filterM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun _ => pure (.up true)) (init := start) (g := incM))

def foldM_filterWithPostcondition (loop : FilterLoop) (law : lawAt% Std.IterM.foldM_filterWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun _ => pure (.up true)) (init := start) (g := incM))

def foldM_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.foldM_filterMap (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := some) (init := start) (g := incM))

def foldM_filterMapM (loop : FilterLoop) (law : lawAt% Std.IterM.foldM_filterMapM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure (some b)) (init := start) (g := incM))

def foldM_filterMapWithPostcondition (loop : FilterLoop) (law : lawAt% Std.IterM.foldM_filterMapWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure (some b)) (init := start) (g := incM))

def forIn_map (loop : MapLoop) (law : lawAt% Std.IterM.forIn_map (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := id) (init := start) (g := yieldInc))

def forIn_mapM (loop : MapLoop) (law : lawAt% Std.IterM.forIn_mapM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure b) (init := start) (g := yieldInc))

def forIn_mapWithPostcondition (loop : MapLoop) (law : lawAt% Std.IterM.forIn_mapWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure b) (init := start) (g := yieldInc))

def forIn_filter (loop : FilterLoop) (law : lawAt% Std.IterM.forIn_filter (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := fun _ => true) (init := start) (g := yieldInc))

def forIn_filterM (loop : FilterLoop) (law : lawAt% Std.IterM.forIn_filterM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun _ => pure (.up true)) (init := start) (g := yieldInc))

def forIn_filterWithPostcondition (loop : FilterLoop) (law : lawAt% Std.IterM.forIn_filterWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun _ => pure (.up true)) (init := start) (g := yieldInc))

def forIn_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.forIn_filterMap (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (it := it.toIterM) (f := some) (init := start) (g := yieldInc))

def forIn_filterMapM (loop : FilterLoop) (law : lawAt% Std.IterM.forIn_filterMapM (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure (some b)) (init := start) (g := yieldInc))

def forIn_filterMapWithPostcondition (loop : FilterLoop) (law : lawAt% Std.IterM.forIn_filterMapWithPostcondition (@loop)) : FiniteCount := by
  countWith it using (law (n := Id) (o := Id) (it := it.toIterM) (f := fun b => pure (some b)) (init := start) (g := yieldInc))

open Lean in
def counterWitness? (site : Name) : Option Name := do
  guard <| site.getPrefix == `Std.IterM
  let name := site.getString!
  let counted := name == "length_map" || name == "count_map" ||
    ["fold", "foldM", "forIn"].any fun consumer =>
      ["map", "mapM", "mapWithPostcondition", "filter", "filterM", "filterWithPostcondition",
       "filterMap", "filterMapM", "filterMapWithPostcondition"].any (fun op => name == consumer ++ "_" ++ op)
  guard counted
  return `OmegaChecks.InitBoundaries.Collector.FilterMapEquations ++ Name.mkSimple name

/- Every displayed run uses the replacement loop, and its executable count is independent
of the proof of the equation. Restoring the official instance recovers the complete pinned rule. -/
open Lean Meta Elab Command in
run_cmd
  liftTermElabM do
    let env ← getEnv
    let some owner := env.getModuleIdx? `Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
      | throwError "missing monadic filter-map module"
    let mut checked : Nat := 0
    for src in env.header.moduleData[owner]!.constants do
      let some witness := counterWitness? src.name | continue
      let typ ← inferType (mkConst witness)
      forallTelescope typ fun xs conclusion => do
        let #[loop, law] := xs | throwError "expected an instance and its equation for {witness}"
        unless ← isDefEq conclusion (mkConst ``FiniteCount) do throwError "invalid count for {witness}"
        let original := src.type.instantiateLevelParams src.levelParams (src.levelParams.map fun _ => .zero)
        let [op] := [``Map.instIteratorLoop, ``FilterMap.instIteratorLoop].filter original.getUsedConstants.contains
          | throwError "unexpected source instances for {witness}"
        let restored := (← inferType law).replaceFVar loop (mkConst op (List.replicate 5 .zero))
        unless ← isDefEq original restored do throwError "wrong source equation for {witness}"
        let application := mkAppN (mkConst witness) xs
        let count ← withTransparency .all (whnf (mkProj ``Subtype 0 application))
        unless count.containsFVar loop.fvarId! && !count.containsFVar law.fvarId! do
          throwError "the executable observation must use the supplied loop alone at {witness}"
      checked := checked + 1
    unless checked == 29 do throwError "expected 29 counting equations, found {checked}"

end OmegaChecks.InitBoundaries.Collector.FilterMapEquations
