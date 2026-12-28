module
public import OmegaChecks.InitInventory.Collector
import all OmegaChecks.InitInventory.Collector
public import Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import all Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
import Init.Data.Iterators.Lemmas.Producers.Monadic.List
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Iterators.PostconditionMonad
import Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.Iterators.Lemmas.Combinators.FilterMap
import Init.Data.Iterators.Lemmas.Producers.List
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

abbrev ObservationBit := ∀ [Iterator (Option Nat) Id Nat], Iter (α := Option Nat) Nat → (Nat → Bool) → Bool
abbrev SingletonBit (all : Bool) := { observe : ObservationBit //
  ∀ [Iterator (Option Nat) Id Nat] [Finite (Option Nat) Id] (it : Iter (α := Option Nat) Nat) (p : Nat → Bool),
    letI : IteratorLoop (Option Nat) Id Id := .defaultImplementation
    observe it p = (if all then it.toIterM.all p else it.toIterM.any p).down }

local macro "bitWith " it:ident pred:ident " using " application:term : tactic =>
  `(tactic| (
    refine ⟨?observe, ?sound⟩
    case sound =>
      intro inst finite $it $pred
      letI : IteratorLoop (Option Nat) Id Id := .defaultImplementation
      exact congrArg ULift.down $application))

def any_map (loop : MapLoop) (law : lawAt% Std.IterM.any_map (@loop)) : SingletonBit false := by
  bitWith it p using (law (it := it.toIterM) (f := id) (p := p))

def any_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.any_filterMap (@loop)) : SingletonBit false := by
  bitWith it p using (law (it := it.toIterM) (f := some) (p := p))

def all_map (loop : MapLoop) (law : lawAt% Std.IterM.all_map (@loop)) : SingletonBit true := by
  bitWith it p using (law (it := it.toIterM) (f := id) (p := p))

def all_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.all_filterMap (@loop)) : SingletonBit true := by
  bitWith it p using (law (it := it.toIterM) (f := some) (p := p))

def anyM_map (loop : MapLoop) (law : lawAt% Std.IterM.anyM_map (@loop)) : SingletonBit false := by
  bitWith it p using (law (it := it.toIterM) (f := id) (p := (fun x => pure (.up (p x)))))

def anyM_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.anyM_filterMap (@loop)) : SingletonBit false := by
  bitWith it p using (law (it := it.toIterM) (f := some) (p := (fun x => pure (.up (p x)))))

def anyM_filter (loop : FilterLoop) (law : lawAt% Std.IterM.anyM_filter (@loop)) : SingletonBit false := by
  bitWith it p using (law (it := it.toIterM) (f := fun _ => true) (p := (fun x => pure (.up (p x)))))

def allM_map (loop : MapLoop) (law : lawAt% Std.IterM.allM_map (@loop)) : SingletonBit true := by
  bitWith it p using (law (it := it.toIterM) (f := id) (p := (fun x => pure (.up (p x)))))

def allM_filterMap (loop : FilterLoop) (law : lawAt% Std.IterM.allM_filterMap (@loop)) : SingletonBit true := by
  bitWith it p using (law (it := it.toIterM) (f := some) (p := (fun x => pure (.up (p x)))))

def allM_filter (loop : FilterLoop) (law : lawAt% Std.IterM.allM_filter (@loop)) : SingletonBit true := by
  bitWith it p using (law (it := it.toIterM) (f := fun _ => true) (p := (fun x => pure (.up (p x)))))
/-- The iterator skips unsuccessful stages, emits their first successful index, then ends. -/
def observeFirst {all : Bool} (candidate : SingletonBit all) (signal predicate : Nat → Bool) : Bool :=
  letI := indexIterator signal
  candidate.val (⟨some 0⟩ : Iter (α := Option Nat) Nat) predicate

theorem observeFirst_spec {all : Bool} (candidate : SingletonBit all) (signal predicate : Nat → Bool)
    (sticky : ∀ i, signal i = true → signal (i+1) = true) {n} (hit : signal n = true) :
    ∃ k, signal k = true ∧ observeFirst candidate signal predicate = predicate k := by
  letI := indexIterator signal
  letI := indexFinite sticky hit
  letI : IteratorLoop (Option Nat) Id Id := .defaultImplementation
  let stage (s : Option Nat) : IterM (α := Option Nat) Id Nat := ⟨s⟩
  have event (s : Option Nat) : (stage s).step.inflate.val = indexStep signal (stage s) :=
    congrArg Subtype.val (Shrink.inflate_deflate (x := (⟨indexStep signal (stage s), rfl⟩ : (stage s).Step)))
  let result (s : Option Nat) := (if all then (stage s).all predicate else (stage s).any predicate).down
  have terminal : result none = all := by
    cases all <;> simp only [result, Bool.false_eq_true, ite_false, ite_true]
    · rw [IterM.any_eq_match_step]
      simp [bind, pure, event, indexStep, stage]
    · rw [IterM.all_eq_match_step]
      simp [bind, pure, event, indexStep, stage]
  have out (k : Nat) : result (some k) =
      if signal k then predicate k else result (some (k+1)) := by
    cases all <;> simp only [result, Bool.false_eq_true, ite_false, ite_true] at terminal ⊢
    · rw [IterM.any_eq_match_step]
      cases hs : signal k <;> cases hp : predicate k <;>
        simp [bind, pure, event, indexStep, stage, hs, hp] at terminal ⊢ <;> assumption
    · rw [IterM.all_eq_match_step]
      cases hs : signal k <;> cases hp : predicate k <;>
        simp [bind, pure, event, indexStep, stage, hs, hp] at terminal ⊢ <;> assumption
  have reaches (fuel i : Nat) (enough : n ≤ i+fuel) : ∃ k, signal k = true ∧ result (some i) = predicate k := by
    induction fuel generalizing i with
    | zero =>
      have hi := signal_after sticky hit (Nat.add_zero i ▸ enough)
      exact ⟨i, hi, by rw [out, hi]; rfl⟩
    | succ fuel ih =>
      cases h : signal i with
      | true => exact ⟨i, h, by rw [out, h]; rfl⟩
      | false =>
        obtain ⟨k, hhit, eqn⟩ := ih (i+1) (by omega)
        exact ⟨k, hhit, by rw [out, h]; exact eqn⟩
  obtain ⟨k, hk, eqn⟩ := reaches n 0 (by omega)
  exact ⟨k, hk, (candidate.property (⟨some 0⟩ : Iter _ ) predicate).trans eqn⟩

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

open Lean in
def bitWitness? (site : Name) : Option Name := do
  guard <| site.getPrefix == `Std.IterM
  let name := site.getString!
  guard <| ["any", "all", "anyM", "allM"].any fun consumer =>
    (if consumer.endsWith "M" then ["map", "filterMap", "filter"] else ["map", "filterMap"]).any
      fun op => name == consumer ++ "_" ++ op
  return `OmegaChecks.InitBoundaries.Collector.FilterMapEquations ++ Name.mkSimple name

/- Every displayed run uses the replacement loop, and its executable count is independent
of the proof of the equation. Restoring the official instance recovers the complete pinned rule. -/
open Lean Meta Elab Command in
run_cmd
  liftTermElabM do
    let env ← getEnv
    let some owner := env.getModuleIdx? `Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
      | throwError "missing monadic filter-map module"
    let mut counted : Nat := 0
    let mut queried : Nat := 0
    for src in env.header.moduleData[owner]!.constants do
      let bit := bitWitness? src.name
      let some witness := (counterWitness? src.name).orElse (fun _ => bit) | continue
      let typ ← inferType (mkConst witness)
      forallTelescope typ fun xs conclusion => do
        let #[loop, law] := xs | throwError "expected an instance and its equation for {witness}"
        let expected := if bit.isSome then mkApp (mkConst ``SingletonBit) (toExpr (src.name.getString!.startsWith "all"))
          else mkConst ``FiniteCount
        unless ← isDefEq conclusion expected do throwError "invalid observation for {witness}"
        let original := src.type.instantiateLevelParams src.levelParams (src.levelParams.map fun _ => .zero)
        let [op] := [``Map.instIteratorLoop, ``FilterMap.instIteratorLoop].filter original.getUsedConstants.contains
          | throwError "unexpected source instances for {witness}"
        let restored := (← inferType law).replaceFVar loop (mkConst op (List.replicate 5 .zero))
        unless ← isDefEq original restored do throwError "wrong source equation for {witness}"
        let application := mkAppN (mkConst witness) xs
        let count ← withTransparency .all (whnf (mkProj ``Subtype 0 application))
        unless count.containsFVar loop.fvarId! && !count.containsFVar law.fvarId! do
          throwError "the executable observation must use the supplied loop alone at {witness}"
      if bit.isSome then queried := queried + 1 else counted := counted + 1
    unless counted == 29 && queried == 10 do
      throwError "found {counted} counting and {queried} Boolean equations"

/- Replacing the unrestricted instances on both sides by an implementation that returns the
initial accumulator makes all twelve effectful Boolean equations hold simultaneously.
A successful test on one element distinguishes this model from the official loop. -/
universe u v w x y
@[instance_reducible] private def initialMap : type_of% @Map.instIteratorLoop.{u,v,w,x,y} := by
  intros
  exact ⟨fun _ _ _ _ acc _ => pure acc⟩
@[instance_reducible] private def initialFilter : type_of% @FilterMap.instIteratorLoop.{u,v,w,x,y} := by
  intros
  exact ⟨fun _ _ _ _ acc _ => pure acc⟩

open Lean Meta Elab Command in
run_cmd
  liftTermElabM do
    for consumer in ["all", "allM", "any", "anyM"] do
      for combinator in ["filterM", "filterMapM", "mapM"] do
        let name := `Std.IterM ++ Name.mkSimple (consumer ++ "_" ++ combinator)
        let ci ← getConstInfo name
        let statement := ci.type.replace fun e => do
          let .const fn ls := e | none
          if fn == ``Map.instIteratorLoop then some (mkConst ``initialMap ls)
          else if fn == ``FilterMap.instIteratorLoop then some (mkConst ``initialFilter ls)
          else none
        unless statement.getUsedConstants.contains ``initialMap do throwError "missing map loop at {name}"
        unless (statement.getUsedConstants.contains ``initialFilter) == (combinator != "mapM") do
          throwError "unexpected filter loop at {name}"
        forallTelescope statement fun xs eqn => do
          let some (_, lhs, _) := eqn.eq? | throwError "expected equality at {name}"
          let proof ← mkLambdaFVars xs (← mkEqRefl lhs)
          let env ← getEnv
          let .ok inferred := Kernel.check env {} proof | throwError "invalid proof at {name}"
          unless Kernel.isDefEqGuarded env {} inferred statement do
            throwError "the initial-value model does not satisfy {name}"

example : ([0].iter.map id).any (fun _ => true) = true := by
  rw [← Iter.any_toList, Iter.toList_map, List.toList_iter]
  rfl
example : (@IterM.any _ _ _ _ _ (initialMap (α := ListIterator Nat) (m := Id) (n := Id) (o := Id)
    (lift := fun _ => monadLift) (f := fun x : Nat => pure (id x))) (fun _ => true)
    ([0].iter.toIterM.map id)).down = false := by rfl

/- All collector-combinator equations of the defining module still hold when each traversal
discards the entire iterator. Checking all three operations on one output distinguishes those
candidates from the official collectors. -/
private def emptyList : type_of% @IterM.toList.{u,v} := by intros; exact pure []
private def emptyReverse : type_of% @IterM.toListRev.{u,v} := by intros; exact pure []
private def emptyArray : type_of% @IterM.toArray.{u,v} := by intros; exact pure #[]

private theorem idPure {A : Type u} (a : A) : (pure a : Id A) = a := rfl

open Lean Meta Elab Command Term in
run_cmd
  liftTermElabM do
    let env ← getEnv
    let some idx := env.getModuleIdx? `Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
      | throwError "missing monadic filter-map module"
    let ops := [(``IterM.toList, ``emptyList), (``IterM.toListRev, ``emptyReverse), (``IterM.toArray, ``emptyArray)]
    let mut checked : Nat := 0
    for site in env.header.moduleData[idx]!.constants do
      let relevant := site.name.getPrefix == `Std.IterM || site.name.getPrefix == `Std.IterM.InternalConsumers
      unless relevant && site.type.getUsedConstants.any (fun n => ops.any (·.1 == n)) do continue
      let statement := site.type.replace fun e => do
        let .const n ls := e | none
        return mkConst (← ops.lookup n) ls
      let proof ← elabTermEnsuringType (← `(by
        intros
        first | rfl | simp [emptyList, emptyArray, emptyReverse, Id.run, idPure, map_pure])) statement
      synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      if proof.hasSorry then throwError "unfinished empty-collector model at {site.name}"
      let got ← ofExceptKernelException (Kernel.check env {} proof)
      unless Kernel.isDefEqGuarded env {} got statement do
        throwError "the empty model does not satisfy {site.name}"
      checked := checked + 1
    unless checked == 70 do throwError "expected 70 monadic collector equations, found {checked}"

example : emptyList ([0].iterM Id) ≠ ([0].iterM Id).toList := by
  rw [List.toList_iterM]
  change ([] : List Nat) ≠ [0]
  decide

example : emptyReverse ([0].iterM Id) ≠ ([0].iterM Id).toListRev := by
  rw [List.toListRev_iterM]
  change ([] : List Nat) ≠ [0]
  decide

example : emptyArray ([0].iterM Id) ≠ ([0].iterM Id).toArray := by
  rw [List.toArray_iterM]
  change (#[] : Array Nat) ≠ #[0]
  decide

/-- Quantifying over a pure iterator is equivalent to quantifying over its identity-monad
representation, for every predicate on the full iterator. -/
theorem allPureIffAllId {α β : Type u} {P : IterM (α := α) Id β → Prop} :
    (∀ it : Iter (α := α) β, P it.toIterM) ↔ ∀ it, P it :=
  ⟨fun proof it => proof it.toIter, fun proof it => proof it.toIterM⟩

example : (type_of% @Std.Iter.toList_mapWithPostcondition.{u,v}) ↔
    (type_of% @Std.IterM.toList_mapWithPostcondition.{u,v}) := by
  constructor
  · intro pureLaw
    intros
    rename_i f it
    exact (allPureIffAllId (P := fun it =>
      (it.mapWithPostcondition f).toList = it.toList.run.mapM (fun b => (f b).run))).mp
        (fun it => pureLaw (it := it)) it
  · intro monadicLaw
    intro α β γ inst it m
    intros
    exact allPureIffAllId.mpr (fun it => monadicLaw (it := it)) it

example : (type_of% @Std.Iter.toList_mapM.{u,v}) ↔
    (type_of% @Std.IterM.toList_mapM.{u,v}) := by
  constructor
  · intro pureLaw
    intros
    rename_i f it
    exact allPureIffAllId (P := fun it => (it.mapM f).toList = it.toList.run.mapM f) |>.mp
      (fun it => pureLaw (it := it)) it
  · intro monadicLaw
    intro α β γ inst it m
    intros
    exact allPureIffAllId.mpr (fun it => monadicLaw (it := it)) it

example : (type_of% @Std.Iter.toArray_mapWithPostcondition.{u,v}) ↔
    (type_of% @Std.IterM.toArray_mapWithPostcondition.{u,v}) := by
  constructor
  · intro pureLaw
    intros
    rename_i f it
    exact (allPureIffAllId (P := fun it =>
      (it.mapWithPostcondition f).toArray = it.toArray.run.mapM (fun b => (f b).run))).mp
        (fun it => pureLaw (it := it)) it
  · intro monadicLaw
    intro α β γ inst it m
    intros
    exact allPureIffAllId.mpr (fun it => monadicLaw (it := it)) it

example : (type_of% @Std.Iter.toArray_mapM.{u,v}) ↔
    (type_of% @Std.IterM.toArray_mapM.{u,v}) := by
  constructor
  · intro pureLaw
    intros
    rename_i f it
    exact allPureIffAllId (P := fun it => (it.mapM f).toArray = it.toArray.run.mapM f) |>.mp
      (fun it => pureLaw (it := it)) it
  · intro monadicLaw
    intro α β γ inst it m
    intros
    exact allPureIffAllId.mpr (fun it => monadicLaw (it := it)) it

end OmegaChecks.InitBoundaries.Collector.FilterMapEquations
