module
public import Lean
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Combinators.Monadic.Take
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitPort.StrictReplay
import OmegaChecks.InitPort.Alternatives.Collect.Steps
import OmegaChecks.InitPort.Alternatives.Logic
public import OmegaChecks.InitInventory.Replay
meta import OmegaChecks.InitInventory.Replay

namespace OmegaChecks.InitBoundaries.TakeFiniteness
open Std Std.Iterators Std.Iterators.Types
universe u v

public abbrev RelationDecision := (α : Type u) → (r : α → α → Prop) → Decidable (WellFounded r)

-- Preserve the two independent universe parameters of the pinned equation.
set_option linter.checkUnivs false in
public abbrev FiniteDecision :=
  ∀ {α β : Type u} (m : Type u → Type v) [Monad m] [Iterator α m β] [Productive α m], Decidable (Finite α m)

/-- A constant unit monad permits every state type and both universe levels of the pinned decision. -/
private abbrev UnitM (_ : Type u) := PUnit.{v+1}

private instance : Monad (UnitM.{u,v}) where
  pure _ := .unit
  bind _ _ := .unit

/-- Only yielded successors carry edges of the input relation. Skips are impossible. -/
@[instance_reducible] private def iterator {α : Type u} (r : α → α → Prop) :
    Iterator α (UnitM.{u,v}) PUnit.{u+1} where
  IsPlausibleStep it
    | .yield next _ => r next.internalState it.internalState
    | .skip _ => False
    | .done => True
  step _ := PUnit.unit

private theorem productive {α : Type u} (r : α → α → Prop) : letI := iterator.{u,v} r; Productive α (UnitM.{u,v}) := by
  letI := iterator.{u,v} r
  exact ⟨⟨fun _ => .intro _ fun _ edge => False.elim edge⟩⟩

private theorem finiteIff {α : Type u} (r : α → α → Prop) :
    letI := iterator.{u,v} r
    Finite α (UnitM.{u,v}) ↔ WellFounded r := by
  letI := iterator.{u,v} r
  constructor
  · intro fin
    exact Subrelation.wf (r := InvImage IterM.IsPlausibleSuccessorOf (fun a : α => (⟨a⟩ : IterM (α := α) (UnitM.{u,v}) PUnit)))
      (fun {_ _} edge => IterM.isPlausibleSuccessorOf_of_yield (out := PUnit.unit) edge)
      (InvImage.wf _ fin.wf)
  · intro wf
    refine ⟨Subrelation.wf (r := InvImage r IterM.internalState) ?_ (InvImage.wf _ wf)⟩
    intro it' it step
    obtain ⟨s, dest, plausible⟩ := step
    cases s with
    | done => cases dest
    | skip next => exact False.elim plausible
    | yield next out =>
      cases dest
      exact plausible

@[instance_reducible] public def decideRelation (dec : FiniteDecision.{u,v}) : RelationDecision.{u} := fun α r =>
  letI := iterator.{u,v} r
  letI := productive.{u,v} r
  match @dec α PUnit (UnitM.{u,v}) _ _ _ with
  | .isTrue fin => .isTrue ((finiteIff.{u,v} r).mp fin)
  | .isFalse nfin => .isFalse (fun wf => nfin ((finiteIff.{u,v} r).mpr wf))

@[instance_reducible] public def decideFinite (dec : RelationDecision.{u}) : FiniteDecision.{u,v} := by
  intro α β m _ inst _
  cases dec (IterM (α := α) m β) IterM.IsPlausibleSuccessorOf with
  | isTrue wf => exact .isTrue ⟨wf⟩
  | isFalse nw => exact .isFalse (fun fin => nw fin.wf)


/-- A one-state relation with an edge exactly when `P` holds is well-founded
exactly when that edge is absent. -/
private theorem singletonWellFounded (P : Prop) :
    WellFounded (fun _ _ : PUnit.{u+1} => P) ↔ ¬P := by
  constructor
  · intro wf hp
    exact wf.induction (C := fun _ => False) PUnit.unit (fun x ih => ih x hp)
  · intro absent
    exact ⟨fun _ => .intro _ (fun _ edge => (absent edge).elim)⟩

/-- The one-state iterator with no edges is finite, while its self-loop never decreases. -/
@[noinline] public def noEdgesTag (dec : FiniteDecision.{0,0}) : Bool :=
  @decide _ (decideRelation @dec PUnit (fun _ _ => False))

@[noinline] public def selfLoopTag (dec : FiniteDecision.{0,0}) : Bool :=
  @decide _ (decideRelation @dec PUnit (fun _ _ => True))

public theorem oppositeFiniteTags (dec : FiniteDecision.{0,0}) : noEdgesTag @dec ≠ selfLoopTag @dec := by
  unfold noEdgesTag selfLoopTag
  letI := decideRelation @dec PUnit (fun _ _ => False)
  letI := decideRelation @dec PUnit (fun _ _ => True)
  rw [decide_eq_true ((singletonWellFounded False).mpr id),
    decide_eq_false (fun wf => (singletonWellFounded True).mp wf True.intro)]
  exact Bool.noConfusion

open Lean Elab.Command in
run_cmd
  let worker := (``decideRelation).str "_redArg"
  for name in [``noEdgesTag, ``selfLoopTag] do
    let some (.fdecl _ #[select] .uint8
      (.vdecl tag .uint8 (.fap called #[.var arg]) (.ret (.var result))) _) := IR.findEnvDecl (← getEnv) name
      | throwError "unexpected compiled finiteness client {name}"
    unless select.ty == .object && select.x == arg && called == worker && tag == result do
      throwError "compiled finiteness client {name} did not return the shared selector call"

/-- Even the finiteness decisions on productive, one-state iterators decide the
negation of every proposition, at the independent universes of the pinned equation. -/
public def decideNegation (dec : FiniteDecision.{u,v}) (P : Prop) : Decidable (¬P) :=
  match decideRelation @dec PUnit.{u+1} (fun _ _ => P) with
  | .isTrue wf => .isTrue ((singletonWellFounded P).mp wf)
  | .isFalse no => .isFalse (fun absent => no ((singletonWellFounded P).mpr absent))

public theorem weakExcludedMiddle (dec : FiniteDecision.{u,v}) (P : Prop) : ¬P ∨ ¬¬P :=
  match decideNegation @dec P with
  | .isTrue absent => .inl absent
  | .isFalse possible => .inr possible


/-- A supplied finiteness decision identifies the strict relation pointwise with
the finite or productive branch in the pinned unfolding. -/
public theorem relationBranch {α β : Type w} {m : Type w → Type v}
    [Monad m] [Iterator α m β] [Productive α m] [d : Decidable (Finite α m)]
    (a b : IterM (α := Take α m) m β) :
    (a.internalState.countdown < b.internalState.countdown ∨
      a.internalState.countdown = b.internalState.countdown ∧
        (a.internalState.inner.finitelyManySkips.Rel b.internalState.inner.finitelyManySkips ∨
        Finite α m ∧ a.internalState.inner.finitelyManySteps!.Rel b.internalState.inner.finitelyManySteps!)) ↔
      (if _ : Finite α m then
        InvImage (Prod.Lex Nat.lt_wfRel.rel IterM.TerminationMeasures.Finite.Rel)
          (fun it : IterM (α := Take α m) m β => (it.internalState.countdown, it.internalState.inner.finitelyManySteps))
      else
        InvImage (Prod.Lex Nat.lt_wfRel.rel IterM.TerminationMeasures.Productive.Rel)
          (fun it : IterM (α := Take α m) m β => (it.internalState.countdown, it.internalState.inner.finitelyManySkips))) a b := by
  cases d with
  | isTrue hf =>
    change _ ↔ Prod.Lex _ _ _ _
    refine Iff.trans ?_ OmegaChecks.InitPort.Alternatives.Prod.lex_def.symm
    constructor
    · rintro (hlt | ⟨heq, hp | ⟨_, hfin⟩⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, OmegaChecks.InitPort.Alternatives.Std.IterM.TerminationMeasures.Finite.Rel.of_productive hp⟩
      · exact Or.inr ⟨heq, hfin⟩
    · rintro (hlt | ⟨heq, hfin⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Or.inr ⟨hf, hfin⟩⟩
  | isFalse hnf =>
    change _ ↔ Prod.Lex _ _ _ _
    refine Iff.trans ?_ OmegaChecks.InitPort.Alternatives.Prod.lex_def.symm
    constructor
    · rintro (hlt | ⟨heq, hp | ⟨hf, _⟩⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hp⟩
      · exact False.elim (hnf hf)
    · rintro (hlt | ⟨heq, hp⟩)
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Or.inl hp⟩

/-- At equal countdowns, a possible yield is a step and cannot form a chain of skips.
This is a difference between the two relations in the public equation, evaluated in Prop. -/
public def oneYieldBranches : Prop × Prop :=
  letI := iterator.{0,0} Nat.lt
  letI := productive.{0,0} Nat.lt
  letI := (finiteIff.{0,0} Nat.lt).mpr Nat.lt_wfRel.wf
  let next := (⟨0⟩ : IterM (α := Nat) UnitM PUnit).take 1
  let prev := (⟨1⟩ : IterM (α := Nat) UnitM PUnit).take 1
  (Prod.Lex Nat.lt IterM.TerminationMeasures.Finite.Rel
    (next.internalState.countdown, next.internalState.inner.finitelyManySteps)
    (prev.internalState.countdown, prev.internalState.inner.finitelyManySteps),
   Prod.Lex Nat.lt IterM.TerminationMeasures.Productive.Rel
    (next.internalState.countdown, next.internalState.inner.finitelyManySkips)
    (prev.internalState.countdown, prev.internalState.inner.finitelyManySkips))

public theorem distinctBranches : oneYieldBranches.1 ∧ ¬ oneYieldBranches.2 := by
  letI := iterator.{0,0} Nat.lt
  unfold oneYieldBranches
  dsimp only
  constructor
  · apply Prod.Lex.right
    apply Relation.TransGen.single
    exact IterM.isPlausibleSuccessorOf_of_yield (out := PUnit.unit) (Nat.zero_lt_succ 0)
  · intro chain
    cases chain with
    | left _ _ h => exact Nat.lt_irrefl _ h
    | right _ skip =>
      cases skip with
      | single impossible => exact impossible
      | tail _ impossible => exact impossible

open Lean Meta in
/-- Check the full type of the decision argument before applying its well-foundedness reduction. -/
public def certifyFormation (visible : Environment) (equation : ConstantInfo) : MetaM Unit := do
  let env ← getEnv
  unless equation.isTheorem &&
      visible.getModuleIdxFor? equation.name == visible.getModuleIdx? `Init.Data.Iterators.Combinators.Monadic.Take &&
      (Kernel.check visible {} equation.type).isOk &&
      OmegaChecks.InitPort.typeNeedsConstant visible equation.type ``Classical.propDecidable do
    throwError "the pinned Take relation equation must require the classical decision"
  let [u, v] := equation.levelParams | throwError "unexpected Take equation universes"
  let levels := [Level.param u, Level.param v]
  forallTelescope equation.type fun xs conclusion => do
    let some (_, _, branches) := conclusion.eq? | throwError "missing Take relation equation"
    unless branches.isAppOfArity ``dite 5 do throwError "missing Take finiteness branches"
    let dec := branches.getAppArgs[2]!
    unless dec.isAppOfArity ``Classical.propDecidable 1 do throwError "unexpected Take finiteness decision"
    let actual ← mkForallFVars xs (← inferType dec)
    unless Kernel.isDefEqGuarded env {} actual (mkConst ``FiniteDecision levels) do
      throwError "Take finiteness decision differs from the bidirectional reduction"
    let .ok reductionType := Kernel.check env {} (mkConst ``decideRelation levels)
      | throwError "invalid Take finiteness reduction"
    unless Kernel.isDefEqGuarded env {} reductionType (← mkArrow actual (mkConst ``RelationDecision [.param u])) do
      throwError "the decision must decide well-foundedness at the state universe"


open Lean Meta Elab.Command in
run_cmd
  let env ← getEnv
  let owner := `Init.Data.Iterators.Combinators.Monadic.Take
  let some idx := env.getModuleIdx? owner | throwError "missing Take module"
  let some equation := env.header.moduleData[idx]!.constants.find? (·.name == `Std.Iterators.Types.Take.Rel.eq_1)
    | throwError "missing Take relation equation in its defining module"
  let pub ← importModules #[{module := owner}] {} (level := .exported)
  let [u, v] := equation.levelParams | throwError "unexpected Take equation universes"
  let levels := [Level.param u, Level.param v]
  liftTermElabM do
    forallTelescope (equation.type.instantiateLevelParams equation.levelParams levels) fun xs conclusion => do
      let some (_, lhs, branches) := conclusion.eq? | throwError "missing Take relation equation"
      unless branches.isAppOfArity ``dite 5 do throwError "missing Take finiteness branches"
      let reflexive ← mkForallFVars xs (mkApp conclusion.appFn! lhs)
      unless Kernel.isDefEqGuarded pub {} equation.type reflexive do
        throwError "the pinned public Take equation is no longer definitionally reflexive"
      let dec := branches.getAppArgs[2]!
      unless dec.isAppOfArity ``Classical.propDecidable 1 do throwError "unexpected Take finiteness decision"
      let actual ← mkForallFVars xs (← inferType dec)
      unless Kernel.isDefEqGuarded env {} actual (mkConst ``FiniteDecision levels) do
        throwError "Take finiteness decision differs from the bidirectional reduction"
  unless (← collectAxioms ``relationBranch).isEmpty do
    throwError "the pointwise Take branch correspondence uses axioms"
  let official ← importModules #[{module := `Lean}] {} (level := .private)
  liftTermElabM <| certifyFormation pub equation
  discard <| replayBoundaryDependencies official env [``decideRelation, ``decideFinite, ``weakExcludedMiddle, ``oppositeFiniteTags, ``distinctBranches]

end OmegaChecks.InitBoundaries.TakeFiniteness
