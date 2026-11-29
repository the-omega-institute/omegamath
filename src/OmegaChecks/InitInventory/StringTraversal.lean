module
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitPort.StrictReplay
import all OmegaChecks.InitPort.Alternatives.Collect
import all OmegaChecks.InitPort.Alternatives.StringTransforms
import all OmegaChecks.InitPort.Alternatives.FiniteLoop
public import OmegaChecks.InitInventory.Scan
import all OmegaChecks.InitInventory.Scan
import all Init.Data.String.Iterate
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Iterators.Consumers.Loop
import Init.Data.String.Lemmas.Iterate

open Std Std.Iterators OmegaChecks.InitBoundaries
namespace OmegaChecks.InitPort.Alternatives

/-- Termination bounds the recursion on iterator states. Bind congruence transports the
induction hypothesis across each yielded effect. -/
private theorem finiteForInList [Iterator α Id β] [Finite α Id] [Monad m] [LawfulMonad m]
    (congruent : Scan.BindCongr m) (f : β → γ → m (ForInStep γ))
    (it : IterM (α := α) Id β) (init : γ)
    (P : β → Prop) (hp : ∀ b, it.IsPlausibleIndirectOutput b → P b) :
    finiteForIn (n := m) (fun _ _ k x => k x.run) γ (fun _ _ _ => True) it init P hp
      (fun b _ acc => do return ⟨← f b acc, trivial⟩) =
      forIn (collectInto it #[]).toList init f := by
  induction it using (Finite.wf (α := α) (m := Id) (β := β)).induction generalizing init with
  | h it ih =>
    conv =>
      lhs
      unfold finiteForIn
      rw [WellFounded.fix_eq]
    dsimp only [PSigma.fst, PSigma.snd, Id.run]
    rw [collectList_eq]
    dsimp only [Id.run]
    cases it.step.inflate using PlausibleIterStep.casesOn with
    | yield next out plausible =>
      dsimp only
      rw [List.forIn_cons, bind_assoc]
      apply congruent
      intro s
      rw [pure_bind]
      cases s with
      | done acc => rfl
      | yield acc => exact ih next (IterM.isPlausibleSuccessorOf_of_yield plausible) _ _
    | skip next plausible => exact ih next (IterM.isPlausibleSuccessorOf_of_skip plausible) _ _
    | done _ => rfl

private theorem sliceForInList [Monad m] [LawfulMonad m] (congruent : Scan.BindCongr m)
    (s : _root_.String.Slice) (b : γ) (f : Char → γ → m (ForInStep γ))
    (contents : Std.Iter.Total.toList s.chars.ensureTermination = s.copy.toList) :
    @ForIn.forIn m _ _ String.Slice.RevByteIterator.instForInCharOfMonad _ s b f = forIn s.copy.toList b f := by
  refine (finiteForInList congruent f s.chars.toIterM b _ _).trans ?_
  exact congrArg (fun xs : List Char => forIn xs b f) contents

end OmegaChecks.InitPort.Alternatives

public section
namespace OmegaChecks.InitBoundaries.StringTraversal
open Scan
universe u v

/-- The pinned slice traversal equation, including its exported ForIn instance. -/
abbrev SliceLaw (β : Type u) (m : Type u → Type v) [Monad m] [LawfulMonad m] : Prop :=
  type_of% (@String.Slice.forIn_eq_forIn_toList β m _ _)

/-- The pinned whole-string traversal equation. -/
abbrev StringLaw (β : Type u) (m : Type u → Type v) [Monad m] [LawfulMonad m] : Prop :=
  type_of% (@String.forIn_eq_forIn_toList β m _ _)

theorem stringOfSlice {β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (slice : SliceLaw β m) : StringLaw β m := by
  intro s b f
  change forIn s.toSlice b f = forIn s.toList b f
  exact (slice (s := s.toSlice)).trans
    (congrArg (fun t : String => forIn t.toList b f) (String.copy_toSlice (s := s)))

/-- The arbitrary lawful monad still needs a proof that bind respects pointwise equal continuations. -/
abbrev AtCongruentBind :=
  ∀ {β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m], BindCongr m → SliceLaw β m

theorem optionAndExcept (all : AtCongruentBind.{u,u}) (β ε : Type u) :
    (SliceLaw β Option ∧ StringLaw β Option) ∧
      (SliceLaw β (Except ε) ∧ StringLaw β (Except ε)) := by
  have optionLaw : SliceLaw β Option := all optionBindCongr
  have exceptLaw : SliceLaw β (Except ε) := all (exceptBindCongr ε)
  exact ⟨⟨optionLaw, stringOfSlice optionLaw⟩, ⟨exceptLaw, stringOfSlice exceptLaw⟩⟩

open Lean Meta InitKernelPort OmegaChecks.InitPort

/-- Check the finite implementation, supply the strict character-list theorem, then use
the pinned string and slice equations in Option and Except. -/
public def replay (source strict : Environment) : IO Unit := do
  let some (.thmInfo template) := source.find? ``OmegaChecks.InitPort.Alternatives.sliceForInList |
    throw <| IO.userError "missing finite traversal proof"
  let scope := `OmegaChecks.InitPort.Alternatives
  let expand := fun n => n == ``OmegaChecks.InitPort.Alternatives.finiteForInList ||
    (isPrivateName n && (source.getModuleIdxFor? n).any (fun i => scope.isPrefixOf source.header.moduleNames[i]!))
  let clean := fun (e : Expr) => do
    let expanded ← Meta.deltaExpand e expand (allowOpaque := true)
    return translate (fun n => portName (n.replacePrefix scope .anonymous)) expanded
  let inEnv := fun {α} (env : Environment) (action : MetaM α) =>
    action.run' |>.toIO' {fileName := "<finite string traversal>", fileMap := default} {env}
  let type ← inEnv source (clean template.type)
  let value ← inEnv source (clean template.value)
  let kernel ← restoreEvidence source strict.toKernelEnv ``AtCongruentBind
  let raw := `OmegaStrictString.finiteSliceWithContents
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {template with name := raw, all := [raw], type, value}) none |
    throw <| IO.userError "strict finite slice traversal rejected"
  let levels := template.levelParams.map Level.param
  let signature := mkConst (portName ``AtCongruentBind) levels
  let proof ← inEnv (Environment.ofKernelEnv kernel) <| forallTelescopeReducing signature fun args _ => do
    let #[β, m, inst, lawful, congruent, s, b, f] := args | throwError "unexpected pinned slice signature"
    let contents ← mkAppOptM (portName `String.Slice.toList_chars) #[some s]
    mkLambdaFVars args (mkAppN (mkConst raw levels) #[m, β, inst, lawful, congruent, s, b, f, contents])
  let checked := `OmegaStrictString.sliceAtCongruentBind
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {template with name := checked, all := [checked], type := signature, value := proof}) none |
    throw <| IO.userError "could not recover the original slice signature under bind congruence"
  let kernel ← restoreEvidence source kernel ``optionAndExcept
  let some (.thmInfo client) := kernel.find? (portName ``optionAndExcept) |
    throw <| IO.userError "missing Option and Except traversals"
  let [u] := client.levelParams.map Level.param | throw <| IO.userError "unexpected concrete traversal universes"
  let proof := mkApp (mkConst client.name [u]) (mkConst checked [u,u])
  let environment := Environment.ofKernelEnv kernel
  let .ok target := Kernel.check environment {} proof |
    throw <| IO.userError "strict Option and Except could not use the finite traversal"
  let pair := `OmegaStrictString.optionAndExceptTraversal
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {client with name := pair, all := [pair], type := target, value := proof}) none |
    throw <| IO.userError "strict Option and Except proof rejected"
  let count ← replayStrict kernel #[checked, pair]
  IO.println s!"Replayed conditional string traversal and both Option and Except instances with {count} declarations and zero axioms."

end OmegaChecks.InitBoundaries.StringTraversal
