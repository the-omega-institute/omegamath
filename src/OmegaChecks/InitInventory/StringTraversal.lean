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
namespace OmegaChecks.InitBoundaries.StringRoundTrip

/-- Cancellation by precomposition at one fixed codomain. -/
public def DetectsMaps {A : Type u} {B : Type v} (f : A → B) :=
  ∀ u v : B → B, u ∘ f = v ∘ f → u = v

/-- With one composite already an identity, testing endomorphisms after f
suffices to determine whether the opposite composite is the identity. -/
public theorem reverseIffDetects {A : Type u} {B : Type v} {f : A → B} {g : B → A}
    (back : g ∘ f = id) : f ∘ g = id ↔ DetectsMaps f := by
  constructor
  · intro forward u v agree
    calc
      u = u ∘ (f ∘ g) := congrArg (fun k : B → B => u ∘ k) forward.symm
      _ = v ∘ (f ∘ g) := congrArg (fun k : A → B => k ∘ g) agree
      _ = v := congrArg (fun k : B → B => v ∘ k) forward
  · intro detects
    apply detects (f ∘ g) id
    exact congrArg (fun k : A → A => f ∘ k) back

/-- Testing string endomorphisms on list encodings is sufficient precisely when
the string round trip holds, given the opposite list round trip. -/
public theorem stringIff (lists : type_of% @String.toList_comp_ofList) :
    (type_of% @String.ofList_comp_toList) ↔ DetectsMaps String.ofList := reverseIffDetects lists

public theorem listIff (strings : type_of% @String.ofList_comp_toList) :
    (type_of% @String.toList_comp_ofList) ↔ DetectsMaps String.toList := reverseIffDetects strings

/-- A full-slice copy fixes strings encoded from lists as a single function. -/
public abbrev CopiesEncodedStrings := (String.Slice.copy ∘ String.toSlice) ∘ String.ofList = String.ofList

public theorem fullSliceIff (strings : type_of% @String.ofList_comp_toList) :
    (type_of% @String.copy_comp_toSlice) ↔ CopiesEncodedStrings := by
  constructor
  · intro copies
    exact congrArg (fun k : String → String => k ∘ String.ofList) copies
  · intro encoded
    calc
      String.Slice.copy ∘ String.toSlice =
          (String.Slice.copy ∘ String.toSlice) ∘ (String.ofList ∘ String.toList) :=
        congrArg (fun k : String → String => (String.Slice.copy ∘ String.toSlice) ∘ k) strings.symm
      _ = String.ofList ∘ String.toList := congrArg (fun k : List Char → String => k ∘ String.toList) encoded
      _ = id := strings

end OmegaChecks.InitBoundaries.StringRoundTrip

namespace OmegaChecks.InitBoundaries.StringTraversal

/-- Only the effects returned by the supplied callback need continuation congruence. -/
public abbrev CallbackBindCongr {α : Type w} {β : Type u} {m : Type u → Type v}
    [Monad m] (f : α → β → m (ForInStep β)) : Prop :=
  ∀ a b (k l : ForInStep β → m β), (∀ step, k step = l step) → f a b >>= k = f a b >>= l

end OmegaChecks.InitBoundaries.StringTraversal

namespace OmegaChecks.InitPort.Alternatives
open StringTraversal

/-- Termination bounds the recursion on iterator states. Bind congruence transports the
induction hypothesis across each yielded effect. -/
private theorem finiteForInList [Iterator α Id β] [Finite α Id] [Monad m] [LawfulMonad m]
    (f : β → γ → m (ForInStep γ)) (congruent : CallbackBindCongr f)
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

private theorem sliceForInList [Monad m] [LawfulMonad m]
    (s : _root_.String.Slice) (b : γ) (f : Char → γ → m (ForInStep γ)) (congruent : CallbackBindCongr f)
    (contents : Std.Iter.Total.toList s.chars.ensureTermination = s.copy.toList) :
    @ForIn.forIn m _ _ String.Slice.RevByteIterator.instForInCharOfMonad _ s b f = forIn s.copy.toList b f := by
  refine (finiteForInList f congruent s.chars.toIterM b _ _).trans ?_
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

/-- Continuation congruence for every effect supplies the traversal equality for every callback. -/
abbrev AtCongruentBind :=
  ∀ {β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m], BindCongr m → SliceLaw β m

abbrev AtCongruentCallback :=
  ∀ {β : Type u} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (s : String.Slice) (b : β) (f : Char → β → m (ForInStep β)), CallbackBindCongr f →
      forIn s b f = forIn s.copy.toList b f

theorem ofCongruentBind (all : AtCongruentCallback.{u,v}) : AtCongruentBind.{u,v} :=
  fun {_} {_} _ _ h {s} {b} {f} => all s b f (fun c acc => h (f c acc))

/-- A pure callback can stop or yield. The monad's left identity law supplies
the needed congruence at both branches for any lawful monad. -/
theorem pureSteps (all : AtCongruentCallback.{u,v}) {β : Type u} {m : Type u → Type v}
    [Monad m] [LawfulMonad m] (s : String.Slice) (t : String) (b : β) (step : Char → β → ForInStep β) :
    let f := fun c acc => (pure (step c acc) : m (ForInStep β))
    (forIn s b f = forIn s.copy.toList b f) ∧ (forIn t b f = forIn t.toList b f) := by
  dsimp only
  let f := fun c acc => (pure (step c acc) : m (ForInStep β))
  have h : CallbackBindCongr f := fun c acc k l eq =>
    (pure_bind (step c acc) k).trans ((eq _).trans (pure_bind (step c acc) l).symm)
  refine ⟨all s b f h, ?_⟩
  change forIn t.toSlice b f = forIn t.toList b f
  exact (all t.toSlice b f h).trans (congrArg (fun u : String => forIn u.toList b f) (String.copy_toSlice (s := t)))

theorem optionAndExcept (all : AtCongruentBind.{u,u}) (β ε : Type u) :
    (SliceLaw β Option ∧ StringLaw β Option) ∧
      (SliceLaw β (Except ε) ∧ StringLaw β (Except ε)) := by
  have optionLaw : SliceLaw β Option := all optionBindCongr
  have exceptLaw : SliceLaw β (Except ε) := all (exceptBindCongr ε)
  exact ⟨⟨optionLaw, stringOfSlice optionLaw⟩, ⟨exceptLaw, stringOfSlice exceptLaw⟩⟩

open Lean Meta InitKernelPort OmegaChecks.InitPort

/-- Replay the conditional traversal and its pure, Option and Except cases against the strict character list. -/
public def replay (source strict : Environment) : IO Unit := do
  let roundTrips := #[``StringRoundTrip.stringIff, ``StringRoundTrip.listIff, ``StringRoundTrip.fullSliceIff]
  let mut stringKernel := strict.toKernelEnv
  for law in roundTrips do
    stringKernel ← restoreEvidence source stringKernel law
  let count ← replayStrict stringKernel (roundTrips.map portName)
  IO.println s!"Replayed three string round-trip equivalences with {count} declarations and zero axioms."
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
  let kernel ← restoreEvidence source strict.toKernelEnv ``AtCongruentCallback
  let raw := `OmegaStrictString.finiteSliceWithContents
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {template with name := raw, all := [raw], type, value}) none |
    throw <| IO.userError "strict finite slice traversal rejected"
  let levels := template.levelParams.map Level.param
  let signature := mkConst (portName ``AtCongruentCallback) levels
  let proof ← inEnv (Environment.ofKernelEnv kernel) <| forallTelescopeReducing signature fun args _ => do
    let #[β, m, inst, lawful, s, b, f, congruent] := args | throwError "unexpected pinned slice signature"
    let contents ← mkAppOptM (portName `String.Slice.toList_chars) #[some s]
    mkLambdaFVars args (mkAppN (mkConst raw levels) #[m, β, inst, lawful, s, b, f, congruent, contents])
  let checked := `OmegaStrictString.sliceAtCongruentCallback
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {template with name := checked, all := [checked], type := signature, value := proof}) none |
    throw <| IO.userError "could not recover the original slice signature under bind congruence"
  let kernel ← restoreEvidence source kernel ``optionAndExcept
  let some (.thmInfo client) := kernel.find? (portName ``optionAndExcept) |
    throw <| IO.userError "missing Option and Except traversals"
  let [u] := client.levelParams.map Level.param | throw <| IO.userError "unexpected concrete traversal universes"
  let kernel ← restoreEvidence source kernel ``ofCongruentBind
  let atBind := mkApp (mkConst (portName ``ofCongruentBind) [u,u]) (mkConst checked [u,u])
  let proof := mkApp (mkConst client.name [u]) atBind
  let environment := Environment.ofKernelEnv kernel
  let .ok target := Kernel.check environment {} proof |
    throw <| IO.userError "strict Option and Except could not use the finite traversal"
  let pair := `OmegaStrictString.optionAndExceptTraversal
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {client with name := pair, all := [pair], type := target, value := proof}) none |
    throw <| IO.userError "strict Option and Except proof rejected"
  let kernel ← restoreEvidence source kernel ``pureSteps
  let some (.thmInfo pureClient) := kernel.find? (portName ``pureSteps) |
    throw <| IO.userError "missing pure callback traversal"
  let levels := pureClient.levelParams.map Level.param
  let pureProof := mkApp (mkConst pureClient.name levels) (mkConst checked levels)
  let .ok pureType := Kernel.check (.ofKernelEnv kernel) {} pureProof |
    throw <| IO.userError "arbitrary lawful monads could not use the pure callback traversal"
  let pureName := `OmegaStrictString.traversePureSteps
  let .ok kernel := kernel.addDeclCore 0 2000
      (.thmDecl {pureClient with name := pureName, all := [pureName], type := pureType, value := pureProof}) none |
    throw <| IO.userError "strict pure callback proof rejected"
  let count ← replayStrict kernel #[checked, pair, pureName]
  IO.println s!"Replayed string traversal for congruent callbacks, pure steps, Option and Except with {count} declarations and zero axioms."

end OmegaChecks.InitBoundaries.StringTraversal
