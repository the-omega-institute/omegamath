module
public import Lean
import all OmegaChecks.InitInventory.TransformerLaws
import all OmegaChecks.InitInventory.IteratorMapStep
import all OmegaChecks.InitInventory.Traversal
import all OmegaChecks.InitPort.LawfulLoop
public import Init.Data.Iterators.Lemmas.Consumers.Loop
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Iterators.Consumers.Monadic.Loop

/-! A finite loop can observe how a continuation is lifted from the identity monad. -/

public section
open Std Std.Iterators
namespace OmegaChecks.InitBoundaries.IteratorLoopLift
open TransformerLaws.MapAfterBind
open IteratorLoopCongruence
universe u v

/-- Binding keeps the two inputs to a mapped function distinct until a reader is observed. -/
@[instance_reducible] private def readerMonad (T : Type u) : Monad (Paired T) where
  pure a := diagonal fun _ => a
  bind := bindPair

private theorem readerLawful (T : Type u) : letI := readerMonad T; LawfulMonad (Paired T) := by
  letI := readerMonad T
  exact {
    map_const := rfl
    id_map := by intros; rfl
    comp_map := by intros; rfl
    map_pure := by intros; rfl
    pure_seq := by intro _ _ f x; obtain ⟨_, rfl⟩ := diagonalExists x; rfl
    seq_pure := by intros; rfl
    seqLeft_eq := by intros; rfl
    seqRight_eq := by intros; rfl
    seq_assoc := by intros; rfl
    bind_pure_comp := by intros; rfl
    bind_map := by intros; rfl
    pure_bind := by
      intro A B a k
      change diagonal (k a).val.2 = k a
      obtain ⟨r, hr⟩ := diagonalExists (k a)
      rw [hr]
      rfl
    bind_assoc := by intros; rfl
  }

@[instance_reducible] private def observing (T : Type u) :
    letI := itInst T
    letI := readerMonad T
    IteratorLoop State.{u} Id (Paired T) := by
  letI := itInst T
  letI := readerMonad T
  refine ⟨fun lift γ Pl it init k => diagonal (fun t => ?_)⟩
  cases active : it.internalState.down with
  | false => exact init
  | true =>
    have out : it.IsPlausibleIndirectOutput t :=
      .direct ⟨⟨⟨false⟩⟩, ⟨active, rfl⟩⟩
    -- The two lift implementations call the same continuation directly or through pure and bind.
    let effect := lift T _ (fun _ => k t out init) t
    exact ForInStep.casesOn (effect.val.1 t).val id id

private theorem endomorphisms (rule : type_of% @Std.Iter.forIn_eq_forIn_toIterM.{u,u})
    {T : Type u} {f g : T → T} (agree : ∀ x, f x = g x) : f = g := by
  letI := itInst T
  letI := finite T
  letI := readerMonad T
  letI := readerLawful T
  letI := observing T
  let it : Iter (α := State.{u}) T := ⟨⟨true⟩⟩
  let k (t : T) (_ : Option T) : Paired T (ForInStep (Option T)) :=
    ⟨(fun _ => .done (some (f t)), fun _ => .done (some (g t))),
      congrArg (fun y (_ : T) => ForInStep.done (some y)) (agree t)⟩
  have eq := rule (it := it) (init := (none : Option T)) (f := k)
  exact congrArg (fun z : Paired T (Option T) => fun t => (z.val.1 t).getD t) eq

theorem funextOfForIn (law : type_of% @Std.Iter.forIn_eq_forIn_toIterM.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (endomorphisms law)

theorem funextOfForIn' (rule : type_of% @Std.Iter.forIn'_eq_forIn'_toIterM.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := by
  apply funextOfForIn
  intro α β iterator finite m mon law loop γ it init f
  exact rule (it := it) (init := init) (f := fun b _ s => f b s)

private theorem foldEndomorphisms (rule : type_of% @Std.Iter.foldM_eq_foldM_toIterM.{u,u})
    {T : Type u} {f g : T → T} (agree : ∀ x, f x = g x) : f = g := by
  letI := itInst T
  letI := finite T
  letI := readerMonad T
  letI := readerLawful T
  letI := observing T
  let it : Iter (α := State.{u}) T := ⟨⟨true⟩⟩
  let k (_ : Option T) (t : T) : Paired T (Option T) :=
    ⟨(fun _ => some (f t), fun _ => some (g t)), congrArg (fun y (_ : T) => some y) (agree t)⟩
  have eq := rule (it := it) (init := (none : Option T)) (f := k)
  exact congrArg (fun z : Paired T (Option T) => fun t => (z.val.1 t).getD t) eq

theorem funextOfFold (law : type_of% @Std.Iter.foldM_eq_foldM_toIterM.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (foldEndomorphisms law)

namespace UnrestrictedLoop

-- Replace a named operation in a pinned signature before its arguments are supplied.
open Lean Meta Elab Term in
local elab "withOperation% " pat:term " replacing " name:ident " by " op:term : term => do
  let type ← elabType pat
  let original ← realizeGlobalConstNoOverloadWithInfo name
  let op ← elabTerm op none
  unless type.getUsedConstants.contains original do throwError "missing operation {original}"
  return type.replace fun term => if term.isConstOf original then some op else none

/-- Congruence needs only equality of the four arguments that change. -/
theorem congruence.{w,w',x,x'}
    (loop : type_of% @IterM.DefaultConsumers.forIn'.{w,w',x,x'}) :
    withOperation% (type_of% @IterM.DefaultConsumers.forIn'.congr_simp.{w,w',x,x'})
      replacing IterM.DefaultConsumers.forIn' by @loop := by
  intro m α β iter n mon lift lift' first γ pl it it' second init init' third P hp f g fourth
  cases first
  cases second
  cases third
  cases fourth
  rfl

@[instance_reducible] def instanceFromLoop.{w,w',x,x'}
    (loop : type_of% @IterM.DefaultConsumers.forIn'.{w,w',x,x'}) :
    type_of% @IteratorLoop.defaultImplementation.{w,w',x,x'} :=
  fun {_ _ _ _} _ _ => ⟨fun lift γ Pl it init f => loop lift γ Pl it init _ (fun _ h => h) f⟩

/-- The default instance projects the supplied operation at the iterator's output predicate. -/
theorem instanceEquation.{w,w',x,x'}
    (loop : type_of% @IterM.DefaultConsumers.forIn'.{w,w',x,x'}) :
    withOperation% (withOperation% (type_of% @IterM.DefaultConsumers.forIn_eq.{w,w',x,x'})
      replacing IterM.DefaultConsumers.forIn' by @loop)
      replacing IteratorLoop.defaultImplementation by (@instanceFromLoop.{w,w',x,x'} @loop) := by
  intros
  rfl

-- Supplying the pinned operation restores both original signatures at all four universes.
example : type_of% @IterM.DefaultConsumers.forIn'.congr_simp.{w,w',x,x'} :=
  congruence (@IterM.DefaultConsumers.forIn')
example : type_of% @IterM.DefaultConsumers.forIn_eq.{w,w',x,x'} :=
  instanceEquation (@IterM.DefaultConsumers.forIn')

end UnrestrictedLoop

namespace DefaultCongruence
open scoped IteratorStepLift

private abbrev State := ULift.{u} Unit

/-- Each reader input is the first output of its iterator. -/
@[instance_reducible] private def source (T : Type u) : Iterator State.{u} (ReaderM T) T where
  IsPlausibleStep _ s := match s with | .yield .. => True | _ => False
  step it t := .deflate ⟨.yield it t, trivial⟩

private abbrev Stops {T : Type u} (_ : T) (_ : Option T) (s : ForInStep (Option T)) :=
  match s with | .done _ => True | .yield _ => False

private theorem stopsWF {T : Type u} : letI := source T; IteratorLoop.WellFounded State.{u} (ReaderM T) Stops := by
  letI := source T
  constructor
  intro x
  apply Acc.intro
  intro y step
  rcases step with ⟨_, _, again⟩ | ⟨skip, _⟩
  · exact False.elim again
  · exact False.elim skip

private abbrev finish {T : Type u} (f : T → T) (t : T) (_ : True) (c : Option T) :
    ReaderM T {s // Stops t c s} := fun _ => ⟨.done (some (f t)), trivial⟩

private def observe {T : Type u} (f : T → T) : T → Option T :=
  letI := source T
  IterM.DefaultConsumers.forIn'.wf (n := ReaderM T) (fun _ _ k a t => k (a t) t) (Option T)
    Stops stopsWF (⟨⟨()⟩⟩ : IterM (α := State.{u}) (ReaderM T) T) none (fun _ => True) (fun _ _ => trivial) (finish f)

private theorem computes {T : Type u} (f : T → T) : observe f = fun t => some (f t) := by
  letI := source T
  have eq := IterM.DefaultConsumers.forIn'.wf.eq_def (n := ReaderM T) (fun _ _ k a t => k (a t) t) (Option T)
    Stops stopsWF (⟨⟨()⟩⟩ : IterM (α := State.{u}) (ReaderM T) T) none (fun _ => True) (fun _ _ => trivial) (finish f)
  dsimp only [IterM.step, Iterator.step, source] at eq
  exact cancelShrinks% eq

/-- The pinned congruence law with its termination witness made explicit at both calls. -/
abbrev Congruence.{w,w',x,x'} (loop : type_of% @IterM.DefaultConsumers.forIn'.wf.{w,w',x,x'}) :=
  ∀ {m : Type w → Type w'} {α β : Type w} [iter : Iterator α m β] {n : Type x → Type x'}
    [mon : Monad n] [LawfulMonad n] {lift : ∀ γ δ, (γ → n δ) → m γ → n δ} {γ : Type x}
    {it : IterM (α := α) m β} {init : γ} {P : β → Prop} {hp : ∀ b, it.IsPlausibleIndirectOutput b → P b}
    {Q : β → Prop} {hq : ∀ b, it.IsPlausibleIndirectOutput b → Q b} (Pl : β → γ → ForInStep γ → Prop)
    {f : (b : β) → P b → (c : γ) → n (Subtype (Pl b c))}
    {g : (b : β) → Q b → (c : γ) → n (Subtype (Pl b c))} (wf : IteratorLoop.WellFounded α m Pl),
    (∀ b c hP hQ, f b hP c = g b hQ c) →
    @loop m α β iter n mon lift γ Pl wf it init P hp f = @loop m α β iter n mon lift γ Pl wf it init Q hq g

open OmegaChecks.InitPort.LawfulLoop in
example : (type_of% @IterM.DefaultConsumers.forIn'_eq_forIn'.{w,w',x,x'}) =
    Congruence (@reference.{w,w',x,x'}) := rfl

private theorem endomorphisms (rule : Congruence (@IterM.DefaultConsumers.forIn'.wf.{u,u,u,u}))
    {T : Type u} {f g : T → T} (agree : ∀ t, f t = g t) : f = g := by
  letI := source T
  letI := (private_decl% MonadicTraversal.lawful) T
  have eq : observe f = observe g := @rule (ReaderM T) State.{u} T _ (ReaderM T) _ _
    (fun _ _ k a t => k (a t) t) _ ⟨⟨()⟩⟩ none _ (fun _ _ => trivial) _ (fun _ _ => trivial)
    Stops (finish f) (finish g) stopsWF (fun b c _ _ =>
      congrArg (fun w (_ : T) => (⟨.done (some w), trivial⟩ : Subtype (Stops b c))) (agree b))
  rw [computes, computes] at eq
  exact congrArg (fun z : T → Option T => fun t => (z t).getD t) eq

/-- Equality of the reader results yields dependent function extensionality. -/
theorem fromWellFounded (rule : Congruence (@IterM.DefaultConsumers.forIn'.wf.{max 1 u v,max 1 u v,max 1 u v,max 1 u v})) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (endomorphisms rule)

open OmegaChecks.InitPort.LawfulLoop in
/-- On the official backend, the termination premise identifies both calls with their well-founded implementations. -/
theorem fromPinned (rule : type_of% @IterM.DefaultConsumers.forIn'_eq_forIn'.{max 1 u v,max 1 u v,max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := by
  apply fromWellFounded
  change Congruence (@implementation.{max 1 u v,max 1 u v,max 1 u v,max 1 u v})
  rw [← agreement]
  exact @rule

end DefaultCongruence
end OmegaChecks.InitBoundaries.IteratorLoopLift
