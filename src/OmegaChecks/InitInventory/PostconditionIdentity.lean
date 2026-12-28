module
public import Init.Data.Iterators.PostconditionMonad
import all Init.Data.Iterators.PostconditionMonad
meta import OmegaChecks.InitInventory.Replay

public section
namespace OmegaChecks.InitBoundaries.PostconditionIdentity
open Std.Iterators

/-- An operation carries no values, so an arbitrary postcondition can be supplied without a proof of it. -/
private abbrev Silent (_ : Type) := Unit
private instance : Monad Silent where pure _ := (); bind _ _ := ()
private instance : LawfulMonad Silent := by
  exact {
    map_const := by intros; rfl
    id_map := by intros; rfl
    comp_map := by intros; rfl
    seqLeft_eq := by intros; rfl
    seqRight_eq := by intros; rfl
    pure_seq := by intros; rfl
    map_pure := by intros; rfl
    seq_pure := by intros; rfl
    seq_assoc := by intros; rfl
    bind_pure_comp := by intros; rfl
    bind_map := by intros; rfl
    pure_bind := by intros; rfl
    bind_assoc := by intros; rfl
  }

def RightIdentity := ∀ p : Prop, (∃ a : Unit, p ∧ a = ()) = p

theorem rightIdentity (law : type_of% (@PostconditionT.bind_pure.{0,0})) : RightIdentity := by
  intro p
  let x : PostconditionT Silent Unit := ⟨fun _ => p, ()⟩
  exact congrArg (fun (t : PostconditionT Silent Unit) => t.Property ()) (law (x := x))

def LeftIdentity := ∀ p : Prop, (∃ a : Unit, () = a ∧ p) = p

theorem leftIdentity (law : type_of% (@PostconditionT.pure_bind.{0,0})) : LeftIdentity := by
  intro p
  let f (_ : Unit) : PostconditionT Silent Unit := ⟨fun _ => p, ()⟩
  exact congrArg (fun (t : PostconditionT Silent Unit) => t.Property ()) (law (a := ()) (f := f))

theorem ofMonad (law : type_of% (@Std.Iterators.instLawfulMonadPostconditionT.{0,0})) : LeftIdentity := by
  intro p
  let f (_ : Unit) : PostconditionT Silent Unit := ⟨fun _ => p, ()⟩
  letI : LawfulMonad (PostconditionT Silent) := law
  exact congrArg (fun (t : PostconditionT Silent Unit) => t.Property ()) (pure_bind () f)

/-- Mapping a pure value identifies its image predicate with equality at that value. -/
def PureImage := ∀ p q : Prop, (∃ z : {r : Prop // p = r}, z.val = q) = (p = q)

theorem pureImage (law : type_of% (@PostconditionT.map_pure.{0,0})) : PureImage := by
  intro p q
  exact congrArg (fun (t : PostconditionT Silent Prop) => t.Property q) (law (f := id) (a := p))

/-- The map-to-bind law identifies an image over a subtype with a conjunction over its carrier. -/
def ImageBind := ∀ p : Prop, (∃ z : {_a : Unit // p}, z.val = ()) = (∃ a : Unit, p ∧ a = ())

theorem imageBind (law : type_of% (@PostconditionT.map_eq_pure_bind.{0,0})) : ImageBind := by
  intro p
  let x : PostconditionT Silent Unit := ⟨fun _ => p, ()⟩
  exact congrArg (fun (t : PostconditionT Silent Unit) => t.Property ()) (law (f := id) (x := x))

/-- Associativity identifies the two distinct nestings of existential postconditions. -/
def AssociatedPredicates := ∀ p q r : Prop,
  (∃ _ : Unit, (∃ _ : Unit, p ∧ q) ∧ r) = (∃ _ : Unit, p ∧ ∃ _ : Unit, q ∧ r)

theorem associatedPredicates (law : type_of% (@PostconditionT.bind_assoc.{0,0})) : AssociatedPredicates := by
  intro p q r
  let action (s : Prop) : PostconditionT Silent Unit := ⟨fun _ => s, ()⟩
  exact congrArg (fun (t : PostconditionT Silent Unit) => t.Property ())
    (law (x := action p) (f := fun _ => action q) (g := fun _ => action r))

section

universe u v
variable {m : Type u → Type v} [Monad m] [LawfulMonad m] {α β : Type u}
/-- Erasure commutes with bind when the outer operation respects pointwise equality of continuations. -/
theorem runBindOfCongruentOperation {x : PostconditionT m α} {f : α → PostconditionT m β}
    (respect : ∀ {B : Type u} {g h : Subtype x.Property → m B},
      (∀ a, g a = h a) → x.operation >>= g = x.operation >>= h) :
    (x.bind f).run = x.run >>= fun a => (f a).run := by
  let tag (a : Subtype x.Property) (b : Subtype (f a.val).Property) :
      Subtype (x.bind f).Property := ⟨b.val, a.val, a.property, b.property⟩
  let k (a : Subtype x.Property) := tag a <$> (f a.val).operation
  change Subtype.val <$> (x.operation >>= k) = (Subtype.val <$> x.operation) >>= _
  rw [← bind_pure_comp, bind_assoc, ← bind_pure_comp, bind_assoc]
  apply respect
  intro a
  rw [pure_bind, bind_pure_comp]
  exact (Functor.map_map (tag a) Subtype.val (f a.val).operation)

/-- A failed optional operation discards its callback, and a successful one invokes it once. -/
theorem runBindOption {x : PostconditionT Option α} {f : α → PostconditionT Option β} :
    (x >>= f).run = x.run >>= fun a => (f a).run := by
  rcases x with ⟨p, op⟩
  cases op with
  | none => rfl
  | some a =>
    dsimp only [PostconditionT.run, Bind.bind, PostconditionT.bind, Std.Iterators.instMonadPostconditionT,
      Functor.map, Option.map, Option.bind, instMonadOption]
    cases (f a.val).operation <;> rfl

end

open Lean Elab.Command in
run_cmd
  let official ← importModules #[{module := `Init}] {} (level := .private)
  discard <| replayBoundaryDependencies official (← getEnv) [``runBindOfCongruentOperation, ``runBindOption]

end OmegaChecks.InitBoundaries.PostconditionIdentity
