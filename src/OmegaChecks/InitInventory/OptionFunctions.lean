module
public import Init.Data.Option.Lemmas

/-! Whole-function identities of the option recursor. -/

public section
open Function
namespace OmegaChecks.InitBoundaries.OptionFunctions

universe u v

/-- The two branches of an option eliminator, in the order used by the pinned map. -/
def eliminate {α : Type u} {β : Sort v} (missing : β) (present : α → β) (x : Option α) : β :=
  match x with
  | some a => present a
  | none => missing

/-- A postcomposition can be moved into the two branches as an equality of functions. -/
def Postcompose : Prop := ∀ {α : Type u} {β : Sort v} (f : Option α → β),
  f ∘ eliminate none some = eliminate (f none) (f ∘ some)

/-- Two option observers agree as functions if they agree on absence and on the presence branch. -/
def BranchExt : Prop := ∀ {α : Type u} {β : Sort v} (f g : Option α → β),
  f none = g none → f ∘ some = g ∘ some → f = g

theorem mapIdIffRecursorIdentity : (type_of% @Option.map_id.{u}) ↔
    ∀ {α : Type u}, (eliminate none some : Option α → Option α) = id := Iff.rfl

theorem identityOfBranches (branches : BranchExt.{u,u+1}) : type_of% @Option.map_id.{u} := by
  intro α
  exact branches _ _ rfl rfl

theorem postcomposeOfBranches (branches : BranchExt.{u,v}) : Postcompose.{u,v} := by
  intro α β f
  exact branches _ _ rfl rfl

theorem branchesOfIdentityAndPostcompose (law : type_of% @Option.map_id.{u})
    (push : Postcompose.{u,v}) : BranchExt.{u,v} := by
  intro α β f g absent present
  have expand (k : Option α → β) : k = eliminate (k none) (k ∘ some) :=
    (congrArg (fun (r : Option α → Option α) => k ∘ r) (mapIdIffRecursorIdentity.mp law)).symm.trans (push k)
  exact (expand f).trans
    ((congrArg (fun b => eliminate b (f ∘ some)) absent).trans
      ((congrArg (eliminate (g none)) present).trans (expand g).symm))

theorem branchExtIff : BranchExt.{u,u+1} ↔ (type_of% @Option.map_id.{u}) ∧ Postcompose.{u,u+1} :=
  ⟨fun branches => ⟨identityOfBranches branches, postcomposeOfBranches branches⟩,
    fun ⟨law, push⟩ => branchesOfIdentityAndPostcompose law push⟩

/-- With postcomposition the map identity gives pointwise extensionality on a two-element domain. -/
theorem twoPointExt (law : type_of% @Option.map_id.{0}) (push : Postcompose.{0,v})
    {β : Sort v} (f g : Option Unit → β) (equal : ∀ x, f x = g x) : f = g := by
  refine branchesOfIdentityAndPostcompose law push f g (equal none) ?_
  exact congrArg (fun b (_ : Unit) => b) (equal (some ()))

theorem mapIdFunIff : (type_of% @Option.map_id_fun.{u}) ↔ (type_of% @Option.map_id.{u}) := Iff.rfl
theorem mapIdLambdaIff : (type_of% @Option.map_id_fun'.{u}) ↔ (type_of% @Option.map_id.{u}) := Iff.rfl

end OmegaChecks.InitBoundaries.OptionFunctions
