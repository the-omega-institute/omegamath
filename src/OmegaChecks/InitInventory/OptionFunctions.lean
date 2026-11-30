module
public import Init.Data.Option.Lemmas

/-! Whole-function identities of the option recursor. -/

public section
open Function
namespace OmegaChecks.InitBoundaries.OptionFunctions

universe u v w x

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

/-- The two arrows of any composable pair act identically to the other
two arrows of a commuting square, as whole option maps. -/
def MapSquares : Prop :=
  ∀ {α : Type u} {β : Type v} {δ : Type w} {γ : Type x}
    (f : α → β) (g : β → γ) (k : α → δ) (l : δ → γ),
    g ∘ f = l ∘ k → Option.map g ∘ Option.map f = Option.map l ∘ Option.map k

theorem mapSquaresOfComposition (left : type_of% @Option.map_comp_map.{u,v,x})
    (right : type_of% @Option.map_comp_map.{u,w,x}) : MapSquares.{u,v,w,x} := by
  intro α β δ γ f g k l commutes
  exact (left f g).trans ((congrArg Option.map commutes).trans (right k l).symm)

/-- Squares whose second path takes the identity on the source recover the entire
composition law when the strict option map of the identity acts as the identity. -/
theorem mapCompositionOfSquares (squares : MapSquares.{u,v,u,x})
    (identity : type_of% @Option.map_id_fun.{u}) : type_of% @Option.map_comp_map.{u,v,x} := by
  intro α β γ f g
  exact (squares f g id (g ∘ f) rfl).trans
    (congrArg (fun step => Option.map (g ∘ f) ∘ step) (@identity α))

/-- Complementing the presence flag twice leaves the complete observation unchanged. -/
def PresenceInvolution : Prop := ∀ {α : Type u},
  (fun x : Option α => !(!x.isSome)) = Option.isSome

theorem complementIffInvolution (forward : type_of% @Option.not_comp_isSome.{u}) :
    (type_of% @Option.not_comp_isNone.{u}) ↔ PresenceInvolution.{u} := by
  constructor
  · intro backward α
    exact (congrArg (fun read : Option α → Bool => Bool.not ∘ read) (@forward α)).trans (@backward α)
  · intro involution α
    exact (congrArg (fun read : Option α → Bool => Bool.not ∘ read) (@forward α)).symm.trans (@involution α)

/-- If the presence flag admits a section as a function, the option equation implies
double Boolean negation as a whole-function identity on that two-element domain. -/
theorem doubleNegationOfSection (law : PresenceInvolution.{u}) {α : Type u}
    (s : Bool → Option α) (sectionEq : Option.isSome ∘ s = id) : Bool.not ∘ Bool.not = id := by
  have restrict := congrArg (fun read : Option α → Bool => read ∘ s) (@law α)
  have precompose := congrArg (fun flag : Bool → Bool => (Bool.not ∘ Bool.not) ∘ flag) sectionEq
  exact precompose.symm.trans (restrict.trans sectionEq)

theorem mapIdFunIff : (type_of% @Option.map_id_fun.{u}) ↔ (type_of% @Option.map_id.{u}) := Iff.rfl
theorem mapIdLambdaIff : (type_of% @Option.map_id_fun'.{u}) ↔ (type_of% @Option.map_id.{u}) := Iff.rfl

/-- Function extensionality with Boolean codomain. -/
abbrev PredicateExt := ∀ {α : Type u} {p q : α → Bool}, (∀ a, p a = q a) → p = q

/-- The observer reads a Boolean gate's flag even with the payload and flag both variable. -/
abbrev GuardTag := ∀ {α : Type u},
  (fun z : Bool × α => (Option.guard (fun _ => z.1) z.2).isSome) = Prod.fst

private theorem tagAt {α : Type u} (tag : GuardTag.{u}) (p : α → Bool) :
    (fun x => (Option.guard p x).isSome) = p :=
  congrArg (fun read : Bool × α → Bool => fun a => read (p a, a)) (@tag α)

/-- The public guard congruence and the single flag observation together are equivalent
to Boolean-valued function extensionality at the same universe. -/
theorem guardEquivalence : PredicateExt.{u} ↔ (type_of% @Option.guard_congr.{u}) ∧ GuardTag.{u} := by
  constructor
  · intro ext
    constructor
    · intro α f g h
      exact congrArg Option.guard (ext h)
    · intro α
      apply ext
      intro ⟨flag, a⟩
      cases flag <;> rfl
  · intro ⟨guard, tag⟩ α p q h
    have observed := congrArg (fun f : α → Option α => fun a => (f a).isSome) (guard h)
    exact (tagAt tag p).symm.trans (observed.trans (tagAt tag q))

/-- Naturality for maps preserving a Boolean predicate at every input. -/
abbrev GuardNaturality := ∀ {α β : Type u} (p : α → Bool) (q : β → Bool)
  (f : α → β), (∀ a, p a = q (f a)) → Option.guard q ∘ f = Option.map f ∘ Option.guard p

/-- Taking the identity twice recovers guard congruence from naturality, even
without an equality between the entire option map of the identity and the identity. -/
theorem guardNaturalityIff : GuardNaturality.{u} ↔
    (type_of% @Option.guard_congr.{u}) ∧ (type_of% @Option.guard_comp.{u,u}) := by
  constructor
  · intro natural
    constructor
    · intro α p q h
      exact ((natural p p id (fun _ => rfl)).trans (natural p q id h).symm)
    · intro β α p f
      exact natural (p ∘ f) p f (fun _ => rfl)
  · intro ⟨guard, compose⟩ α β p q f h
    exact compose.trans (congrArg (fun test => Option.map f ∘ test) (guard h).symm)

end OmegaChecks.InitBoundaries.OptionFunctions
