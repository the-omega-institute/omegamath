module
public import Init.Data.Nat.Lemmas

/-! The Boolean output functions determine the bounded decision procedures. -/

public section
namespace OmegaChecks.InitBoundaries.BoundedDecisions

universe u
variable {X : Type u} {P : X → Prop}

/-- Equality of Boolean functions determines the entire dependent decision function. -/
theorem decisionsIffTests (d e : ∀ x, Decidable (P x)) :
    d = e ↔ (fun x => (d x).decide) = (fun x => (e x).decide) := by
  refine ⟨fun h => congrArg (fun k x => (k x : Decidable (P x)).decide) h, ?_⟩
  intro equal
  let Graph := { b : X → Bool // ∀ x, (b x).Reflects (P x) }
  let pack (k : ∀ x, Decidable (P x)) : Graph := ⟨fun x => (k x).decide, fun x => (k x).reflects_decide⟩
  let unpack (g : Graph) (x : X) : Decidable (P x) := ⟨g.val x, g.property x⟩
  exact congrArg unpack (show pack d = pack e from Subtype.ext equal)

/-- A bounded dependent predicate together with all decisions the caller supplies. -/
structure BoundedInput where
  n : Nat
  pred : ∀ k, k < n → Prop
  decideAt : ∀ k h, Decidable (pred k h)

/-- An ordinary predicate, its decisions, and the end of the search interval. -/
structure SearchInput where
  pred : Nat → Prop
  decideAt : DecidablePred pred
  n : Nat

abbrev AllProcedure := (n : Nat) → (p : ∀ k, k < n → Prop) →
  [∀ k h, Decidable (p k h)] → Decidable (∀ k h, p k h)
abbrev ExistsProcedure := {p : Nat → Prop} → [DecidablePred p] →
  (n : Nat) → Decidable (∃ m, m < n ∧ p m)
abbrev DepExistsProcedure := {k : Nat} → {p : (m : Nat) → m < k → Prop} →
  [∀ m h, Decidable (p m h)] → Decidable (∃ m, ∃ h : m < k, p m h)

def allTest (d : AllProcedure) (i : BoundedInput) : Bool := (@d i.n i.pred i.decideAt).decide
def existsTest (d : ExistsProcedure) (i : SearchInput) : Bool := (@d i.pred i.decideAt i.n).decide
def depExistsTest (d : DepExistsProcedure) (i : BoundedInput) : Bool := (@d i.n i.pred i.decideAt).decide

theorem allIff (d e : AllProcedure) : d = e ↔ allTest d = allTest e := by
  refine ⟨congrArg allTest, fun h => ?_⟩
  let read (k : AllProcedure) (i : BoundedInput) := @k i.n i.pred i.decideAt
  exact congrArg (fun z n p inst => z (BoundedInput.mk n p inst)) ((decisionsIffTests (read d) (read e)).mpr h)

theorem existsIff (d e : ExistsProcedure) : @d = @e ↔ existsTest @d = existsTest @e := by
  refine ⟨congrArg existsTest, fun h => ?_⟩
  let read (k : ExistsProcedure) (i : SearchInput) := @k i.pred i.decideAt i.n
  exact congrArg (fun z p inst n => z (SearchInput.mk p inst n)) ((decisionsIffTests (read @d) (read @e)).mpr h)

theorem depExistsIff (d e : DepExistsProcedure) : @d = @e ↔ depExistsTest @d = depExistsTest @e := by
  refine ⟨congrArg depExistsTest, fun h => ?_⟩
  let read (k : DepExistsProcedure) (i : BoundedInput) := @k i.n i.pred i.decideAt
  exact congrArg (fun z n p inst => z (BoundedInput.mk n p inst)) ((decisionsIffTests (read @d) (read @e)).mpr h)

example : (type_of% @Nat.decidableBallLT_eq_decidableBallLTTR) ↔
    allTest @Nat.decidableBallLT = allTest @Nat.decidableBallLTTR := allIff _ _
example : (type_of% @Nat.decidableExistsLT_eq_decidableExistsLTTR) ↔
    existsTest @Nat.decidableExistsLT = existsTest @Nat.decidableExistsLTTR := existsIff _ _
example : (type_of% @Nat.decidableExistsLT'_eq_decidableExistsLT'TR) ↔
    depExistsTest @Nat.decidableExistsLT' = depExistsTest @Nat.decidableExistsLT'TR := depExistsIff _ _

end OmegaChecks.InitBoundaries.BoundedDecisions
