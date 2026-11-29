module
public import Lean

public section

namespace OmegaChecks.InitBoundaries

namespace TwoWorlds

/-- Kripke implication on the chain `false ≤ true`. -/
def imp (p q : Bool → Prop) (w : Bool) : Prop := ∀ v, w ≤ v → p v → q v

def neg (p : Bool → Prop) : Bool → Prop := imp p (fun _ => False)

/-- The atom holds only at the leaf. Its valuation is persistent, and both double-negation
elimination and excluded middle fail at the root of this propositional Kripke model. -/
theorem countermodel :
    let p := fun w : Bool => w = true
    (∀ u v : Bool, u ≤ v → p u → p v) ∧
    ¬ imp (neg (neg p)) p false ∧ ¬ (p false ∨ neg p false) := by
  let p := fun w : Bool => w = true
  have reachesLeaf (w : Bool) : w ≤ true := fun _ => rfl
  have absent : ¬p false := fun h => nomatch h
  have nn : neg (neg p) false := fun v _ hn => hn true (reachesLeaf v) rfl
  exact ⟨fun _ _ le => le, fun h => absent (h false id nn),
    fun h => h.elim absent (fun hn => hn true (reachesLeaf false) rfl)⟩

end TwoWorlds

namespace ForkFrame

/-- The root is below both Boolean leaves, and each leaf reaches only itself. -/
def reaches (u v : Option Bool) : Prop := u = none ∨ u = v

def neg (p : Option Bool → Prop) (w : Option Bool) : Prop :=
  ∀ v, reaches w v → p v → False

/-- The atom holds at one leaf and its negation at the other. The root forces
neither its negation nor its double negation. -/
theorem countermodel :
    let p := fun w : Option Bool => w = some true
    (∀ w, reaches w w) ∧ (∀ u v w, reaches u v → reaches v w → reaches u w) ∧
    (∀ u v, reaches u v → p u → p v) ∧ ¬ (neg p none ∨ neg (neg p) none) := by
  let p := fun w : Option Bool => w = some true
  have no : neg p (some false) := fun v h hp => by
    rcases h with h | h
    · cases h
    · cases h; cases hp
  refine ⟨fun _ => Or.inr rfl, ?_, ?_, ?_⟩
  · intro u v w h k
    exact h.elim Or.inl fun e => e ▸ k
  · intro u v h hp
    rcases h with h | h
    · cases hp; cases h
    · exact h ▸ hp
  · exact fun h => h.elim (fun n => n (some true) (Or.inl rfl) rfl)
      (fun nn => nn (some false) (Or.inl rfl) no)

/-- Two sections of a varying set. Both names survive on the left branch and
the restriction to the right branch identifies them. -/
def restrictName (w : Option Bool) (name : Bool) : Bool :=
  w.elim name (fun leaf => bif leaf then false else name)

def equalAt (a b : Bool) (w : Option Bool) : Prop := restrictName w a = restrictName w b

private theorem equalityPersists {u v : Option Bool} (uv : reaches u v) (a b : Bool) :
    equalAt a b u → equalAt a b v := by
  rcases uv with h | h
  · cases h
    intro eq
    exact congrArg (restrictName v) eq
  · cases h
    exact id

/-- The two names are distinct at the root. At one leaf they coincide and at
the other their inequality persists. This refutes both strong and weak case
splitting for equality in this varying set. -/
theorem equalityCountermodel :
    (∀ u v, reaches u v → ∀ a b, equalAt a b u → equalAt a b v) ∧
    ¬ (equalAt false true none ∨ neg (equalAt false true) none) ∧
    ¬ (neg (equalAt false true) none ∨ neg (neg (equalAt false true)) none) := by
  let e := equalAt false true
  have distinct : ¬e none := fun eq => nomatch eq
  have identified : e (some true) := rfl
  have apart : neg e (some false) := by
    intro w h eq
    rcases h with h | h
    · cases h
    · cases h
      exact nomatch eq
  have nn : ¬neg e none := fun no => no (some true) (Or.inl rfl) identified
  exact ⟨fun _ _ => equalityPersists, fun h => h.elim distinct nn,
    fun h => h.elim nn (fun double => double (some false) (Or.inl rfl) apart)⟩

/-- The membership premise of the list case split holds at the root. Its right
disjunct also requires an inequality that remains valid at every later world. -/
theorem membershipCountermodel :
    restrictName none false ∈ [restrictName none true, restrictName none false] ∧
    ¬ (equalAt false true none ∨
      (neg (equalAt false true) none ∧ restrictName none false ∈ [restrictName none false])) := by
  exact ⟨.tail _ (.head _), fun h => equalityCountermodel.2.1 (h.imp_right And.left)⟩

/-- At the root the sought name occurs second. At the right leaf it also occurs
first. No decomposition chosen at the root can keep its prefix free of that name
through both restrictions. -/
theorem firstOccurrenceCountermodel :
    false ∈ [true, false] ∧
    ¬ ∃ before after : List Bool, [true, false] = before ++ false :: after ∧
      neg (fun w => restrictName w false ∈ before.map (restrictName w)) none := by
  refine ⟨.tail _ (.head _), ?_⟩
  rintro ⟨before, after, shape, absent⟩
  cases before with
  | nil => cases shape
  | cons b bs =>
    have head : true = b := (List.cons.inj shape).1
    cases head
    exact absent (some true) (.inl rfl) (.head _)

/-- At the left leaf the second name precedes the first, while the right leaf
identifies the names. The root has no strict edges. -/
def edge (w : Option Bool) (a b : Bool) : Prop :=
  w = some false ∧ a = true ∧ b = false

def lexAt (xs ys : List Bool) (w : Option Bool) : Prop :=
  List.Lex (edge w) (xs.map (restrictName w)) (ys.map (restrictName w))

private theorem mapLex {r s : Bool → Bool → Prop} (f : Bool → Bool)
    (preserves : ∀ a b, r a b → s (f a) (f b)) {xs ys : List Bool} (h : List.Lex r xs ys) :
    List.Lex s (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | rel h => exact .rel (preserves _ _ h)
  | cons _ ih => exact .cons ih

private theorem rootNames (xs : List Bool) : xs.map (restrictName none) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

/-- The order survives each restriction of the names to a later world. -/
theorem lexPersists {u v : Option Bool} (uv : reaches u v) (xs ys : List Bool) :
    lexAt xs ys u → lexAt xs ys v := by
  rcases uv with root | same
  · subst u
    intro h
    change List.Lex (edge none) (xs.map (restrictName none)) (ys.map (restrictName none)) at h
    rw [rootNames, rootNames] at h
    exact mapLex (restrictName v) (fun a b e => nomatch e.1) h
  · subst v
    exact id

/-- Opposite strict edges never occur above any one world. Nevertheless the two
list comparisons hold on different branches, refuting the pinned negative
disjunction for lexicographic order at the root. -/
theorem lexTotalCountermodel :
    (∀ w a b, neg (fun v => edge v (restrictName v a) (restrictName v b)) w ∨
      neg (fun v => edge v (restrictName v b) (restrictName v a)) w) ∧
    ¬ (neg (lexAt [false] [true, true]) none ∨ neg (lexAt [true, true] [false]) none) := by
  constructor
  · intro w a b
    cases a with
    | false =>
      left
      intro v _ ⟨ev, bad, _⟩
      cases ev
      exact Bool.noConfusion bad
    | true =>
      cases b with
      | false =>
        right
        intro v _ ⟨ev, bad, _⟩
        cases ev
        exact Bool.noConfusion bad
      | true =>
        left
        intro v _ ⟨ev, _, bad⟩
        cases ev
        exact Bool.noConfusion bad
  · have shorter : lexAt [false] [true, true] (some true) := List.Lex.cons List.Lex.nil
    have reverse : lexAt [true, true] [false] (some false) := List.Lex.rel ⟨rfl, rfl, rfl⟩
    exact fun claim => claim.elim (fun no => no (some true) (Or.inl rfl) shorter)
      (fun no => no (some false) (Or.inl rfl) reverse)

end ForkFrame

end OmegaChecks.InitBoundaries
