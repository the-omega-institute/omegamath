/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Finite.Search

/-!
Omega original.

Operators on the subsets of a type that reverse inclusion and undo themselves. A subset is a
Boolean membership function, and subsets are compared at every point. Such an operator is the
complement of the preimage under a unique involution of the points, and it fixes some subset
exactly when it sends no singleton to its complement.
-/

noncomputable section

@[expose] public section

namespace Omega.DeMorgan

open Omega Omega.FiniteCount

variable {X : Type u}

/-- Two subsets have the same members. -/
abbrev SameSet (S T : X → Bool) : Prop := Pointwise (Eq (α := Bool)) S T

/-- Every member of `S` is a member of `T`. -/
def Included (S T : X → Bool) : Prop := ∀ x, Eq (S x) .true → Eq (T x) .true

/-- The points outside `S`. -/
def compl (S : X → Bool) : X → Bool := fun x => Bool.not (S x)

/-- The subset `S` has the point `x` as its only member. -/
def IsSingleton (x : X) (S : X → Bool) : Prop := ∀ y, Iff (Eq (S y) .true) (Eq y x)

/-- The operator reverses inclusion. -/
def Antitone (k : (X → Bool) → X → Bool) : Prop := ∀ S T, Included S T → Included (k T) (k S)

/-- Applying the operator twice changes no subset. -/
def Involutive (k : (X → Bool) → X → Bool) : Prop := ∀ S, SameSet (k (k S)) S

/-- The operator sends every subset to the complement of its preimage under `s`. -/
def HasShape (k : (X → Bool) → X → Bool) (s : X → X) : Prop :=
  ∀ S, SameSet (k S) (compl (fun x => S (s x)))

private theorem clash {b : Bool} {C : Prop} (t : Eq b .true) (f : Eq b .false) : C :=
  False.elim (Bool.ne_false_of_eq_true t f)

section order

variable {k : (X → Bool) → X → Bool}

/-- For an order-reversing involution, `k S ⊆ T` implies `k T ⊆ S`. -/
theorem included_of_left (anti : Antitone k) (inv : Involutive k) {S T : X → Bool}
    (h : Included (k S) T) : Included (k T) S :=
  fun x e => (inv S x).symm.trans (anti _ _ h x e)

/-- For an order-reversing involution, `S ⊆ k T` implies `T ⊆ k S`. -/
theorem included_of_right (anti : Antitone k) (inv : Involutive k) {S T : X → Bool}
    (h : Included S (k T)) : Included T (k S) :=
  fun x e => anti _ _ h x ((inv T x).trans e)

private theorem all_included (anti : Antitone k) (inv : Involutive k) (T : X → Bool) :
    Included T (k (fun _ => .false)) :=
  included_of_right anti inv (fun _ e => clash e rfl)

private theorem included_all (anti : Antitone k) (inv : Involutive k) (S : X → Bool) :
    Included (k (fun _ => .true)) S :=
  included_of_left anti inv (fun _ _ => rfl)

end order

/-- An operator of this shape determines the map: at most one map of the points gives it, as soon
as every point has a singleton. -/
theorem HasShape.unique {k : (X → Bool) → X → Bool} {s t : X → X}
    (points : ∀ x : X, Exists (IsSingleton x)) (hs : HasShape k s) (ht : HasShape k t) (x : X) :
    Eq (t x) (s x) :=
  let ⟨S, single⟩ := points (s x)
  (single (t x)).mp (match Bool.eq_false_or_eq_true (S (t x)) with
    | .inl h => h
    | .inr h => clash (((ht S x).trans (congrArg Bool.not h)))
      ((hs S x).trans (congrArg Bool.not ((single (s x)).mpr rfl))))

/-- The complement of the preimage under an involution reverses inclusion and is an involution.
Nothing is assumed about the points. -/
theorem HasShape.antitone_involutive {k : (X → Bool) → X → Bool} {s : X → X}
    (hs : HasShape k s) (inv : ∀ x, Eq (s (s x)) x) : And (Antitone k) (Involutive k) :=
  ⟨fun S T sub x e => (hs S x).trans (match Bool.eq_false_or_eq_true (S (s x)) with
      | .inl h => clash ((hs T x).symm.trans e) (congrArg Bool.not (sub _ h))
      | .inr h => congrArg Bool.not h),
    fun S x => (hs (k S) x).trans ((congrArg Bool.not (hs S (s x))).trans
      ((bool_not_not _).trans (congrArg S (inv x))))⟩

private theorem exists_shape {k : (X → Bool) → X → Bool} {test : X → X → Bool}
    (ht : IsTest (Eq (α := X)) test) (select : Selects X X) (anti : Antitone k)
    (inv : Involutive k) : Exists fun s : X → X => And (∀ x, Eq (s (s x)) x) (HasShape k s) :=
  let single (x y : X) : Bool := test y x
  have self (x : X) : Eq (single x x) .true := (ht x x).mpr rfl
  let others (x : X) : X → Bool := compl (single x)
  have not_self (x : X) : Eq (others x x) .false := congrArg Bool.not (self x)
  have outside {x z : X} (h : Eq (single x z) .false) : Eq (others x z) .true :=
    congrArg Bool.not h
  let ⟨s, hs⟩ := select (fun x => k (others x)) (fun x none =>
    clash (included_of_left anti inv (S := others x) (T := fun _ => .false)
        (fun y e => clash e (none y)) x
        (all_included anti inv (fun _ => .true) x rfl)) (not_self x))
  have mem (S : X → Bool) (x : X) (h : Eq (S (s x)) .true) : Eq (k S x) .false :=
    match Bool.eq_false_or_eq_true (k S x) with
    | .inr f => f
    | .inl t =>
      let y := s x
      have inS : Included (single y) S := fun z e =>
        Eq.subst (motive := fun z => Eq (S z) .true) ((ht z y).mp e).symm h
      have atx : Eq (k (single y) x) .true := anti _ _ inS x t
      have rest : Included (others x) (k (single y)) :=
        included_of_right anti inv (fun z e =>
          Eq.subst (motive := fun z => Eq (k (others x) z) .true) ((ht z y).mp e).symm (hs x))
      have full : Included (fun _ => .true) (k (single y)) := fun z _ =>
        match Bool.eq_false_or_eq_true (single x z) with
        | .inl e => Eq.subst (motive := fun z => Eq (k (single y) z) .true)
            ((ht z x).mp e).symm atx
        | .inr f => rest z (outside f)
      clash (included_all anti inv (fun _ => .false) y
        (included_of_right anti inv full y (self y))) rfl
  have back (S : X → Bool) (x : X) (h : Eq (k S x) .false) : Eq (S (s x)) .true :=
    included_of_left anti inv (S := S) (T := others x) (fun z e =>
      match Bool.eq_false_or_eq_true (single x z) with
      | .inl i => clash e (Eq.subst (motive := fun z => Eq (k S z) .false) ((ht z x).mp i).symm h)
      | .inr f => outside f) (s x) (hs x)
  have shape : HasShape k s := fun S x => match Bool.eq_false_or_eq_true (S (s x)) with
    | .inl h => (mem S x h).trans (congrArg Bool.not h).symm
    | .inr h => match Bool.eq_false_or_eq_true (k S x) with
      | .inl t => t.trans (congrArg Bool.not h).symm
      | .inr f => clash (back S x f) h
  ⟨s, fun x => (ht (s (s x)) x).mp (((bool_not_not _).symm.trans
      ((congrArg Bool.not (shape (single x) (s x))).symm.trans
        ((shape (k (single x)) x).symm.trans (inv (single x) x)))).trans (self x)), shape⟩

/-- **The shape of an order-reversing involution, whenever points can be selected.** Let `X` have a
Boolean equality test, and let a function pick a true entry in every row of a Boolean table on `X`
that has no row false everywhere. An operator on the Boolean subsets of `X` reverses inclusion and
is an involution if and only if it sends every subset to the complement of its preimage under an
involution of `X`; the formula then determines the map at every point. Finite types satisfy both
hypotheses. For other types they have to be supplied; with choice and excluded middle every type
satisfies them, and Boolean subsets are all subsets. -/
theorem antitone_involutive_iff_of_selects {test : X → X → Bool}
    (ht : IsTest (Eq (α := X)) test) (select : Selects X X) (k : (X → Bool) → X → Bool) :
    Iff (And (Antitone k) (Involutive k))
      (Exists fun s : X → X => And (∀ x, Eq (s (s x)) x) (And (HasShape k s)
        (∀ t : X → X, HasShape k t → ∀ x, Eq (t x) (s x)))) :=
  ⟨fun h =>
      let ⟨s, inv, hs⟩ := exists_shape ht select h.left h.right
      ⟨s, inv, hs, fun _ g => HasShape.unique (fun x => ⟨fun y => test y x, fun y => ht y x⟩) hs g⟩,
    fun ⟨_, inv, hs, _⟩ => hs.antitone_involutive inv⟩

/-- **The shape of an order-reversing involution of a finite power set.** Let `X` be finite with a
Boolean equality test. An operator on the Boolean subsets of `X` reverses inclusion and is an
involution if and only if it sends every subset to the complement of its preimage under an
involution of `X`; the formula then determines the map at every point. Subsets are Boolean because
for propositional subsets of a one-point type the statement is equivalent to excluded middle. The
proof uses finiteness to select points; finiteness is not claimed to be necessary. -/
theorem antitone_involutive_iff {n : Nat} (hX : HasNumbering (Eq (α := X)) n)
    (k : (X → Bool) → X → Bool) :
    Iff (And (Antitone k) (Involutive k))
      (Exists fun s : X → X => And (∀ x, Eq (s (s x)) x) (And (HasShape k s)
        (∀ t : X → X, HasShape k t → ∀ x, Eq (t x) (s x)))) :=
  let ⟨card, _, ht⟩ := (hasNumbering_iff eqEquivalence).mp hX
  antitone_involutive_iff_of_selects ht (card.selects (hX.axisChoice X)) k

end Omega.DeMorgan
