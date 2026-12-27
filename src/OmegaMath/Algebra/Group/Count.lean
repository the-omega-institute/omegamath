/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Constructions
public import OmegaMath.Data.Enumeration.Count
public import OmegaMath.Data.Finite.Group

/-!
Omega original.

Counts of the constructions on commutative groups: isomorphic groups, functions compared on part
of the index type, and subgroups.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupOps

open FiniteCount

variable {A : Type u} {relation : A → A → Prop} {G : GroupOps A relation}

private theorem subtype_eq {I : Type v} {P : I → Prop} (a b : Subtype P) (e : Eq a.val b.val) :
    Eq a b :=
  Eq.rec (motive := fun y _ => ∀ q : P y, Eq a (Subtype.mk y q)) (fun _ => rfl) e b.property

/-- The comparison of a commutative group is an equivalence relation. -/
theorem CommLaws.equivalence (law : G.CommLaws) : Equivalence G.eqv :=
  Equivalence.mk law.refl law.symm law.trans

/-- Isomorphic groups have the same number of elements. -/
theorem IsIso.hasCard {B : Type v} {other : B → B → Prop} {H : GroupOps B other} {f : A → B}
    {g : B → A} (h : G.IsIso H f g) (law : G.CommLaws) (law' : H.CommLaws) {n : Nat}
    (count : HasCard G.eqv n) : HasCard H.eqv n :=
  count.of_bijection law.equivalence law'.equivalence (And.intro h.left h.right.right)

/-- If a group has `n` elements and `s` indices satisfy `P`, there are `n ^ s` functions into the
group up to agreement where `P` holds. -/
theorem CommLaws.hasCard_functionsOn (law : G.CommLaws) {I : Type v} (T : EqTest I)
    {P : I → Prop} {n s : Nat} (hP : HasCount (Eq (α := I)) P s) (hA : HasCard G.eqv n) :
    HasCard (G.functionsOn P).eqv (Nat.pow n s) :=
  (T.exists_test hP).elim (fun t same =>
    have number : HasNumbering (Eq (α := Subtype (fun i => Eq (t i) .true))) s :=
      ((hasNumbering_iff (withinEquivalence eqEquivalence _)).mpr (And.intro
        ((hasCard_subtype_iff eqEquivalence).mpr (hP.congr (fun i => (same i).symm)))
        (Exists.intro (fun a b => T.same a.val b.val) (fun a b => T.same_iff a.val b.val)))).congr
        (fun a b => Iff.intro (subtype_eq a b) (congrArg Subtype.val))
    have onTest : HasCard (G.functionsOn (fun i => Eq (t i) .true)).eqv (Nat.pow n s) :=
      HasCard.of_bijection (law.pointwise _).equivalence (law.functionsOn _).equivalence
        (HasCard.functions law.equivalence number hA)
        (IsBijection.inverse (And.intro (law.functionsOn_isIso t).left
          (law.functionsOn_isIso t).right.right))
    HasCard.of_bijection (law.functionsOn _).equivalence (law.functionsOn P).equivalence onTest
      (f := fun v => v) (g := fun v => v) (And.intro
        (And.intro (fun _ _ h i p => h i ((same i).mpr p)) (fun _ _ h i p => h i ((same i).mp p)))
        (And.intro (law.functionsOn _).refl (law.functionsOn P).refl)))

/-- A subgroup `Q` with `k` elements inside a subgroup `P` divides it: if there are `m` elements of
`P` up to differing by an element of `Q`, then `P` has `k * m` elements. -/
theorem CommLaws.hasCount_of_quotient (law : G.CommLaws) {P Q : A → Prop} (hP : G.IsSubgroup P)
    (hQ : G.IsSubgroup Q) {k m : Nat} (part : HasCount G.eqv (fun a => And (P a) (Q a)) k)
    (classes : HasCard ((G.subgroup P hP).quotient (fun a => Q a.val)).eqv m) :
    HasCount G.eqv P (Nat.mul k m) :=
  (hasCard_subtype_iff law.equivalence).mp
    ((law.subgroup P hP).left.hasCard_of_right_cosets (law.comap_subgroup hP hQ)
      (part.within law.equivalence) classes)

end Omega.GroupOps
