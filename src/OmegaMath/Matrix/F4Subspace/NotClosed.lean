/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Subspaces

/-!
Omega original.

The two words do not give operations on the forty-four chosen projections. Their value on two
chosen projections is a projection onto the right subspace, but it need not be the projection
chosen for that subspace, and the word for the sum can fail when one of its arguments is a value
of the word for the intersection.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

namespace Subspace

/-- The test whether a Boolean property holds for all forty-four subspaces. -/
def all (f : Subspace → Bool) : Bool :=
  (f .zero).and ((f .whole).and
    ((Line.all (fun l => f (.line l))).and (Line.all (fun l => f (.plane l)))))

/-- A property that passes the test holds for every subspace. -/
theorem of_all {f : Subspace → Bool} (h : Eq (all f) .true) (U : Subspace) : Eq (f U) .true :=
  have h₁ := (BinaryCochain.and_eq_true_iff _ _).mp h
  have h₂ := (BinaryCochain.and_eq_true_iff _ _).mp h₁.right
  have h₃ := (BinaryCochain.and_eq_true_iff _ _).mp h₂.right
  Subspace.rec (motive := fun U => Eq (f U) .true) h₁.left h₂.left
    (Line.of_all h₃.left) (Line.of_all h₃.right) U

/-- A matrix is not one of the forty-four chosen projections. -/
def Unchosen (X : M3) : Prop := ∀ U : Subspace, Not (Eq X U.projection)

private theorem unchosen_of_test {X : M3}
    (h : Eq (all (fun U => (beq X U.projection).not)) .true) : Unchosen X := fun U e =>
  Bool.ne_false_of_eq_true (of_all h U) (congrArg Bool.not ((beq_eq_true_iff _ _).mpr e))

/-- Two projections that fix each other's values have the same image. -/
theorem sameImage_of_mul {X Y : M3} (hXY : Eq (X.mul Y) Y) (hYX : Eq (Y.mul X) X) :
    SameImage X Y := fun _ =>
  Iff.intro
    (fun h => h.elim (fun u hu => Exists.intro (X.act u)
      ((mul_act Y X u).symm.trans ((congrArg (fun Z => act Z u) hYX).trans hu))))
    (fun h => h.elim (fun u hu => Exists.intro (Y.act u)
      ((mul_act X Y u).symm.trans ((congrArg (fun Z => act Z u) hXY).trans hu))))

/-- The chosen projection with rows `(0, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`. -/
def exampleP : Subspace := .plane (.first .zero .zero)

/-- The chosen projection with rows `(ω + 1, 1, ω)`, `(1, ω, 1)`, `(0, 0, 1)`. -/
def exampleQ : Subspace := .plane (.first .three .zero)

/-- The chosen projection with rows `(0, 0, 0)`, `(0, 0, 0)`, `(0, 0, 1)`. -/
def exampleR : Subspace := .line .third

/-- The entries of the three chosen projections used in the examples. -/
theorem example_projections :
    And (Eq exampleP.projection ⟨⟨.zero, .zero, .zero⟩, ⟨.zero, .one, .zero⟩,
        ⟨.zero, .zero, .one⟩⟩)
      (And (Eq exampleQ.projection ⟨⟨.three, .one, .two⟩, ⟨.one, .two, .one⟩,
        ⟨.zero, .zero, .one⟩⟩)
        (Eq exampleR.projection ⟨⟨.zero, .zero, .zero⟩, ⟨.zero, .zero, .zero⟩,
          ⟨.zero, .zero, .one⟩⟩)) :=
  And.intro rfl (And.intro rfl rfl)

/-- The word for the intersection can leave the chosen projections: for two of them its value is
a projection onto the intersection, here the line of `(0, 1, ω + 1)`, but it is none of the
forty-four chosen projections. -/
theorem meet_unchosen :
    let M := meet exampleP.projection exampleQ.projection
    And (ProjectsOntoMeet exampleP.projection exampleQ.projection M)
      (And (SameImage M (line (.second .three)).projection) (Unchosen M)) :=
  And.intro (meet_projects exampleP exampleQ)
    (And.intro (sameImage_of_mul rfl rfl) (unchosen_of_test rfl))

/-- The word for the sum can leave the chosen projections: for the chosen projections onto the
lines of `(1, 0, 0)` and `(1, 0, 1)` its value is a projection onto the sum, the plane of the
vectors with second coordinate zero, but it is none of the forty-four chosen projections. -/
theorem join_unchosen :
    let P := (line (.first .zero .zero)).projection
    let Q := (line (.first .zero .one)).projection
    And (ProjectsOntoSum P Q (join P Q))
      (And (SameImage (join P Q) (plane (.second .zero)).projection) (Unchosen (join P Q))) :=
  And.intro (join_projects (.line (.first .zero .zero)) (.line (.first .zero .one)))
    (And.intro (sameImage_of_mul rfl rfl) (unchosen_of_test rfl))

/-- The words cannot be nested without choosing again: for three chosen projections `P`, `Q`, `R`
the word for the sum of the value `M` of the word for the intersection of `P` and `Q` with `R`
is the identity matrix, although the images of `M` and `R` contain only vectors with first
coordinate zero. So it is a projection, but not onto the sum. -/
theorem join_meet_fails :
    let M := meet exampleP.projection exampleQ.projection
    let R := exampleR.projection
    And (Eq (join M R) .one)
      (And (∀ x y, InImage M x → InImage R y → Eq (x.add y).x .zero)
        (Not (ProjectsOntoSum M R (join M R)))) :=
  let M := meet exampleP.projection exampleQ.projection
  let R := exampleR.projection
  have flat {X : M3} (h : Eq X.row₁ .zero) {v : V3} (hv : InImage X v) : Eq v.x .zero :=
    hv.elim (fun u hu => (congrArg V3.x hu).symm.trans (congrArg (fun r => V3.pair r u) h))
  have sums (x y : V3) (hx : InImage M x) (hy : InImage R y) : Eq (x.add y).x .zero :=
    Eq.map₂ F4.add (flat rfl hx) (flat rfl hy)
  And.intro rfl (And.intro sums (fun h =>
    ((h.right V3.e₁).mp (Exists.intro V3.e₁ rfl)).elim (fun x hx => hx.elim (fun y hy =>
      F4.zero_ne_one ((sums x y hy.left hy.right.left).symm.trans
        (congrArg V3.x hy.right.right).symm)))))

end Subspace
end Omega.F4Subspace
