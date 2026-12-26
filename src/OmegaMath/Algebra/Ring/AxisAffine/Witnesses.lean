/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Through
public import OmegaMath.Algebra.Ring.AxisAffine.Flats
public import OmegaMath.Algebra.SmallField.F2
public import OmegaMath.Matrix.Mat2

/-!
Omega original.

Two rings in which the conditions on idempotent elements fail: a commutative ring with four
idempotent elements, and the two-by-two integer matrices, where idempotent elements are not
central.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- Pairs of elements of the field with two elements. -/
structure F2Pair : Type where
  left : F2
  right : F2

namespace F2Pair

/-- Pairs with equal entries are equal. -/
theorem ext {a b : F2Pair} (h : Eq a.left b.left) (g : Eq a.right b.right) : Eq a b :=
  Eq.map₂ mk h g

/-- The commutative ring operations on pairs, entry by entry. -/
def ring : CommRingOps F2Pair Eq :=
  ⟨Bool.rec ⟨.zero, .zero⟩ ⟨.one, .one⟩,
    fun a b => ⟨a.left.add b.left, a.right.add b.right⟩,
    fun a b => ⟨a.left.mul b.left, a.right.mul b.right⟩,
    fun a => ⟨a.left.neg, a.right.neg⟩⟩

/-- Pairs satisfy the commutative ring laws. -/
theorem ringLaws : ring.Laws :=
  CommRingOps.Laws.intro (r := ring) Eq.refl Eq.symm Eq.trans (Eq.map₂ ring.add)
    (Eq.map₂ ring.mul) (congrArg ring.neg)
    (fun a b => ext (F2.add_comm a.left b.left) (F2.add_comm a.right b.right))
    (fun a b c => ext (F2.add_assoc a.left b.left c.left)
      (F2.add_assoc a.right b.right c.right))
    (fun a => ext (F2.add_zero a.left) (F2.add_zero a.right))
    (fun a => ext (F2.add_self a.left) (F2.add_self a.right))
    (fun a b => ext (F2.mul_comm a.left b.left) (F2.mul_comm a.right b.right))
    (fun a b c => ext (F2.mul_assoc a.left b.left c.left)
      (F2.mul_assoc a.right b.right c.right))
    (fun a => ext (F2.mul_one a.left) (F2.mul_one a.right))
    (fun a => ext (F2.mul_zero a.left) (F2.mul_zero a.right))
    (fun a b c => ext (F2.mul_add a.left b.left c.left)
      (F2.mul_add a.right b.right c.right))

/-- Every pair is idempotent. -/
theorem isIdempotent (a : F2Pair) : ring.toRingOps.IsIdempotent a :=
  ext (F2.mul_self a.left) (F2.mul_self a.right)

/-- This commutative ring has an idempotent element other than zero and one. -/
theorem not_onlyTrivialIdempotents : Not ring.toRingOps.OnlyTrivialIdempotents := fun h =>
  Or.elim (h ⟨.one, .zero⟩ (isIdempotent _))
    (fun zero => F2.zero_ne_one (congrArg left zero).symm)
    (fun one => F2.zero_ne_one (congrArg right one))

/-- Over this commutative ring the keep-or-pin description of idempotent maps fails, for any
nonempty family of axes. -/
theorem not_keep_or_pin {ι : Type v} (axis : Nonempty ι) :
    Not (∀ P : AxisAffine ι F2Pair, Iff (AxisAffine.Idempotent ring.toRingOps P)
      (∀ i, Or (And (Eq (P.mult i) ring.one) (Eq (P.shift i) ring.zero))
        (Eq (P.mult i) ring.zero))) :=
  fun h => not_onlyTrivialIdempotents
    ((AxisAffine.keep_or_pin_iff ringLaws.toRingLaws axis).mp h)

/-- Over this commutative ring the images of idempotent maps are not the coordinate flats, for
any nonempty family of axes. -/
theorem not_rangeBijOnFlats {ι : Type v} (axis : Nonempty ι) :
    Not (AxisAffine.RangeBijOnFlats ring.toRingOps ι) := fun h =>
  axis.elim (fun i => not_onlyTrivialIdempotents (fun e he =>
    Exists.elim ((AxisAffine.range_bijOn_axis_flats_iff_marked ringLaws.toRingLaws).mp h
      (fun _ => e) (fun _ => he)) (fun J split =>
        Bool.rec (motive := fun b => Eq (J i) b → Or (Eq e ring.zero) (Eq e ring.one))
          (fun no => Or.inr ((split i).right no)) (fun yes => Or.inl ((split i).left yes))
          (J i) rfl)))

end F2Pair

namespace Mat2

/-- The two-by-two integer matrices as a ring. -/
def ring : RingOps Mat2 Eq := ⟨Bool.rec zero one, add, mul, neg⟩

/-- Two-by-two integer matrices satisfy the ring laws. -/
theorem ringLaws : ring.Laws :=
  And.intro (And.intro Eq.refl (And.intro (fun _ _ h => h.symm) (fun _ _ _ h g => h.trans g)))
    (And.intro (And.intro (fun _ _ _ _ h g => Eq.map₂ add h g)
        (fun _ _ _ _ h g => Eq.map₂ mul h g))
      (And.intro (And.intro add_comm (And.intro add_assoc (And.intro add_zero add_right_neg)))
        (And.intro (And.intro mul_assoc (And.intro one_mul mul_one))
          (And.intro mul_add add_mul))))

/-- The projection onto the first coordinate axis along the second. -/
def straight : Mat2 := ⟨Int.one, Int.zero, Int.zero, Int.zero⟩

/-- The projection onto the first coordinate axis along the diagonal direction `(1, -1)`. -/
def oblique : Mat2 := ⟨Int.one, Int.one, Int.zero, Int.zero⟩

/-- The two projections onto the first coordinate axis are different. -/
theorem straight_ne_oblique : Not (Eq straight oblique) :=
  have zero_ne_one : Not (Eq Int.zero Int.one) := fun h =>
    Eq.subst (motive := fun n : Int => Int.rec (motive := fun _ => Prop)
      (fun k => Nat.rec (motive := fun _ => Prop) True (fun _ _ => False) k)
      (fun _ => False) n) h True.intro
  fun h => zero_ne_one (congrArg b h)

/-- Idempotent integer matrices are not central. -/
theorem not_centralIdempotents : Not ring.CentralIdempotents := fun h =>
  straight_ne_oblique (h straight rfl oblique).symm

/-- Over the two-by-two integer matrices, scaling every axis by the two projections gives two
idempotent maps with the same image. The image of their composite is the intersection of
their images, yet the maps do not commute. So the hypothesis of the commutation criterion
that the multipliers commute cannot be dropped. -/
theorem same_image_not_commuting {ι : Type v} (axis : Nonempty ι) :
    let P := AxisAffine.scale ring ι straight
    let Q := AxisAffine.scale ring ι oblique
    And (And (AxisAffine.Idempotent ring P) (AxisAffine.Idempotent ring Q))
      (And (AxisAffine.SameRange ring P Q)
        (And (∀ x, Iff (AxisAffine.InRange ring (AxisAffine.comp ring P Q) x)
            (And (AxisAffine.InRange ring P x) (AxisAffine.InRange ring Q x)))
          (Not (AxisAffine.Same ring (AxisAffine.comp ring P Q)
            (AxisAffine.comp ring Q P))))) :=
  let P := AxisAffine.scale ring ι straight
  let Q := AxisAffine.scale ring ι oblique
  have hP : AxisAffine.Idempotent ring P := AxisAffine.scale_idempotent ringLaws rfl
  have hQ : AxisAffine.Idempotent ring Q := AxisAffine.scale_idempotent ringLaws rfl
  have PQ : AxisAffine.Same ring (AxisAffine.comp ring P Q) Q := fun _ => And.intro rfl rfl
  have QP : AxisAffine.Same ring (AxisAffine.comp ring Q P) P := fun _ => And.intro rfl rfl
  have same : AxisAffine.SameRange ring P Q := fun x => Iff.intro
    ((AxisAffine.range_subset_iff ringLaws P hQ).mpr QP x)
    ((AxisAffine.range_subset_iff ringLaws Q hP).mpr PQ x)
  And.intro (And.intro hP hQ) (And.intro same (And.intro
    (fun x => Iff.trans (AxisAffine.inRange_iff_of_same ringLaws PQ x)
      (Iff.intro (fun h => And.intro ((same x).mpr h) h) And.right))
    (fun h => axis.elim (fun i => straight_ne_oblique (h i).left.symm))))

end Mat2
end Omega
