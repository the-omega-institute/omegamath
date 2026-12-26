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

Rings in which the conditions on idempotent elements fail: a commutative ring with four
idempotent elements, and the two-by-two matrices over the integers and over the field with two
elements, where idempotent elements are not central.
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

namespace AxisAffine

/-- If `e` and `f` are different elements with `e * f = f` and `f * e = e`, scaling every axis by
`e` and by `f` gives two idempotent maps with the same image. The image of their composite is the
intersection of their images, yet the maps do not commute. Both elements are idempotent as a
consequence of the two equations, by `RingOps.Laws.isIdempotent_of_mul_eq`. -/
theorem same_image_not_commuting {ι : Type v} {A : Type u} {relation : A → A → Prop}
    {R : RingOps A relation} (law : R.Laws) (axis : Nonempty ι) {e f : A}
    (ef : R.eqv (R.mul e f) f) (fe : R.eqv (R.mul f e) e) (ne : Not (R.eqv e f)) :
    let P := scale R ι e
    let Q := scale R ι f
    And (And (Idempotent R P) (Idempotent R Q))
      (And (SameRange R P Q)
        (And (∀ x, Iff (InRange R (comp R P Q) x) (And (InRange R P x) (InRange R Q x)))
          (Not (Same R (comp R P Q) (comp R Q P))))) :=
  let P := scale R ι e
  let Q := scale R ι f
  have hP : Idempotent R P := scale_idempotent law (law.isIdempotent_of_mul_eq ef fe)
  have hQ : Idempotent R Q := scale_idempotent law (law.isIdempotent_of_mul_eq fe ef)
  have PQ : Same R (comp R P Q) Q :=
    same_trans law (scale_comp law e f) (fun _ => And.intro ef (law.refl _))
  have QP : Same R (comp R Q P) P :=
    same_trans law (scale_comp law f e) (fun _ => And.intro fe (law.refl _))
  have same : SameRange R P Q := fun x => Iff.intro
    ((range_subset_iff law P hQ).mpr QP x) ((range_subset_iff law Q hP).mpr PQ x)
  And.intro (And.intro hP hQ) (And.intro same (And.intro
    (fun x => Iff.trans (inRange_iff_of_same law PQ x)
      (Iff.intro (fun h => And.intro ((same x).mpr h) h) And.right))
    (fun h => axis.elim (fun i =>
      ne (law.symm (law.symm_trans ef (law.trans (h i).left fe)))))))

end AxisAffine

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
  AxisAffine.same_image_not_commuting ringLaws axis rfl rfl straight_ne_oblique

end Mat2

/-- A two-by-two matrix over the field with two elements, by rows. -/
structure F2Matrix : Type where
  a : F2
  b : F2
  c : F2
  d : F2

namespace F2Matrix

/-- Matrices with equal entries are equal. -/
theorem ext {A B : F2Matrix} (a : Eq A.a B.a) (b : Eq A.b B.b) (c : Eq A.c B.c)
    (d : Eq A.d B.d) : Eq A B :=
  (Eq.map₂ (fun x y => mk x y A.c A.d) a b).trans (Eq.map₂ (mk B.a B.b) c d)

/-- The product of a row and a column. -/
def dot (a b c d : F2) : F2 := (a.mul c).add (b.mul d)

/-- The two-by-two matrices over the field with two elements, with the matrix operations. -/
def ring : RingOps F2Matrix Eq :=
  ⟨Bool.rec ⟨.zero, .zero, .zero, .zero⟩ ⟨.one, .zero, .zero, .one⟩,
    fun A B => ⟨A.a.add B.a, A.b.add B.b, A.c.add B.c, A.d.add B.d⟩,
    fun A B => ⟨dot A.a A.b B.a B.c, dot A.a A.b B.b B.d,
      dot A.c A.d B.a B.c, dot A.c A.d B.b B.d⟩,
    fun A => ⟨A.a.neg, A.b.neg, A.c.neg, A.d.neg⟩⟩

private theorem dot_assoc (a b c d e f g h : F2) :
    Eq (dot (dot a b c e) (dot a b d f) g h) (dot a b (dot c d g h) (dot e f g h)) :=
  have left := Eq.map₂ F2.add
    ((F2.ringLaws.add_mul (a.mul c) (b.mul e) g).trans
      (Eq.map₂ F2.add (F2.mul_assoc a c g) (F2.mul_assoc b e g)))
    ((F2.ringLaws.add_mul (a.mul d) (b.mul f) h).trans
      (Eq.map₂ F2.add (F2.mul_assoc a d h) (F2.mul_assoc b f h)))
  have right := Eq.map₂ F2.add
    (F2.mul_add a (c.mul g) (d.mul h)) (F2.mul_add b (e.mul g) (f.mul h))
  left.trans ((F2.ringLaws.add_add_add_comm _ _ _ _).trans right.symm)

private theorem dot_add (a b c d e f : F2) :
    Eq (dot a b (c.add e) (d.add f)) ((dot a b c d).add (dot a b e f)) :=
  (Eq.map₂ F2.add (F2.mul_add a c e) (F2.mul_add b d f)).trans
    (F2.ringLaws.add_add_add_comm _ _ _ _)

private theorem add_dot (a b c d e f : F2) :
    Eq (dot (a.add c) (b.add d) e f) ((dot a b e f).add (dot c d e f)) :=
  (Eq.map₂ F2.add (F2.ringLaws.add_mul a c e) (F2.ringLaws.add_mul b d f)).trans
    (F2.ringLaws.add_add_add_comm _ _ _ _)

private theorem dot_left (a b : F2) : Eq (dot a b .one .zero) a :=
  (Eq.map₂ F2.add (F2.mul_one a) (F2.mul_zero b)).trans (F2.add_zero a)

private theorem dot_right (a b : F2) : Eq (dot a b .zero .one) b :=
  Eq.map₂ F2.add (F2.mul_zero a) (F2.mul_one b)

/-- Two-by-two matrices over the field with two elements satisfy the ring laws. -/
theorem ringLaws : ring.Laws :=
  And.intro (And.intro Eq.refl (And.intro (fun _ _ h => h.symm) (fun _ _ _ h g => h.trans g)))
    (And.intro (And.intro (fun _ _ _ _ h g => Eq.map₂ ring.add h g)
        (fun _ _ _ _ h g => Eq.map₂ ring.mul h g))
      (And.intro (And.intro
          (fun A B => ext (F2.add_comm A.a B.a) (F2.add_comm A.b B.b) (F2.add_comm A.c B.c)
            (F2.add_comm A.d B.d))
          (And.intro (fun A B C => ext (F2.add_assoc A.a B.a C.a) (F2.add_assoc A.b B.b C.b)
              (F2.add_assoc A.c B.c C.c) (F2.add_assoc A.d B.d C.d))
            (And.intro (fun A => ext (F2.add_zero A.a) (F2.add_zero A.b) (F2.add_zero A.c)
                (F2.add_zero A.d))
              (fun A => ext (F2.add_self A.a) (F2.add_self A.b) (F2.add_self A.c)
                (F2.add_self A.d)))))
        (And.intro (And.intro
            (fun A B C => ext (dot_assoc A.a A.b B.a B.b B.c B.d C.a C.c)
              (dot_assoc A.a A.b B.a B.b B.c B.d C.b C.d)
              (dot_assoc A.c A.d B.a B.b B.c B.d C.a C.c)
              (dot_assoc A.c A.d B.a B.b B.c B.d C.b C.d))
            (And.intro (fun A => ext (F2.add_zero A.a) (F2.add_zero A.b) rfl rfl)
              (fun A => ext (dot_left A.a A.b) (dot_right A.a A.b) (dot_left A.c A.d)
                (dot_right A.c A.d))))
          (And.intro
            (fun A B C => ext (dot_add A.a A.b B.a B.c C.a C.c)
              (dot_add A.a A.b B.b B.d C.b C.d) (dot_add A.c A.d B.a B.c C.a C.c)
              (dot_add A.c A.d B.b B.d C.b C.d))
            (fun A B C => ext (add_dot A.a A.b B.a B.b C.a C.c)
              (add_dot A.a A.b B.a B.b C.b C.d) (add_dot A.c A.d B.c B.d C.a C.c)
              (add_dot A.c A.d B.c B.d C.b C.d))))))

/-- The projection onto the first coordinate axis along the second. -/
def straight : F2Matrix := ⟨.one, .zero, .zero, .zero⟩

/-- The projection onto the first coordinate axis along the diagonal. -/
def oblique : F2Matrix := ⟨.one, .one, .zero, .zero⟩

/-- The two projections onto the first coordinate axis are different. -/
theorem straight_ne_oblique : Not (Eq straight oblique) :=
  fun h => F2.zero_ne_one (congrArg b h)

/-- Idempotent matrices over the field with two elements are not central. -/
theorem not_centralIdempotents : Not ring.CentralIdempotents := fun h =>
  straight_ne_oblique (h straight rfl oblique).symm

/-- Over the two-by-two matrices with entries in the field with two elements, scaling every axis
by the two projections gives two idempotent maps with the same image. The image of their
composite is the intersection of their images, yet the maps do not commute. -/
theorem same_image_not_commuting {ι : Type v} (axis : Nonempty ι) :
    let P := AxisAffine.scale ring ι straight
    let Q := AxisAffine.scale ring ι oblique
    And (And (AxisAffine.Idempotent ring P) (AxisAffine.Idempotent ring Q))
      (And (AxisAffine.SameRange ring P Q)
        (And (∀ x, Iff (AxisAffine.InRange ring (AxisAffine.comp ring P Q) x)
            (And (AxisAffine.InRange ring P x) (AxisAffine.InRange ring Q x)))
          (Not (AxisAffine.Same ring (AxisAffine.comp ring P Q)
            (AxisAffine.comp ring Q P))))) :=
  AxisAffine.same_image_not_commuting ringLaws axis rfl rfl straight_ne_oblique

end F2Matrix
end Omega
