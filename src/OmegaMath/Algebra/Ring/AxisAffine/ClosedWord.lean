/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Absorption
public import OmegaMath.Algebra.Ring.AxisAffine.Regular

/-!
Omega original.

The 4096 words as axiswise affine maps over the field with four elements and three axes. The
general theorems then give the laws of idempotent words and describe their images.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace F4

/-- The field with four elements satisfies the ring laws. -/
theorem toRingLaws : ring.toRingOps.Laws := ringLaws.toRingLaws

/-- Zero and one are the only idempotent elements of the field with four elements. -/
theorem onlyTrivialIdempotents : ring.toRingOps.OnlyTrivialIdempotents :=
  fun e => (mul_self_eq_self_iff e).mp

/-- Idempotent elements of the field with four elements are central. -/
theorem centralIdempotents : ring.toRingOps.CentralIdempotents :=
  toRingLaws.centralIdempotents_of_onlyTrivial onlyTrivialIdempotents

end F4

namespace ClosedWord

/-- Choices on the three axes can be made at once. -/
theorem Axis.axisChoice (B : Type w) : AxisChoice Axis B := fun _ h =>
  Exists.elim (h .first) (fun a ha => Exists.elim (h .second) (fun b hb =>
    Exists.elim (h .third) (fun c hc =>
      Exists.intro (Axis.rec a b c) (Axis.rec ha hb hc))))

/-- The vector with given values on the three axes. -/
def Point.ofFun (f : Axis → F4) : Point := ⟨f .first, f .second, f .third⟩

/-- The vector built from a function has the values of the function. -/
theorem Point.get_ofFun (f : Axis → F4) (i : Axis) : Eq ((Point.ofFun f).get i) (f i) :=
  Axis.rec rfl rfl rfl i

namespace Word

/-- The axiswise affine map of a word. -/
def toAxisAffine (P : Word) : AxisAffine Axis F4 := ⟨P.mult.get, P.shift.get⟩

/-- The word of an axiswise affine map on three axes. -/
def ofAxisAffine (P : AxisAffine Axis F4) : Word := ⟨.ofFun P.mult, .ofFun P.shift⟩

/-- Every axiswise affine map on three axes is the map of a word. -/
theorem toAxisAffine_ofAxisAffine (P : AxisAffine Axis F4) :
    AxisAffine.Same F4.ring.toRingOps (toAxisAffine (ofAxisAffine P)) P := fun i =>
  And.intro (Point.get_ofFun P.mult i) (Point.get_ofFun P.shift i)

/-- Two words are equal exactly when their axiswise affine maps are. -/
theorem same_toAxisAffine_iff (P Q : Word) :
    Iff (AxisAffine.Same F4.ring.toRingOps P.toAxisAffine Q.toAxisAffine) (Eq P Q) :=
  Iff.intro (fun h => ext (fun i => AxisMap.ext (h i).left (h i).right))
    (fun h i => And.intro (congrArg (fun S => Point.get (mult S) i) h)
      (congrArg (fun S => Point.get (shift S) i) h))

/-- The map of a product of words is the composite of the maps. -/
theorem toAxisAffine_comp (P Q : Word) : AxisAffine.Same F4.ring.toRingOps
    (P.comp Q).toAxisAffine (AxisAffine.comp F4.ring.toRingOps P.toAxisAffine Q.toAxisAffine) :=
  fun i => And.intro (congrArg AxisMap.mult (axis_comp P Q i))
    (congrArg AxisMap.shift (axis_comp P Q i))

/-- The action of a word is the action of its axiswise affine map. -/
theorem toAxisAffine_act (P : Word) (x : Point) : AxisAffine.SamePoint F4.ring.toRingOps
    (P.act x).get (AxisAffine.act F4.ring.toRingOps P.toAxisAffine x.get) :=
  get_act P x

/-- A product of words equals a word exactly when the composite of the maps equals its map. -/
theorem comp_eq_iff_same (P Q S : Word) : Iff (Eq (P.comp Q) S)
    (AxisAffine.Same F4.ring.toRingOps
      (AxisAffine.comp F4.ring.toRingOps P.toAxisAffine Q.toAxisAffine) S.toAxisAffine) :=
  Iff.trans (Iff.symm (same_toAxisAffine_iff (P.comp Q) S)) (Iff.intro
    (AxisAffine.same_trans F4.toRingLaws
      (AxisAffine.same_symm F4.toRingLaws (toAxisAffine_comp P Q)))
    (AxisAffine.same_trans F4.toRingLaws (toAxisAffine_comp P Q)))

/-- Products of words are equal exactly when the composites of the maps are. -/
theorem comp_eq_comp_iff_same (P Q S T : Word) : Iff (Eq (P.comp Q) (S.comp T))
    (AxisAffine.Same F4.ring.toRingOps
      (AxisAffine.comp F4.ring.toRingOps P.toAxisAffine Q.toAxisAffine)
      (AxisAffine.comp F4.ring.toRingOps S.toAxisAffine T.toAxisAffine)) :=
  Iff.trans (comp_eq_iff_same P Q (S.comp T)) (Iff.intro
    (fun h => AxisAffine.same_trans F4.toRingLaws h (toAxisAffine_comp S T))
    (fun h => AxisAffine.same_trans F4.toRingLaws h
      (AxisAffine.same_symm F4.toRingLaws (toAxisAffine_comp S T))))

/-- A word is idempotent exactly when its axiswise affine map is. -/
theorem idempotent_toAxisAffine_iff (P : Word) :
    Iff (AxisAffine.Idempotent F4.ring.toRingOps P.toAxisAffine) P.Idempotent :=
  Iff.symm (comp_eq_iff_same P P P)

/-- A vector is a value of a word exactly when it lies in the image of the axiswise affine
map. -/
theorem inRange_toAxisAffine_iff (P : Word) (x : Point) :
    Iff (AxisAffine.InRange F4.ring.toRingOps P.toAxisAffine x.get)
      (Exists fun y => Eq (P.act y) x) :=
  Iff.intro
    (fun h => Exists.elim h (fun y hy => Exists.intro (.ofFun y) (Point.ext (fun i =>
      (get_act P (.ofFun y) i).trans ((AxisAffine.act_congr F4.toRingLaws
        (AxisAffine.same_refl F4.toRingLaws P.toAxisAffine) (Point.get_ofFun y) i).trans
          (hy i))))))
    (fun h => Exists.elim h (fun y hy => Exists.intro y.get (fun i =>
      (get_act P y i).symm.trans (congrArg (fun z => Point.get z i) hy))))

private theorem inRange_ofFun_iff (P : Word) (x : Axis → F4) :
    Iff (AxisAffine.InRange F4.ring.toRingOps P.toAxisAffine x)
      (Exists fun y => Eq (P.act y) (.ofFun x)) :=
  Iff.trans (Iff.intro
      (AxisAffine.inRange_congr F4.toRingLaws (fun i => (Point.get_ofFun x i).symm))
      (AxisAffine.inRange_congr F4.toRingLaws (Point.get_ofFun x)))
    (inRange_toAxisAffine_iff P (.ofFun x))

/-- Two words have the same image exactly when their axiswise affine maps do. -/
theorem sameRange_toAxisAffine_iff (P Q : Word) :
    Iff (AxisAffine.SameRange F4.ring.toRingOps P.toAxisAffine Q.toAxisAffine)
      (∀ x, Iff (Exists fun y => Eq (P.act y) x) (Exists fun y => Eq (Q.act y) x)) :=
  Iff.intro
    (fun h x => Iff.trans (Iff.symm (inRange_toAxisAffine_iff P x))
      (Iff.trans (h x.get) (inRange_toAxisAffine_iff Q x)))
    (fun h x => Iff.trans (inRange_ofFun_iff P x)
      (Iff.trans (h (.ofFun x)) (Iff.symm (inRange_ofFun_iff Q x))))

/-- The classification of idempotent words is the case of three axes over the field with four
elements of the general classification. -/
theorem idempotent_iff_of_general (P : Word) :
    Iff P.Idempotent (∀ i, Or (Eq (P.axis i) AxisMap.unit) (Eq (P.mult.get i) .zero)) :=
  Iff.trans (Iff.symm (idempotent_toAxisAffine_iff P))
    (Iff.trans ((AxisAffine.keep_or_pin_iff F4.toRingLaws (Nonempty.intro .first)).mpr
        F4.onlyTrivialIdempotents P.toAxisAffine)
      (Iff.intro
        (fun h i => Or.elim (h i) (fun keep => Or.inl (AxisMap.ext keep.left keep.right)) Or.inr)
        (fun h i => Or.elim (h i) (fun keep => Or.inl
          (And.intro (congrArg AxisMap.mult keep) (congrArg AxisMap.shift keep))) Or.inr)))

/-- The keep-or-pin law of idempotent words is a case of the general one. -/
theorem keeps_or_pins_of_general {P : Word} (hP : P.Idempotent) (i : Axis) :
    Or (And (P.Keeps i) (∀ x, Eq ((P.act x).get i) (x.get i)))
      (And (Eq (P.mult.get i) .zero) (∀ x, Eq ((P.act x).get i) (P.shift.get i))) :=
  Or.elim (AxisAffine.keeps_or_pins F4.toRingLaws F4.onlyTrivialIdempotents
      ((idempotent_toAxisAffine_iff P).mpr hP) i)
    (fun h => Or.inl (And.intro h.left (fun x => (get_act P x i).trans (h.right x.get))))
    (fun h => Or.inr (And.intro h.left (fun x => (get_act P x i).trans (h.right x.get))))

/-- The absorption criterion of words is a case of the general one for rings without zero
divisors. -/
theorem comp_eq_left_iff_of_general (P Q : Word) : Iff (Eq (P.comp Q) P)
    (∀ i, Or (Eq (P.mult.get i) .zero) (Eq (Q.axis i) AxisMap.unit)) :=
  Iff.trans (comp_eq_iff_same P Q P)
    (Iff.trans (AxisAffine.comp_eq_left_iff_of_mul_eq_zero F4.toRingLaws
        (fun a b => (F4.mul_eq_zero_iff a b).mp) P.toAxisAffine Q.toAxisAffine)
      (Iff.intro
        (fun h i => Or.elim (h i) Or.inl (fun unit =>
          Or.inr (AxisMap.ext unit.left unit.right)))
        (fun h i => Or.elim (h i) Or.inl (fun unit => Or.inr
          (And.intro (congrArg AxisMap.mult unit) (congrArg AxisMap.shift unit))))))

/-- The image of an idempotent word is its set of fixed vectors. -/
theorem mem_image_iff {P : Word} (hP : P.Idempotent) (x : Point) :
    Iff (Exists fun y => Eq (P.act y) x) (Eq (P.act x) x) :=
  Iff.trans (Iff.symm (inRange_toAxisAffine_iff P x))
    (Iff.trans (AxisAffine.mem_range_act_iff F4.toRingLaws
        ((idempotent_toAxisAffine_iff P).mpr hP) x.get)
      (Iff.intro (fun h => Point.ext (fun i => (get_act P x i).trans (h i)))
        (fun h i => (get_act P x i).symm.trans (congrArg (fun z => Point.get z i) h))))

/-- The image of a word `P` is contained in the image of an idempotent word `Q` exactly when
`Q ⋆ P = P`. -/
theorem image_subset_iff (P : Word) {Q : Word} (hQ : Q.Idempotent) :
    Iff (∀ x, (Exists fun y => Eq (P.act y) x) → Exists fun y => Eq (Q.act y) x)
      (Eq (Q.comp P) P) :=
  Iff.trans (Iff.intro
      (fun h x hx => (inRange_ofFun_iff Q x).mpr (h _ ((inRange_ofFun_iff P x).mp hx)))
      (fun h x hx => (inRange_toAxisAffine_iff Q x).mp
        (h _ ((inRange_toAxisAffine_iff P x).mpr hx))))
    (Iff.trans (AxisAffine.range_subset_iff F4.toRingLaws P.toAxisAffine
        ((idempotent_toAxisAffine_iff Q).mpr hQ)) (Iff.symm (comp_eq_iff_same Q P P)))

/-- Idempotent words with the same image are equal. -/
theorem eq_of_image_eq {P Q : Word} (hP : P.Idempotent) (hQ : Q.Idempotent)
    (h : ∀ x, Iff (Exists fun y => Eq (P.act y) x) (Exists fun y => Eq (Q.act y) x)) :
    Eq P Q :=
  (same_toAxisAffine_iff P Q).mp
    ((AxisAffine.central_idempotents_tfae F4.toRingLaws (Nonempty.intro .first)).left.mp
      F4.centralIdempotents _ _ ((idempotent_toAxisAffine_iff P).mpr hP)
      ((idempotent_toAxisAffine_iff Q).mpr hQ) ((sameRange_toAxisAffine_iff P Q).mpr h))

/-- Two idempotent words commute exactly when some vector is fixed by both. -/
theorem comp_comm_iff {P Q : Word} (hP : P.Idempotent) (hQ : Q.Idempotent) :
    Iff (Eq (P.comp Q) (Q.comp P))
      (Exists fun x => And (Eq (P.act x) x) (Eq (Q.act x) x)) :=
  Iff.trans (comp_eq_comp_iff_same P Q Q P)
    (Iff.trans (AxisAffine.commute_tfae F4.toRingLaws ((idempotent_toAxisAffine_iff P).mpr hP)
        ((idempotent_toAxisAffine_iff Q).mpr hQ) (fun _ => F4.mul_comm _ _)).left
      (Iff.intro
        (fun h => Exists.elim h (fun x hx => Exists.intro (.ofFun x) (And.intro
          ((mem_image_iff hP _).mp ((inRange_ofFun_iff P x).mp hx.left))
          ((mem_image_iff hQ _).mp ((inRange_ofFun_iff Q x).mp hx.right)))))
        (fun h => Exists.elim h (fun x hx => Exists.intro x.get (And.intro
          ((inRange_toAxisAffine_iff P x).mpr (Exists.intro x hx.left))
          ((inRange_toAxisAffine_iff Q x).mpr (Exists.intro x hx.right)))))))

/-- Two idempotent words commute exactly when the image of their product is the intersection of
their images. -/
theorem comp_comm_iff_image {P Q : Word} (hP : P.Idempotent) (hQ : Q.Idempotent) :
    Iff (Eq (P.comp Q) (Q.comp P)) (∀ x, Iff (Exists fun y => Eq ((P.comp Q).act y) x)
      (And (Exists fun y => Eq (P.act y) x) (Exists fun y => Eq (Q.act y) x))) :=
  have same := AxisAffine.inRange_iff_of_same F4.toRingLaws (toAxisAffine_comp P Q)
  have both (x : Axis → F4) := And.intro (inRange_ofFun_iff P x) (inRange_ofFun_iff Q x)
  Iff.trans (comp_eq_comp_iff_same P Q Q P)
    (Iff.trans (AxisAffine.commute_tfae F4.toRingLaws ((idempotent_toAxisAffine_iff P).mpr hP)
        ((idempotent_toAxisAffine_iff Q).mpr hQ) (fun _ => F4.mul_comm _ _)).right
      (Iff.intro
        (fun h x => Iff.intro
          (fun hx =>
            have hy := (h x.get).mp ((same x.get).mp ((inRange_toAxisAffine_iff _ x).mpr hx))
            And.intro ((inRange_toAxisAffine_iff P x).mp hy.left)
              ((inRange_toAxisAffine_iff Q x).mp hy.right))
          (fun hx => (inRange_toAxisAffine_iff _ x).mp ((same x.get).mpr ((h x.get).mpr
            (And.intro ((inRange_toAxisAffine_iff P x).mpr hx.left)
              ((inRange_toAxisAffine_iff Q x).mpr hx.right))))))
        (fun h x => Iff.intro
          (fun hx =>
            have hy := (h _).mp ((inRange_ofFun_iff _ x).mp ((same x).mpr hx))
            And.intro ((both x).left.mpr hy.left) ((both x).right.mpr hy.right))
          (fun hx => (same x).mp ((inRange_ofFun_iff _ x).mpr ((h _).mpr
            (And.intro ((both x).left.mp hx.left) ((both x).right.mp hx.right))))))))

/-- Taking the image is a bijection from the idempotent maps on three axes over the field with
four elements to the coordinate flats. -/
theorem rangeBijOnFlats : AxisAffine.RangeBijOnFlats F4.ring.toRingOps Axis :=
  (AxisAffine.range_bijOn_axis_flats_iff F4.toRingLaws (Nonempty.intro .first)
    (AxisAffine.zeroOneMarked_of_test (R := F4.ring.toRingOps) (fun a => F4.beq a .zero)
      (fun a => F4.beq_eq_true_iff a .zero) Axis)).mpr F4.onlyTrivialIdempotents

/-- The image of an idempotent word consists of the vectors with prescribed values on some of
the axes. -/
theorem image_eq_flat {P : Word} (hP : P.Idempotent) : Exists fun J : Axis → Bool =>
    Exists fun c : Point => ∀ x, Iff (Exists fun y => Eq (P.act y) x)
      (∀ i, Eq (J i) .true → Eq (x.get i) (c.get i)) :=
  Exists.elim (rangeBijOnFlats.left _ ((idempotent_toAxisAffine_iff P).mpr hP)) (fun J h =>
    Exists.elim h (fun c hc => Exists.intro J (Exists.intro (.ofFun c) (fun x =>
      Iff.trans (Iff.symm (inRange_toAxisAffine_iff P x)) (Iff.trans (hc x.get) (Iff.intro
        (fun g i yes => (g i yes).trans (Point.get_ofFun c i).symm)
        (fun g i yes => (g i yes).trans (Point.get_ofFun c i))))))))

/-- Every choice of axes and of values on them is the image of exactly one idempotent word. -/
theorem exists_unique_image_eq_flat (J : Axis → Bool) (c : Point) : Exists fun P : Word =>
    let onFlat (Q : Word) : Prop := And Q.Idempotent (∀ x,
      Iff (Exists fun y => Eq (Q.act y) x) (∀ i, Eq (J i) .true → Eq (x.get i) (c.get i)))
    And (onFlat P) (∀ Q, onFlat Q → Eq Q P) :=
  Exists.elim (rangeBijOnFlats.right.right J c.get) (fun E hE =>
    have same := toAxisAffine_ofAxisAffine E
    have hP : (ofAxisAffine E).Idempotent := (idempotent_toAxisAffine_iff _).mp
      (AxisAffine.same_trans F4.toRingLaws (AxisAffine.comp_congr F4.toRingLaws same same)
        (AxisAffine.same_trans F4.toRingLaws hE.left
          (AxisAffine.same_symm F4.toRingLaws same)))
    have image (x : Point) := Iff.trans (Iff.symm (inRange_toAxisAffine_iff (ofAxisAffine E) x))
      (Iff.trans (AxisAffine.inRange_iff_of_same F4.toRingLaws same x.get) (hE.right x.get))
    Exists.intro (ofAxisAffine E) (And.intro (And.intro hP image) (fun _ hQ =>
      eq_of_image_eq hQ.left hP (fun x => Iff.trans (hQ.right x) (Iff.symm (image x))))))

/-- The image of any word is the image of an idempotent word. -/
theorem exists_idempotent_image (P : Word) : Exists fun E : Word => And E.Idempotent
    (∀ x, Iff (Exists fun y => Eq (E.act y) x) (Exists fun y => Eq (P.act y) x)) :=
  have regular (a : F4) : Eq ((a.mul a.inv).mul a) a := F4.rec rfl rfl rfl rfl a
  Exists.elim ((AxisAffine.exists_idempotent_range_iff_axiswise F4.toRingLaws
      (Axis.axisChoice F4) P.toAxisAffine).mpr
      (fun i => Exists.intro (P.mult.get i).inv (regular (P.mult.get i))))
    (fun E hE =>
      have same := toAxisAffine_ofAxisAffine E
      Exists.intro (ofAxisAffine E) (And.intro
        ((idempotent_toAxisAffine_iff _).mp
          (AxisAffine.same_trans F4.toRingLaws (AxisAffine.comp_congr F4.toRingLaws same same)
            (AxisAffine.same_trans F4.toRingLaws hE.left
              (AxisAffine.same_symm F4.toRingLaws same))))
        ((sameRange_toAxisAffine_iff _ P).mp (fun x => Iff.trans
          (AxisAffine.inRange_iff_of_same F4.toRingLaws same x) (hE.right x)))))

end Word
end ClosedWord
end Omega
