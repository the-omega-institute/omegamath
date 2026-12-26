/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.Idempotent

/-!
Omega original.

Affine maps `x ↦ a * x + b` acting independently on each axis, over any ring with one and
any family of axes. Maps and points are compared axis by axis.
-/

noncomputable section

@[expose] public section

namespace Omega

/-- An axiswise affine map: a multiplier and a shift on every axis. -/
structure AxisAffine (ι : Type v) (A : Type u) where
  mult : ι → A
  shift : ι → A

namespace AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The action `x ↦ a * x + b` on every axis. -/
def act (P : AxisAffine ι A) (x : ι → A) : ι → A :=
  fun i => R.add (R.mul (P.mult i) (x i)) (P.shift i)

/-- The composition `(a, b) ⋆ (c, d) = (a * c, a * d + b)`. -/
def comp (P Q : AxisAffine ι A) : AxisAffine ι A :=
  ⟨fun i => R.mul (P.mult i) (Q.mult i), act R P Q.shift⟩

/-- Two points are compared on every axis. -/
def SamePoint (x y : ι → A) : Prop := ∀ i, R.eqv (x i) (y i)

/-- Two maps are compared by their multipliers and their shifts on every axis. -/
def Same (P Q : AxisAffine ι A) : Prop :=
  ∀ i, And (R.eqv (P.mult i) (Q.mult i)) (R.eqv (P.shift i) (Q.shift i))

/-- A map is idempotent when doing it twice is doing it once: `P ⋆ P = P`. -/
def Idempotent (P : AxisAffine ι A) : Prop := Same R (comp R P P) P

/-- The image of a map: the points it reaches, compared axis by axis. -/
def InRange (P : AxisAffine ι A) (x : ι → A) : Prop :=
  Exists fun y : ι → A => SamePoint R (act R P y) x

/-- The map with the same multiplier on every axis and shift zero. -/
def scale (ι : Type v) (e : A) : AxisAffine ι A := ⟨fun _ => e, fun _ => R.zero⟩

variable {R} (law : R.Laws)
include law

/-- Every map is compared equal to itself. -/
theorem same_refl (P : AxisAffine ι A) : Same R P P := fun _ =>
  And.intro (law.refl _) (law.refl _)

/-- The comparison of maps is symmetric. -/
theorem same_symm {P Q : AxisAffine ι A} (h : Same R P Q) : Same R Q P := fun i =>
  And.intro (law.symm (h i).left) (law.symm (h i).right)

/-- The comparison of maps is transitive. -/
theorem same_trans {P Q S : AxisAffine ι A} (h : Same R P Q) (g : Same R Q S) :
    Same R P S := fun i =>
  And.intro (law.trans (h i).left (g i).left) (law.trans (h i).right (g i).right)

/-- Equal maps send equal points to equal points. -/
theorem act_congr {P Q : AxisAffine ι A} {x y : ι → A} (h : Same R P Q)
    (g : SamePoint R x y) : SamePoint R (act R P x) (act R Q y) := fun i =>
  law.add_congr (law.mul_congr (h i).left (g i)) (h i).right

/-- Composites of equal maps are equal. -/
theorem comp_congr {P P' Q Q' : AxisAffine ι A} (h : Same R P P') (g : Same R Q Q') :
    Same R (comp R P Q) (comp R P' Q') := fun i =>
  And.intro (law.mul_congr (h i).left (g i).left)
    (act_congr law h (fun j => (g j).right) i)

/-- Acting by a composite is acting twice, the right factor first. -/
theorem act_comp (P Q : AxisAffine ι A) (x : ι → A) :
    SamePoint R (act R (comp R P Q) x) (act R P (act R Q x)) := fun i =>
  law.trans (law.add_right (law.mul_assoc (P.mult i) (Q.mult i) (x i)) _)
    (law.trans (law.symm (law.add_assoc _ _ (P.shift i)))
      (law.add_right (law.symm (law.mul_add (P.mult i) _ (Q.shift i))) (P.shift i)))

/-- Composition is associative. -/
theorem comp_assoc (P Q S : AxisAffine ι A) :
    Same R (comp R (comp R P Q) S) (comp R P (comp R Q S)) := fun i =>
  And.intro (law.mul_assoc _ _ _) (act_comp law P Q S.shift i)

/-- A map is idempotent exactly when, on every axis, the multiplier `a` is idempotent and
annihilates the shift `b`: `a * a = a` and `a * b = 0`. -/
theorem idempotent_iff (P : AxisAffine ι A) :
    Iff (Idempotent R P) (∀ i, And (R.eqv (R.mul (P.mult i) (P.mult i)) (P.mult i))
      (R.eqv (R.mul (P.mult i) (P.shift i)) R.zero)) :=
  Iff.intro
    (fun h i => And.intro (h i).left ((law.add_eq_right_iff _ (P.shift i)).mp (h i).right))
    (fun h i => And.intro (h i).left ((law.add_eq_right_iff _ (P.shift i)).mpr (h i).right))

/-- A map sends the zero point to its shift. -/
theorem act_zero (P : AxisAffine ι A) :
    SamePoint R (act R P (fun _ => R.zero)) P.shift := fun i =>
  law.trans (law.add_right (law.mul_zero (P.mult i)) _) (law.zero_add _)

/-- A map sends the point with every coordinate one to the sum of its multiplier and its
shift. -/
theorem act_one (P : AxisAffine ι A) :
    SamePoint R (act R P (fun _ => R.one)) (fun i => R.add (P.mult i) (P.shift i)) :=
  fun i => law.add_right (law.mul_one (P.mult i)) _

/-- Two maps with the same multipliers that agree at one point are equal. -/
theorem same_of_mult_of_act {P Q : AxisAffine ι A} (h : SamePoint R P.mult Q.mult)
    {c : ι → A} (g : SamePoint R (act R P c) (act R Q c)) : Same R P Q := fun i =>
  And.intro (h i) (law.add_left_cancel
    (law.trans (g i) (law.add_right (law.mul_right (law.symm (h i)) (c i)) _)))

/-- Two maps are equal exactly when they act in the same way on every point. -/
theorem same_iff_act (P Q : AxisAffine ι A) :
    Iff (Same R P Q) (∀ x, SamePoint R (act R P x) (act R Q x)) :=
  Iff.intro (fun h _ => act_congr law h (fun _ => law.refl _))
    (fun h =>
      have shift (i : ι) : R.eqv (P.shift i) (Q.shift i) :=
        law.symm_trans (act_zero law P i) (law.trans (h _ i) (act_zero law Q i))
      fun i => And.intro (law.add_right_cancel (law.symm_trans (act_one law P i)
        (law.trans (h _ i) (law.trans (act_one law Q i)
          (law.add_left _ (law.symm (shift i))))))) (shift i))

/-- A composite `P ⋆ Q` equals `P` exactly when, on every axis, the multipliers satisfy
`a * a' = a` and the multiplier `a` annihilates the shift of `Q`. -/
theorem comp_eq_left_iff (P Q : AxisAffine ι A) :
    Iff (Same R (comp R P Q) P) (∀ i, And (R.eqv (R.mul (P.mult i) (Q.mult i)) (P.mult i))
      (R.eqv (R.mul (P.mult i) (Q.shift i)) R.zero)) :=
  Iff.intro
    (fun h i => And.intro (h i).left ((law.add_eq_right_iff _ (P.shift i)).mp (h i).right))
    (fun h i => And.intro (h i).left ((law.add_eq_right_iff _ (P.shift i)).mpr (h i).right))

/-- For an idempotent `Q`, the composite `P ⋆ Q` equals `P` exactly when the multipliers
satisfy `a * a' = a` on every axis. -/
theorem comp_eq_left_iff_mult (P : AxisAffine ι A) {Q : AxisAffine ι A}
    (hQ : Idempotent R Q) : Iff (Same R (comp R P Q) P)
      (∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (P.mult i)) :=
  Iff.intro (fun h i => (h i).left)
    (fun h => (comp_eq_left_iff law P Q).mpr (fun i => And.intro (h i)
      (law.trans (law.mul_right (law.symm (h i)) _) (law.trans (law.mul_assoc _ _ _)
        (law.trans (law.mul_left _ ((idempotent_iff law Q).mp hQ i).right)
          (law.mul_zero _))))))

/-- Over a ring where a product vanishes only when a factor does, `P ⋆ Q` equals `P` exactly
when, on every axis, `P` has multiplier zero or `Q` has multiplier one and shift zero. -/
theorem comp_eq_left_iff_of_mul_eq_zero
    (h : ∀ a b, R.eqv (R.mul a b) R.zero → Or (R.eqv a R.zero) (R.eqv b R.zero))
    (P Q : AxisAffine ι A) : Iff (Same R (comp R P Q) P)
      (∀ i, Or (R.eqv (P.mult i) R.zero)
        (And (R.eqv (Q.mult i) R.one) (R.eqv (Q.shift i) R.zero))) :=
  Iff.trans (comp_eq_left_iff law P Q) (Iff.intro
    (fun g i => Or.elim (h _ _ (g i).right) Or.inl (fun shift =>
      Or.elim (h _ _ (law.trans (law.mul_sub (P.mult i) (Q.mult i) R.one)
        ((law.sub_eq_zero_iff _ _).mpr (law.trans_symm (g i).left (law.mul_one _)))))
        Or.inl (fun mult => Or.inr
          (And.intro ((law.sub_eq_zero_iff _ _).mp mult) shift))))
    (fun g i => Or.elim (g i)
      (fun zero => And.intro
        (law.trans (law.mul_right zero _) (law.trans_symm (law.zero_mul _) zero))
        (law.trans (law.mul_right zero _) (law.zero_mul _)))
      (fun unit => And.intro (law.trans (law.mul_left _ unit.left) (law.mul_one _))
        (law.trans (law.mul_left _ unit.right) (law.mul_zero _)))))

/-- Scaling every axis by an idempotent element is an idempotent map. -/
theorem scale_idempotent {e : A} (he : R.IsIdempotent e) : Idempotent R (scale R ι e) :=
  (idempotent_iff law _).mpr (fun _ => And.intro he (law.mul_zero e))

/-- The composite of two scalings is the scaling by the product. -/
theorem scale_comp (e f : A) :
    Same R (comp R (scale R ι e) (scale R ι f)) (scale R ι (R.mul e f)) := fun _ =>
  And.intro (law.refl _) (law.trans (law.add_right (law.mul_zero e) _) (law.add_zero _))

/-- The idempotent maps are exactly the maps that keep an axis (multiplier one, shift zero) or
pin it (multiplier zero) on every axis if and only if zero and one are the only idempotent
elements of the ring. -/
theorem keep_or_pin_iff (axis : Nonempty ι) :
    Iff (∀ P : AxisAffine ι A, Iff (Idempotent R P)
        (∀ i, Or (And (R.eqv (P.mult i) R.one) (R.eqv (P.shift i) R.zero))
          (R.eqv (P.mult i) R.zero)))
      R.OnlyTrivialIdempotents :=
  Iff.intro
    (fun h e he => axis.elim (fun i =>
      Or.elim ((h (scale R ι e)).mp (scale_idempotent law he) i)
        (fun keep => Or.inr keep.left) Or.inl))
    (fun h P => Iff.trans (idempotent_iff law P) (Iff.intro
      (fun g i => Or.elim (h _ (g i).left) Or.inr (fun one => Or.inl (And.intro one
        (law.symm_trans (law.trans (law.mul_right one _) (law.one_mul _)) (g i).right))))
      (fun g i => Or.elim (g i)
        (fun keep => And.intro (law.isIdempotent_congr (law.symm keep.left)
            law.isIdempotent_one)
          (law.trans (law.mul_left _ keep.right) (law.mul_zero _)))
        (fun pin => And.intro (law.isIdempotent_congr (law.symm pin) law.isIdempotent_zero)
          (law.trans (law.mul_right pin _) (law.zero_mul _))))))

/-- On an axis with multiplier one and shift zero a map keeps every value. -/
theorem act_of_keep {P : AxisAffine ι A} {i : ι} (mult : R.eqv (P.mult i) R.one)
    (shift : R.eqv (P.shift i) R.zero) (x : ι → A) : R.eqv (act R P x i) (x i) :=
  law.trans (law.add_congr (law.trans (law.mul_right mult _) (law.one_mul _)) shift)
    (law.add_zero _)

/-- On an axis with multiplier zero a map sends every value to its shift. -/
theorem act_of_pin {P : AxisAffine ι A} {i : ι} (mult : R.eqv (P.mult i) R.zero)
    (x : ι → A) : R.eqv (act R P x i) (P.shift i) :=
  law.trans (law.add_right (law.trans (law.mul_right mult _) (law.zero_mul _)) _)
    (law.zero_add _)

/-- If zero and one are the only idempotent elements, an idempotent map either keeps every
value of an axis or sends every value of the axis to its shift. -/
theorem keeps_or_pins (h : R.OnlyTrivialIdempotents) {P : AxisAffine ι A}
    (hP : Idempotent R P) (i : ι) :
    Or (And (R.eqv (P.mult i) R.one) (∀ x, R.eqv (act R P x i) (x i)))
      (And (R.eqv (P.mult i) R.zero) (∀ x, R.eqv (act R P x i) (P.shift i))) :=
  Or.elim (((keep_or_pin_iff law (Nonempty.intro i)).mpr h P).mp hP i)
    (fun keep => Or.inl (And.intro keep.left (act_of_keep law keep.left keep.right)))
    (fun pin => Or.inr (And.intro pin (act_of_pin law pin)))

/-- Every value of a map lies in its image. -/
theorem act_inRange (P : AxisAffine ι A) (x : ι → A) : InRange R P (act R P x) :=
  Exists.intro x (fun _ => law.refl _)

/-- A point equal to a point of an image lies in the image. -/
theorem inRange_congr {P : AxisAffine ι A} {x y : ι → A} (h : SamePoint R x y)
    (hx : InRange R P x) : InRange R P y :=
  Exists.elim hx (fun z hz => Exists.intro z (fun i => law.trans (hz i) (h i)))

/-- Equal maps have the same image. -/
theorem inRange_iff_of_same {P Q : AxisAffine ι A} (h : Same R P Q) (x : ι → A) :
    Iff (InRange R P x) (InRange R Q x) :=
  have go {P Q : AxisAffine ι A} (h : Same R P Q) (hx : InRange R P x) : InRange R Q x :=
    Exists.elim hx (fun z hz => Exists.intro z (fun i =>
      law.trans (act_congr law (same_symm law h) (fun _ => law.refl _) i) (hz i)))
  Iff.intro (go h) (go (same_symm law h))

/-- The image of an idempotent map is its set of fixed points. -/
theorem mem_range_act_iff {P : AxisAffine ι A} (hP : Idempotent R P) (x : ι → A) :
    Iff (InRange R P x) (SamePoint R (act R P x) x) :=
  Iff.intro
    (fun hx => Exists.elim hx (fun y hy i =>
      law.trans (act_congr law (same_refl law P) (fun j => law.symm (hy j)) i)
        (law.symm_trans (act_comp law P P y i)
          (law.trans (act_congr law hP (fun _ => law.refl _) i) (hy i)))))
    (fun h => Exists.intro x h)

/-- The image of any map `P` is contained in the image of an idempotent map `Q` exactly when
`Q ⋆ P = P`. -/
theorem range_subset_iff (P : AxisAffine ι A) {Q : AxisAffine ι A} (hQ : Idempotent R Q) :
    Iff (∀ x, InRange R P x → InRange R Q x) (Same R (comp R Q P) P) :=
  Iff.intro
    (fun h => (same_iff_act law _ _).mpr (fun x i => law.trans (act_comp law Q P x i)
      ((mem_range_act_iff law hQ _).mp (h _ (act_inRange law P x)) i)))
    (fun h _ hx => Exists.elim hx (fun y hy => Exists.intro (act R P y) (fun i =>
      law.symm_trans (act_comp law Q P y i)
        (law.trans (act_congr law h (fun _ => law.refl _) i) (hy i)))))

end AxisAffine
end Omega
