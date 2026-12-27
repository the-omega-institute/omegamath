/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Basic

/-!
Omega original.

When two idempotent axiswise affine maps commute, and the conditions on idempotent maps that
hold exactly when the idempotent elements of the ring are central.
-/

noncomputable section

@[expose] public section

namespace Omega.AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The images of two maps have a common point. -/
def Meets (P Q : AxisAffine ι A) : Prop :=
  Exists fun x : ι → A => And (InRange R P x) (InRange R Q x)

/-- Two maps have the same image. -/
def SameRange (P Q : AxisAffine ι A) : Prop := ∀ x, Iff (InRange R P x) (InRange R Q x)

variable {R} (law : R.Laws)
include law

/-- For two commuting idempotent maps, the image of the composite is the intersection of the
images. -/
theorem range_comp_of_commute {P Q : AxisAffine ι A} (hP : Idempotent R P)
    (hQ : Idempotent R Q) (h : Same R (comp R P Q) (comp R Q P)) (x : ι → A) :
    Iff (InRange R (comp R P Q) x) (And (InRange R P x) (InRange R Q x)) :=
  have left {S T : AxisAffine ι A} (hx : InRange R (comp R S T) x) : InRange R S x :=
    Exists.elim hx (fun y hy => Exists.intro (act R T y) (fun i =>
      law.symm_trans (act_comp law S T y i) (hy i)))
  Iff.intro
    (fun hx => And.intro (left hx) (left ((inRange_iff_of_same law h x).mp hx)))
    (fun hx => Exists.intro x (fun i => law.trans (act_comp law P Q x i)
      (law.trans (act_congr law (same_refl law P) ((mem_range_act_iff law hQ x).mp hx.right) i)
        ((mem_range_act_iff law hP x).mp hx.left i))))

/-- Two maps whose multipliers commute on every axis, and which fix a common point, commute. -/
theorem commute_of_fixed {P Q : AxisAffine ι A}
    (hc : ∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i)))
    {c : ι → A} (hP : SamePoint R (act R P c) c) (hQ : SamePoint R (act R Q c) c) :
    Same R (comp R P Q) (comp R Q P) :=
  have fixed {S T : AxisAffine ι A} (hS : SamePoint R (act R S c) c)
      (hT : SamePoint R (act R T c) c) : SamePoint R (act R (comp R S T) c) c := fun i =>
    law.trans (act_comp law S T c i) (law.trans (act_congr law (same_refl law S) hT i) (hS i))
  same_of_mult_of_act law (c := c) hc (fun i => law.trans_symm (fixed hP hQ i) (fixed hQ hP i))

/-- Two idempotent maps commute exactly when their multipliers commute on every axis and their
images have a common point. -/
theorem commute_iff {P Q : AxisAffine ι A} (hP : Idempotent R P) (hQ : Idempotent R Q) :
    Iff (Same R (comp R P Q) (comp R Q P))
      (And (∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i)))
        (Meets R P Q)) :=
  Iff.intro
    (fun h => And.intro (fun i => (h i).left) (Exists.intro _
      ((range_comp_of_commute law hP hQ h _).mp (act_inRange law (comp R P Q) P.shift))))
    (fun h => Exists.elim h.right (fun _ hx => commute_of_fixed law h.left
      ((mem_range_act_iff law hP _).mp hx.left) ((mem_range_act_iff law hQ _).mp hx.right)))

/-- For two idempotent maps whose multipliers commute on every axis, three conditions are
equivalent: the maps commute; their images have a common point; the image of the composite is
the intersection of the images. -/
theorem commute_tfae {P Q : AxisAffine ι A} (hP : Idempotent R P) (hQ : Idempotent R Q)
    (hPQ : ∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i))) :
    And (Iff (Same R (comp R P Q) (comp R Q P)) (Meets R P Q))
      (Iff (Same R (comp R P Q) (comp R Q P))
        (∀ x, Iff (InRange R (comp R P Q) x) (And (InRange R P x) (InRange R Q x)))) :=
  have two_one (h : Meets R P Q) : Same R (comp R P Q) (comp R Q P) :=
    (commute_iff law hP hQ).mpr (And.intro hPQ h)
  And.intro (Iff.intro (fun h => ((commute_iff law hP hQ).mp h).right) two_one)
    (Iff.intro (range_comp_of_commute law hP hQ) (fun h => two_one (Exists.intro _
      ((h _).mp (act_inRange law (comp R P Q) P.shift)))))

/-- For two idempotent maps whose multipliers commute on every axis, the images meet exactly
when the image of the composite is the intersection of the images. -/
theorem meets_iff_range_comp {P Q : AxisAffine ι A} (hP : Idempotent R P)
    (hQ : Idempotent R Q)
    (hPQ : ∀ i, R.eqv (R.mul (P.mult i) (Q.mult i)) (R.mul (Q.mult i) (P.mult i))) :
    Iff (Meets R P Q)
      (∀ x, Iff (InRange R (comp R P Q) x) (And (InRange R P x) (InRange R Q x))) :=
  have h := commute_tfae law hP hQ hPQ
  Iff.trans (Iff.symm h.left) h.right

private theorem regular_of_central (h : R.CentralIdempotents) {P Q : AxisAffine ι A}
    (hP : Idempotent R P) (hQ : Idempotent R Q) :
    Same R (comp R (comp R P Q) P) (comp R P Q) := fun i =>
  have p := (idempotent_iff law P).mp hP i
  have q := ((idempotent_iff law Q).mp hQ i).left
  have swap (x : A) : R.eqv (R.mul (R.mul (P.mult i) (Q.mult i)) x)
      (R.mul (Q.mult i) (R.mul (P.mult i) x)) :=
    law.trans (law.mul_right (h _ p.left (Q.mult i)) x) (law.mul_assoc _ _ x)
  And.intro
    (law.trans (swap _) (law.trans (law.mul_left _ p.left) (h _ q (P.mult i))))
    ((law.add_eq_right_iff _ _).mpr (law.trans (swap _)
      (law.trans (law.mul_left _ p.right) (law.mul_zero _))))

/-- Five conditions are equivalent over any nonempty family of axes: idempotent elements of the
ring commute with every element; idempotent maps with the same image are equal; idempotent
maps whose images have a common point commute; the composite of two idempotent maps is
idempotent; idempotent maps satisfy `P ⋆ Q ⋆ P = P ⋆ Q`. Each of the last four is stated as
equivalent to the first. -/
theorem central_idempotents_tfae (axis : Nonempty ι) :
    And (Iff R.CentralIdempotents (∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
        SameRange R P Q → Same R P Q))
      (And (Iff R.CentralIdempotents (∀ P Q : AxisAffine ι A, Idempotent R P →
          Idempotent R Q → Meets R P Q → Same R (comp R P Q) (comp R Q P)))
        (And (Iff R.CentralIdempotents (∀ P Q : AxisAffine ι A, Idempotent R P →
            Idempotent R Q → Idempotent R (comp R P Q)))
          (Iff R.CentralIdempotents (∀ P Q : AxisAffine ι A, Idempotent R P →
            Idempotent R Q → Same R (comp R (comp R P Q) P) (comp R P Q))))) :=
  have commute (h : R.CentralIdempotents) (P Q : AxisAffine ι A) (hP : Idempotent R P)
      (hQ : Idempotent R Q) (m : Meets R P Q) : Same R (comp R P Q) (comp R Q P) :=
    (commute_iff law hP hQ).mpr (And.intro
      (fun i => h _ ((idempotent_iff law P).mp hP i).left _) m)
  have injective (h : ∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
      Meets R P Q → Same R (comp R P Q) (comp R Q P)) (P Q : AxisAffine ι A)
      (hP : Idempotent R P) (hQ : Idempotent R Q) (r : SameRange R P Q) : Same R P Q :=
    have hx := act_inRange law P P.shift
    same_trans law (same_symm law ((range_subset_iff law P hQ).mp (fun x => (r x).mp)))
      (same_trans law (same_symm law (h P Q hP hQ
        (Exists.intro _ (And.intro hx ((r _).mp hx)))))
        ((range_subset_iff law Q hP).mp (fun x => (r x).mpr)))
  have central_of_injective (h : ∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
      SameRange R P Q → Same R P Q) : R.CentralIdempotents :=
    law.centralIdempotents_of_shear (fun e x he => axis.elim (fun i =>
      have hs := law.isIdempotent_shear he x
      have absorb {a b : A} (ha : R.IsIdempotent a) (hab : R.eqv (R.mul a b) b) :
          ∀ y, InRange R (scale R ι b) y → InRange R (scale R ι a) y :=
        (range_subset_iff law _ (scale_idempotent law ha)).mpr
          (same_trans law (scale_comp law a b)
            (fun _ => And.intro hab (law.refl _)))
      (h (scale R ι (R.shear e x)) (scale R ι e) (scale_idempotent law hs)
        (scale_idempotent law he) (fun y => Iff.intro
          (absorb he (law.mul_shear he x) y) (absorb hs (law.shear_mul he x) y)) i).left))
  have regular (h : ∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
      Same R (comp R (comp R P Q) P) (comp R P Q)) (P Q : AxisAffine ι A)
      (hP : Idempotent R P) (hQ : Idempotent R Q) : Idempotent R (comp R P Q) :=
    same_trans law (same_symm law (comp_assoc law (comp R P Q) P Q))
      (same_trans law (comp_congr law (h P Q hP hQ) (same_refl law Q))
        (same_trans law (comp_assoc law P Q Q) (comp_congr law (same_refl law P) hQ)))
  have central_of_closed (h : ∀ P Q : AxisAffine ι A, Idempotent R P → Idempotent R Q →
      Idempotent R (comp R P Q)) : R.CentralIdempotents :=
    law.centralIdempotents_of_corner (fun e x he => axis.elim (fun i =>
      let w := R.mul (R.mul e x) (R.sub R.one e)
      have corner : R.eqv (R.mul (R.shear e x) (R.sub R.one e)) w :=
        law.trans (law.mul_one_sub (R.shear e x) e)
          (law.trans (law.sub_congr (law.add_comm e w) (law.shear_mul he x))
            (law.add_sub_cancel w e))
      have square : R.eqv (R.mul w w) w := law.isIdempotent_congr corner
        ((idempotent_iff law _).mp (h (scale R ι (R.shear e x)) (scale R ι (R.sub R.one e))
          (scale_idempotent law (law.isIdempotent_shear he x))
          (scale_idempotent law (law.isIdempotent_one_sub he))) i).left
      have vanish : R.eqv (R.mul (R.sub R.one e) w) R.zero :=
        law.symm_trans (law.mul_assoc _ (R.mul e x) _)
          (law.trans (law.mul_right (law.trans (law.symm (law.mul_assoc _ e x))
            (law.trans (law.mul_right (law.one_sub_mul_self he) x) (law.zero_mul x))) _)
            (law.zero_mul _))
      law.symm_trans square (law.trans (law.mul_assoc (R.mul e x) _ w)
        (law.trans (law.mul_left _ vanish) (law.mul_zero _)))))
  And.intro (Iff.intro (fun h => injective (commute h)) central_of_injective)
    (And.intro (Iff.intro commute (fun h => central_of_injective (injective h)))
      (And.intro (Iff.intro
          (fun h => regular (fun _ _ hP hQ => regular_of_central law h hP hQ))
          central_of_closed)
        (Iff.intro (fun h _ _ hP hQ => regular_of_central law h hP hQ)
          (fun h => central_of_closed (regular h)))))

end Omega.AxisAffine
