/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Commute

/-!
Omega original.

The idempotent axiswise affine maps that fix a given point. They correspond to the families of
idempotent elements, one on each axis. When idempotent elements are central, as they are over a
commutative ring, the maps form a Boolean algebra.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace RingOps

/-- In a commutative ring every idempotent element is central. -/
theorem centralIdempotents_of_mul_comm {A : Type u} {relation : A → A → Prop}
    {R : RingOps A relation} (h : ∀ a b, R.eqv (R.mul a b) (R.mul b a)) :
    R.CentralIdempotents :=
  fun e _ x => h e x

end RingOps

namespace AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The map with multiplier `e` that fixes the point `c`: `x ↦ e * x + (1 - e) * c`. -/
def through (c e : ι → A) : AxisAffine ι A :=
  ⟨e, fun i => R.mul (R.sub R.one (e i)) (c i)⟩

/-- Every entry of the family is idempotent. -/
def AxisIdempotent (e : ι → A) : Prop := ∀ i, R.IsIdempotent (e i)

variable {R} (law : R.Laws)
include law

/-- The map through `c` fixes `c`, for any multiplier. -/
theorem through_fix (c e : ι → A) : SamePoint R (act R (through R c e) c) c := fun i =>
  law.trans (law.add_left _ (law.one_sub_mul (e i) (c i))) (law.add_sub_cancel_left _ _)

/-- The map through `c` with idempotent multipliers is idempotent. -/
theorem through_idempotent (c : ι → A) {e : ι → A} (he : AxisIdempotent R e) :
    Idempotent R (through R c e) :=
  (idempotent_iff law _).mpr (fun i => And.intro (he i)
    (law.symm_trans (law.mul_assoc _ _ _)
      (law.trans (law.mul_right (law.mul_one_sub_self (he i)) _) (law.zero_mul _))))

/-- Two maps through `c` are equal exactly when their multipliers are. -/
theorem through_same_iff (c e f : ι → A) :
    Iff (Same R (through R c e) (through R c f)) (SamePoint R e f) :=
  Iff.intro (fun h i => (h i).left) (fun h => same_of_mult_of_act law (c := c) h (fun i =>
    law.trans_symm (through_fix law c e i) (through_fix law c f i)))

/-- A map that fixes `c` is the map through `c` with the same multipliers. -/
theorem same_through_of_fix {P : AxisAffine ι A} {c : ι → A}
    (h : SamePoint R (act R P c) c) : Same R (through R c P.mult) P :=
  same_of_mult_of_act law (c := c) (fun _ => law.refl _) (fun i =>
    law.trans_symm (through_fix law c P.mult i) (h i))

/-- The map through `c` with product multipliers is the composite of the maps through `c`. -/
theorem through_mul (c e f : ι → A) :
    Same R (through R c (fun i => R.mul (e i) (f i)))
      (comp R (through R c e) (through R c f)) :=
  same_of_mult_of_act law (c := c) (fun _ => law.refl _) (fun i =>
    law.trans_symm (through_fix law c _ i) (law.trans (act_comp law _ _ c i)
      (law.trans (act_congr law (same_refl law _) (through_fix law c f) i)
        (through_fix law c e i))))

/-- The map through `c` with complementary multipliers has shift `e * c`. -/
theorem through_one_sub (c e : ι → A) :
    Same R (through R c (fun i => R.sub R.one (e i)))
      ⟨fun i => R.sub R.one (e i), fun i => R.mul (e i) (c i)⟩ := fun i =>
  And.intro (law.refl _) (law.mul_right (law.sub_sub_self R.one (e i)) (c i))

/-- A point lies in the image of the map through `c` with idempotent multipliers `e` exactly
when `1 - e` annihilates its displacement from `c`. -/
theorem mem_range_through_iff (c : ι → A) {e : ι → A} (he : AxisIdempotent R e) (x : ι → A) :
    Iff (InRange R (through R c e) x)
      (∀ i, R.eqv (R.mul (R.sub R.one (e i)) (R.sub (x i) (c i))) R.zero) :=
  have point (i : ι) : Iff (R.eqv (act R (through R c e) x i) (x i))
      (R.eqv (R.mul (R.sub R.one (e i)) (R.sub (x i) (c i))) R.zero) :=
    Iff.intro
      (fun h => law.trans (law.mul_sub _ (x i) (c i)) ((law.sub_eq_zero_iff _ _).mpr
        (law.trans_symm (law.one_sub_mul (e i) (x i))
          ((law.add_eq_iff_eq_sub _ _ _).mp (law.trans (law.add_comm _ _) h)))))
      (fun h => law.trans (law.add_left _ (law.trans
          (law.symm ((law.sub_eq_zero_iff _ _).mp (law.symm_trans (law.mul_sub _ _ _) h)))
          (law.one_sub_mul (e i) (x i))))
        (law.add_sub_cancel_left _ _))
  Iff.trans (mem_range_act_iff law (through_idempotent law c he) x)
    (Iff.intro (fun h i => (point i).mp (h i)) (fun h i => (point i).mpr (h i)))

/-- The image of the map through `c` with multipliers `e` is contained in the image of the one
with idempotent multipliers `f` exactly when `f * e = e`. -/
theorem range_through_subset_iff (c e : ι → A) {f : ι → A} (hf : AxisIdempotent R f) :
    Iff (∀ x, InRange R (through R c e) x → InRange R (through R c f) x)
      (∀ i, R.eqv (R.mul (f i) (e i)) (e i)) :=
  Iff.trans (range_subset_iff law (through R c e) (through_idempotent law c hf))
    (Iff.intro (fun h i => (h i).left) (fun h =>
      same_trans law (same_symm law (through_mul law c f e))
        ((through_same_iff law c _ _).mpr h)))

/-- For commuting idempotent multipliers, the image of the map through `c` with the join
`e + f - e * f` is the set of all `x + y - c` with `x` and `y` in the two images. -/
theorem range_through_join (c : ι → A) {e f : ι → A} (he : AxisIdempotent R e)
    (hf : AxisIdempotent R f)
    (hc : ∀ i, R.eqv (R.mul (e i) (f i)) (R.mul (f i) (e i))) (z : ι → A) :
    Iff (InRange R (through R c (fun i => R.join (e i) (f i))) z)
      (Exists fun x : ι → A => Exists fun y : ι → A =>
        And (InRange R (through R c e) x) (And (InRange R (through R c f) y)
          (SamePoint R z (fun i => R.sub (R.add (x i) (y i)) (c i))))) :=
  have hj : AxisIdempotent R (fun i => R.join (e i) (f i)) := fun i =>
    law.isIdempotent_join (he i) (hf i) (hc i)
  have swap (i : ι) : R.eqv (R.mul (R.sub R.one (e i)) (R.sub R.one (f i)))
      (R.mul (R.sub R.one (f i)) (R.sub R.one (e i))) :=
    law.one_sub_comm (law.symm (law.one_sub_comm (law.symm (hc i))))
  have join (i : ι) (d : A) : R.eqv (R.mul (R.sub R.one (R.join (e i) (f i))) d)
      (R.mul (R.sub R.one (e i)) (R.mul (R.sub R.one (f i)) d)) :=
    law.trans (law.mul_right (law.one_sub_join (e i) (f i)) d) (law.mul_assoc _ _ d)
  have join' (i : ι) (d : A) : R.eqv (R.mul (R.sub R.one (R.join (e i) (f i))) d)
      (R.mul (R.sub R.one (f i)) (R.mul (R.sub R.one (e i)) d)) :=
    law.trans (law.mul_right (law.trans (law.one_sub_join (e i) (f i)) (swap i)) d)
      (law.mul_assoc _ _ d)
  have shifted (a b : A) : R.eqv (R.sub (R.add a b) a) b :=
    law.trans (law.add_right (law.add_comm a b) _) (law.add_sub_cancel b a)
  Iff.trans (mem_range_through_iff law c hj z) (Iff.intro
    (fun h =>
      let d : ι → A := fun i => R.sub (z i) (c i)
      Exists.intro (fun i => R.add (c i) (R.mul (e i) (d i)))
        (Exists.intro (fun i => R.add (c i) (R.mul (R.sub R.one (e i)) (d i)))
          (And.intro
            ((mem_range_through_iff law c he _).mpr (fun i =>
              law.trans (law.mul_left _ (shifted (c i) _))
                (law.symm_trans (law.mul_assoc _ (e i) _)
                  (law.trans (law.mul_right (law.one_sub_mul_self (he i)) _)
                    (law.zero_mul _)))))
            (And.intro
              ((mem_range_through_iff law c hf _).mpr (fun i =>
                law.trans (law.mul_left _ (shifted (c i) _))
                  (law.symm_trans (join' i (d i)) (h i))))
              (fun i =>
                have parts : R.eqv (R.add (R.mul (e i) (d i))
                    (R.mul (R.sub R.one (e i)) (d i))) (d i) :=
                  law.trans (law.add_left _ (law.one_sub_mul (e i) (d i)))
                    (law.add_sub_cancel_left _ _)
                law.symm (law.trans (law.sub_congr (law.trans
                    (law.add_add_add_comm (c i) _ (c i) _) (law.trans
                      (law.add_left _ parts) (law.trans (law.add_left _
                        (law.add_comm (z i) (R.neg (c i)))) (law.trans
                          (law.symm (law.add_assoc _ (R.neg (c i)) (z i)))
                          (law.add_right (law.add_sub_cancel (c i) (c i)) (z i))))))
                    (law.refl (c i))) (shifted (c i) (z i))))))))
    (fun h => Exists.elim h (fun x hx => Exists.elim hx (fun y hy =>
      have left := (mem_range_through_iff law c he x).mp hy.left
      have right := (mem_range_through_iff law c hf y).mp hy.right.left
      fun i =>
        have displaced : R.eqv (R.sub (z i) (c i))
            (R.add (R.sub (x i) (c i)) (R.sub (y i) (c i))) :=
          law.trans (law.add_right (hy.right.right i) _) (law.trans
            (law.add_assoc _ (R.neg (c i)) (R.neg (c i)))
            (law.add_add_add_comm (x i) (y i) _ _))
        law.trans (law.mul_left _ displaced) (law.trans (law.mul_add _ _ _)
          (law.trans (law.add_congr
            (law.trans (join' i _) (law.trans (law.mul_left _ (left i)) (law.mul_zero _)))
            (law.trans (join i _) (law.trans (law.mul_left _ (right i)) (law.mul_zero _))))
            (law.add_zero _)))))))

/-- If idempotent elements are central, in particular over a commutative ring, the idempotent
maps fixing a point `c` correspond one to one with the families of idempotent elements, one on
each axis. Under this correspondence the meet `e * f` is composition, the complement `1 - e`
has shift `e * c`, the order `e * f = e` is inclusion of images, the image of a meet is the
intersection of the images, and the image of a join is the set of all `x + y - c` with `x` and
`y` in the two images. -/
theorem through_boolean (central : R.CentralIdempotents) (c : ι → A) :
    And (And (∀ e, AxisIdempotent R e → And (Idempotent R (through R c e))
          (SamePoint R (act R (through R c e) c) c))
        (And (∀ e f, Iff (Same R (through R c e) (through R c f)) (SamePoint R e f))
          (∀ P, Idempotent R P → SamePoint R (act R P c) c →
            Exists fun e => And (AxisIdempotent R e) (Same R (through R c e) P))))
      (∀ e f, AxisIdempotent R e → AxisIdempotent R f →
        And (And (AxisIdempotent R (fun i => R.mul (e i) (f i)))
            (And (AxisIdempotent R (fun i => R.join (e i) (f i)))
              (AxisIdempotent R (fun i => R.sub R.one (e i)))))
          (And (Same R (through R c (fun i => R.mul (e i) (f i)))
              (comp R (through R c e) (through R c f)))
            (And (Same R (through R c (fun i => R.sub R.one (e i)))
                ⟨fun i => R.sub R.one (e i), fun i => R.mul (e i) (c i)⟩)
              (And (Iff (∀ i, R.eqv (R.mul (e i) (f i)) (e i))
                  (∀ x, InRange R (through R c e) x → InRange R (through R c f) x))
                (And (∀ x, Iff (InRange R (through R c (fun i => R.mul (e i) (f i))) x)
                    (And (InRange R (through R c e) x) (InRange R (through R c f) x)))
                  (∀ z, Iff (InRange R (through R c (fun i => R.join (e i) (f i))) z)
                    (Exists fun x : ι → A => Exists fun y : ι → A =>
                      And (InRange R (through R c e) x) (And (InRange R (through R c f) y)
                        (SamePoint R z
                          (fun i => R.sub (R.add (x i) (y i)) (c i))))))))))) :=
  And.intro
    (And.intro (fun e he => And.intro (through_idempotent law c he) (through_fix law c e))
      (And.intro (through_same_iff law c) (fun P hP hc => Exists.intro P.mult
        (And.intro (fun i => ((idempotent_iff law P).mp hP i).left)
          (same_through_of_fix law hc)))))
    (fun e f he hf =>
      have hc (i : ι) : R.eqv (R.mul (e i) (f i)) (R.mul (f i) (e i)) :=
        central (e i) (he i) (f i)
      And.intro
        (And.intro (fun i => law.isIdempotent_mul (he i) (hf i) (hc i))
          (And.intro (fun i => law.isIdempotent_join (he i) (hf i) (hc i))
            (fun i => law.isIdempotent_one_sub (he i))))
        (And.intro (through_mul law c e f) (And.intro (through_one_sub law c e)
          (And.intro (Iff.trans
              (Iff.intro (fun h i => law.symm_trans (hc i) (h i))
                (fun h i => law.trans (hc i) (h i)))
              (Iff.symm (range_through_subset_iff law c e hf)))
            (And.intro
              (fun x => Iff.trans (inRange_iff_of_same law (through_mul law c e f) x)
                (range_comp_of_commute law (through_idempotent law c he)
                  (through_idempotent law c hf)
                  (commute_of_fixed law (c := c) hc (through_fix law c e)
                    (through_fix law c f)) x))
              (range_through_join law c he hf hc))))))

end AxisAffine
end Omega
