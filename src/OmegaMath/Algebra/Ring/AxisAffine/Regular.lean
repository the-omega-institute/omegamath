/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Through
public import OmegaMath.Algebra.Ring.AxisAffine.Flats

/-!
Omega original.

The axiswise affine maps whose image is the image of an idempotent map: those whose multiplier
`a` satisfies `a * x * a = a` for some `x` on every axis.
-/

noncomputable section

@[expose] public section

namespace Omega.AxisAffine

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} {R : RingOps A relation}
  (law : R.Laws)
include law

/-- The image of a map `P` is the image of some idempotent map exactly when there is a family
`x` with `a * x * a = a` on every axis, where `a` is the multiplier of `P`. Narrowing: the
family `x` is one function on the axes, not a separate existence claim for each axis. In return
no premise on the axes is needed; for the form with a separate `x` on each axis see
`exists_idempotent_range_iff_axiswise`. -/
theorem exists_idempotent_range_iff (P : AxisAffine ι A) :
    Iff (Exists fun E : AxisAffine ι A => And (Idempotent R E) (SameRange R E P))
      (Exists fun x : ι → A =>
        ∀ i, R.eqv (R.mul (R.mul (P.mult i) (x i)) (P.mult i)) (P.mult i)) :=
  Iff.intro
    (fun h => Exists.elim h (fun E hE =>
      have fixed (y : ι → A) (hy : InRange R P y) : SamePoint R (act R E y) y :=
        (mem_range_act_iff law hE.left y).mp ((hE.right y).mpr hy)
      have at_zero := fixed P.shift (Exists.intro _ (act_zero law P))
      have at_one := fixed _ (Exists.intro _ (act_one law P))
      have absorbs (i : ι) : R.eqv (R.mul (E.mult i) (P.mult i)) (P.mult i) :=
        law.add_right_cancel (law.trans_symm
          (law.trans (law.add_left _ (law.symm (at_zero i)))
            (law.trans (law.symm (law.add_assoc _ _ (E.shift i)))
              (law.add_right (law.symm (law.mul_add _ _ (P.shift i))) _)))
          (law.symm (at_one i)))
      Exists.elim ((hE.right _).mp (Exists.intro _ (act_zero law E))) (fun y hy =>
        Exists.elim ((hE.right _).mp (Exists.intro _ (act_one law E))) (fun z hz =>
          Exists.intro (fun i => R.sub (z i) (y i)) (fun i =>
            have moved : R.eqv (R.mul (P.mult i) (z i))
                (R.add (E.mult i) (R.mul (P.mult i) (y i))) :=
              law.add_right_cancel (c := P.shift i) (law.trans (hz i)
                (law.trans (law.add_left _ (law.symm (hy i)))
                  (law.symm (law.add_assoc _ _ _))))
            law.trans (law.mul_right (law.trans (law.mul_sub _ _ _)
              (law.trans (law.add_right moved _) (law.add_sub_cancel _ _))) _)
              (absorbs i))))))
    (fun h => Exists.elim h (fun x hx =>
      let e : ι → A := fun i => R.mul (P.mult i) (x i)
      have he : AxisIdempotent R e := fun i =>
        law.symm_trans (law.mul_assoc _ (P.mult i) (x i)) (law.mul_right (hx i) (x i))
      have cancel (i : ι) : R.eqv (R.mul (R.sub R.one (e i)) (P.mult i)) R.zero :=
        law.trans (law.one_sub_mul _ _) ((law.sub_eq_zero_iff _ _).mpr (law.symm (hx i)))
      Exists.intro (through R P.shift e) (And.intro (through_idempotent law P.shift he)
        (fun z => Iff.trans (mem_range_through_iff law P.shift he z) (Iff.intro
          (fun hz => Exists.intro (fun i => R.mul (x i) (R.sub (z i) (P.shift i)))
            (fun i => law.trans (law.add_right (law.symm_trans (law.mul_assoc _ _ _)
                (law.symm ((law.sub_eq_zero_iff _ _).mp
                  (law.symm_trans (law.one_sub_mul (e i) _) (hz i)))))  _)
              (law.sub_add_cancel _ _)))
          (fun hz => Exists.elim hz (fun _ hy i =>
            law.trans (law.mul_left _ (law.symm ((law.add_eq_iff_eq_sub _ _ _).mp (hy i))))
              (law.symm_trans (law.mul_assoc _ _ _)
                (law.trans (law.mul_right (cancel i) _) (law.zero_mul _))))))))))

/-- If elements of the ring can be chosen on all axes at once, the image of `P` is the image of
some idempotent map exactly when on every axis there is an `x` with `a * x * a = a`. Here each
axis has its own existence claim, and the premise `AxisChoice` joins them into the one function
that `exists_idempotent_range_iff` asks for. Finitely many axes supply the premise, by
`FiniteIndex.axisChoice` and `AxisChoice.of_retract`. -/
theorem exists_idempotent_range_iff_axiswise (choice : AxisChoice ι A) (P : AxisAffine ι A) :
    Iff (Exists fun E : AxisAffine ι A => And (Idempotent R E) (SameRange R E P))
      (∀ i, Exists fun x : A => R.eqv (R.mul (R.mul (P.mult i) x) (P.mult i)) (P.mult i)) :=
  Iff.trans (exists_idempotent_range_iff law P) (Iff.intro
    (fun h i => Exists.elim h (fun x hx => Exists.intro (x i) (hx i)))
    (choice (fun i x => R.eqv (R.mul (R.mul (P.mult i) x) (P.mult i)) (P.mult i))))

end Omega.AxisAffine
