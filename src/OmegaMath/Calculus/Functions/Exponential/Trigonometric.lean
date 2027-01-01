/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Exponential.Addition

/-!
Omega original.

The addition formulas of the cosine and the sine and `cos² + sin² = 1`, at all rational arguments
and at every level. With `c = x + y` each formula compares the values at `t = 0` and `t = x` of a
function of `t` and `c - t` whose derivative is zero at every rational point.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (zero one)
open RatioInterval (Inside Ordered Overlap Mem point inside_refl)
open RatioInterval (mem_mul mem_neg_iff ordered_mul ordered_neg_iff mem_add_of_ordered)
open RatioInterval.Sequence (Convergent)

private theorem ordered_sum (I J K L : RatioInterval) : Ordered ((I.mul J).add (K.mul L)) :=
  RatioInterval.ordered_add (ordered_mul I J) (ordered_mul K L)

private theorem overlap_point (x : FiniteRatio) : Overlap (point x) (point x) :=
  (RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x)

/-- The right side `cos(x) cos(y) - sin(x) sin(y)` of the formula for `cos(x + y)` is a convergent
sequence. -/
theorem convergent_cos_formula {D E : RatioInterval} {x y : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point y) E) :
    Convergent (RatioInterval.Sequence.add
      (RatioInterval.Sequence.mul ((cos D).value x) ((cos E).value y))
      (RatioInterval.Sequence.neg
        (RatioInterval.Sequence.mul ((sin D).value x) ((sin E).value y)))) :=
  (((cos D).convergent_value hx).mul ((cos E).convergent_value hy)).add
    (((sin D).convergent_value hx).mul ((sin E).convergent_value hy)).neg

/-- The right side `sin(x) cos(y) + cos(x) sin(y)` of the formula for `sin(x + y)` is a convergent
sequence. -/
theorem convergent_sin_formula {D E : RatioInterval} {x y : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point y) E) :
    Convergent (RatioInterval.Sequence.add
      (RatioInterval.Sequence.mul ((sin D).value x) ((cos E).value y))
      (RatioInterval.Sequence.mul ((cos D).value x) ((sin E).value y))) :=
  (((sin D).convergent_value hx).mul ((cos E).convergent_value hy)).add
    (((cos D).convergent_value hx).mul ((sin E).convergent_value hy))

/-- The sum `cos(x)² + sin(x)²` of the products of the values is a convergent sequence. -/
theorem convergent_cos_sin_square {D E : RatioInterval} {x : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point x) E) :
    Convergent (RatioInterval.Sequence.add
      (RatioInterval.Sequence.mul ((cos D).value x) ((cos D).value x))
      (RatioInterval.Sequence.mul ((sin E).value x) ((sin E).value x))) :=
  (((cos D).convergent_value hx).mul ((cos D).convergent_value hx)).add
    (((sin E).convergent_value hy).mul ((sin E).convergent_value hy))

/-- `cos(x + y) = cos(x) cos(y) - sin(x) sin(y)`: the two sides overlap at every level, for all
rational `x` and `y` and whatever the three domains are. -/
theorem cos_add {D E F : RatioInterval} {x y : FiniteRatio} (hx : Inside (point x) D)
    (hy : Inside (point y) E) (h : Inside (point (x.add y)) F) :
    RatioInterval.Sequence.Overlap ((cos F).value (x.add y))
      (RatioInterval.Sequence.add
        (RatioInterval.Sequence.mul ((cos D).value x) ((cos E).value y))
        (RatioInterval.Sequence.neg
          (RatioInterval.Sequence.mul ((sin D).value x) ((sin E).value y)))) :=
  let c := x.add y
  let A := around x
  let B := (point c).add A.neg
  let C := cos A
  let S := sin A
  let C' := (cos B).reflect c (E := A) (inside_refl B)
  let S' := (sin B).reflect c (E := A) (inside_refl B)
  have hC' : S'.neg.neg.Primitive C'.value A := (primitive_cos B B).reflect c (inside_refl B)
  have hS' : C'.neg.Primitive S'.value A := (primitive_sin B B).reflect c (inside_refl B)
  have first : ((S.neg.mul C').add (C.mul S'.neg.neg)).Primitive (C.mul C').value A :=
    (primitive_cos A A).mul (inside_refl A) hC'
  have second : ((C.mul S').add (S.mul C'.neg)).Primitive (S.mul S').value A :=
    (primitive_sin A A).mul (inside_refl A) hS'
  have derivative : (((S.neg.mul C').add (C.mul S'.neg.neg)).add
      ((C.mul S').add (S.mul C'.neg)).neg).Primitive ((C.mul C').add (S.mul S').neg).value A :=
    first.add (inside_refl A) second.neg
  have vanish : ∀ t, Inside (point t) A → ∀ n, Mem zero
      ((((S.neg.mul C').add (C.mul S'.neg.neg)).add
        ((C.mul S').add (S.mul C'.neg)).neg).value t n) := fun t _ n =>
    let p := (C.value t n).lower
    let q := (S.value t n).lower
    let p' := (C'.value t n).lower
    let q' := (S'.value t n).lower
    have hp : Mem p (C.value t n) := RatioInterval.mem_lower _
    have hq : Mem q (S.value t n) := RatioInterval.mem_lower _
    have hp' : Mem p' (C'.value t n) := RatioInterval.mem_lower _
    have hq' : Mem q' (S'.value t n) := RatioInterval.mem_lower _
    RatioInterval.mem_congr
      (prove rationalRing rationalRingLaws
        (.cons p (.cons q (.cons p' (.cons q' (Variables.nil rationalRing)))))
        (.add (.add (.mul (.neg e1) e2) (.mul e0 (.neg (.neg e3))))
          (.neg (.add (.mul e0 e3) (.mul e1 (.neg e2))))) .zero rfl)
      (mem_add_of_ordered (ordered_sum _ _ _ _) ((ordered_neg_iff _).mpr (ordered_sum _ _ _ _))
        (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
          (mem_mul (mem_neg_iff.mpr hq) hp')
          (mem_mul hp (mem_neg_iff.mpr (mem_neg_iff.mpr hq'))))
        (mem_neg_iff.mpr (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
          (mem_mul hp hq') (mem_mul hq (mem_neg_iff.mpr hp')))))
  have h0 := zero_inside_around x
  overlap_of_constant derivative vanish h0 (self_inside_around x) ((cos F).nested_value h)
    (convergent_cos_formula hx hy).nested
    (fun n =>
      (RatioInterval.common_point (overlap_cos F B (reflected_zero x y) n)).elim (fun p hp =>
        let q := (S'.value zero n).lower
        have hq : Mem q (S'.value zero n) := RatioInterval.mem_lower _
        RatioInterval.overlap_of_mem ((cos F).ordered_value h n)
          (RatioInterval.ordered_add (ordered_mul _ _) ((ordered_neg_iff _).mpr (ordered_mul _ _)))
          hp.left (RatioInterval.mem_congr
            (prove rationalRing rationalRingLaws (.cons p (.cons q (Variables.nil rationalRing)))
              (.add (.mul .one e0) (.neg (.mul .zero e1))) e0 rfl)
            (mem_add_of_ordered (ordered_mul _ _) ((ordered_neg_iff _).mpr (ordered_mul _ _))
              (mem_mul (one_mem_cos_zero h0 n) hp.right)
              (mem_neg_iff.mpr (mem_mul (zero_mem_sin_zero h0 n) hq))))))
    (fun n => RatioInterval.overlap_add
      (RatioInterval.overlap_mul (overlap_cos A D (overlap_point x) n)
        (overlap_cos B E (reflected_self x y) n))
      (RatioInterval.overlap_neg_iff.mpr (RatioInterval.overlap_mul
        (overlap_sin A D (overlap_point x) n) (overlap_sin B E (reflected_self x y) n))))

/-- `sin(x + y) = sin(x) cos(y) + cos(x) sin(y)`: the two sides overlap at every level, for all
rational `x` and `y` and whatever the three domains are. -/
theorem sin_add {D E F : RatioInterval} {x y : FiniteRatio} (hx : Inside (point x) D)
    (hy : Inside (point y) E) (h : Inside (point (x.add y)) F) :
    RatioInterval.Sequence.Overlap ((sin F).value (x.add y))
      (RatioInterval.Sequence.add
        (RatioInterval.Sequence.mul ((sin D).value x) ((cos E).value y))
        (RatioInterval.Sequence.mul ((cos D).value x) ((sin E).value y))) :=
  let c := x.add y
  let A := around x
  let B := (point c).add A.neg
  let C := cos A
  let S := sin A
  let C' := (cos B).reflect c (E := A) (inside_refl B)
  let S' := (sin B).reflect c (E := A) (inside_refl B)
  have hC' : S'.neg.neg.Primitive C'.value A := (primitive_cos B B).reflect c (inside_refl B)
  have hS' : C'.neg.Primitive S'.value A := (primitive_sin B B).reflect c (inside_refl B)
  have first : ((C.mul C').add (S.mul S'.neg.neg)).Primitive (S.mul C').value A :=
    (primitive_sin A A).mul (inside_refl A) hC'
  have second : ((S.neg.mul S').add (C.mul C'.neg)).Primitive (C.mul S').value A :=
    (primitive_cos A A).mul (inside_refl A) hS'
  have derivative : (((C.mul C').add (S.mul S'.neg.neg)).add
      ((S.neg.mul S').add (C.mul C'.neg))).Primitive ((S.mul C').add (C.mul S')).value A :=
    first.add (inside_refl A) second
  have vanish : ∀ t, Inside (point t) A → ∀ n, Mem zero
      ((((C.mul C').add (S.mul S'.neg.neg)).add
        ((S.neg.mul S').add (C.mul C'.neg))).value t n) := fun t _ n =>
    let p := (C.value t n).lower
    let q := (S.value t n).lower
    let p' := (C'.value t n).lower
    let q' := (S'.value t n).lower
    have hp : Mem p (C.value t n) := RatioInterval.mem_lower _
    have hq : Mem q (S.value t n) := RatioInterval.mem_lower _
    have hp' : Mem p' (C'.value t n) := RatioInterval.mem_lower _
    have hq' : Mem q' (S'.value t n) := RatioInterval.mem_lower _
    RatioInterval.mem_congr
      (prove rationalRing rationalRingLaws
        (.cons p (.cons q (.cons p' (.cons q' (Variables.nil rationalRing)))))
        (.add (.add (.mul e0 e2) (.mul e1 (.neg (.neg e3))))
          (.add (.mul (.neg e1) e3) (.mul e0 (.neg e2)))) .zero rfl)
      (mem_add_of_ordered (ordered_sum _ _ _ _) (ordered_sum _ _ _ _)
        (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
          (mem_mul hp hp') (mem_mul hq (mem_neg_iff.mpr (mem_neg_iff.mpr hq'))))
        (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
          (mem_mul (mem_neg_iff.mpr hq) hq') (mem_mul hp (mem_neg_iff.mpr hp'))))
  have h0 := zero_inside_around x
  overlap_of_constant derivative vanish h0 (self_inside_around x) ((sin F).nested_value h)
    (convergent_sin_formula hx hy).nested
    (fun n =>
      (RatioInterval.common_point (overlap_sin F B (reflected_zero x y) n)).elim (fun p hp =>
        let q := (C'.value zero n).lower
        have hq : Mem q (C'.value zero n) := RatioInterval.mem_lower _
        RatioInterval.overlap_of_mem ((sin F).ordered_value h n) (ordered_sum _ _ _ _)
          hp.left (RatioInterval.mem_congr
            (prove rationalRing rationalRingLaws (.cons p (.cons q (Variables.nil rationalRing)))
              (.add (.mul .zero e1) (.mul .one e0)) e0 rfl)
            (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
              (mem_mul (zero_mem_sin_zero h0 n) hq)
              (mem_mul (one_mem_cos_zero h0 n) hp.right)))))
    (fun n => RatioInterval.overlap_add
      (RatioInterval.overlap_mul (overlap_sin A D (overlap_point x) n)
        (overlap_cos B E (reflected_self x y) n))
      (RatioInterval.overlap_mul (overlap_cos A D (overlap_point x) n)
        (overlap_sin B E (reflected_self x y) n)))

/-- `cos(x)² + sin(x)² = 1`: the sum of the products of the values overlaps one at every level, for
every rational `x` and whatever the domains are. -/
theorem cos_mul_self_add_sin_mul_self {D E : RatioInterval} {x : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point x) E) :
    RatioInterval.Sequence.Overlap (RatioInterval.Sequence.const one)
      (RatioInterval.Sequence.add
        (RatioInterval.Sequence.mul ((cos D).value x) ((cos D).value x))
        (RatioInterval.Sequence.mul ((sin E).value x) ((sin E).value x))) :=
  let A := around x
  let C := cos A
  let S := sin A
  have first : ((S.neg.mul C).add (C.mul S.neg)).Primitive (C.mul C).value A :=
    (primitive_cos A A).mul (inside_refl A) (primitive_cos A A)
  have second : ((C.mul S).add (S.mul C)).Primitive (S.mul S).value A :=
    (primitive_sin A A).mul (inside_refl A) (primitive_sin A A)
  have derivative : (((S.neg.mul C).add (C.mul S.neg)).add
      ((C.mul S).add (S.mul C))).Primitive ((C.mul C).add (S.mul S)).value A :=
    first.add (inside_refl A) second
  have vanish : ∀ t, Inside (point t) A → ∀ n, Mem zero
      ((((S.neg.mul C).add (C.mul S.neg)).add ((C.mul S).add (S.mul C))).value t n) :=
    fun t _ n =>
    let p := (C.value t n).lower
    let q := (S.value t n).lower
    have hp : Mem p (C.value t n) := RatioInterval.mem_lower _
    have hq : Mem q (S.value t n) := RatioInterval.mem_lower _
    RatioInterval.mem_congr
      (prove rationalRing rationalRingLaws (.cons p (.cons q (Variables.nil rationalRing)))
        (.add (.add (.mul (.neg e1) e0) (.mul e0 (.neg e1))) (.add (.mul e0 e1) (.mul e1 e0)))
        .zero rfl)
      (mem_add_of_ordered (ordered_sum _ _ _ _) (ordered_sum _ _ _ _)
        (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
          (mem_mul (mem_neg_iff.mpr hq) hp) (mem_mul hp (mem_neg_iff.mpr hq)))
        (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _) (mem_mul hp hq) (mem_mul hq hp)))
  have h0 := zero_inside_around x
  overlap_of_constant derivative vanish h0 (self_inside_around x)
    (RatioInterval.Sequence.convergent_const one).nested
    (convergent_cos_sin_square hx hy).nested
    (fun n => RatioInterval.overlap_of_mem (RatioInterval.ordered_point one)
      (ordered_sum _ _ _ _) (RatioInterval.mem_point one) (RatioInterval.mem_congr
        (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
          (.add (.mul .one .one) (.mul .zero .zero)) .one rfl)
        (mem_add_of_ordered (ordered_mul _ _) (ordered_mul _ _)
          (mem_mul (one_mem_cos_zero h0 n) (one_mem_cos_zero h0 n))
          (mem_mul (zero_mem_sin_zero h0 n) (zero_mem_sin_zero h0 n)))))
    (fun n => RatioInterval.overlap_add
      (RatioInterval.overlap_mul (overlap_cos A D (overlap_point x) n)
        (overlap_cos A D (overlap_point x) n))
      (RatioInterval.overlap_mul (overlap_sin A E (overlap_point x) n)
        (overlap_sin A E (overlap_point x) n)))

end Omega.PowerSeries
