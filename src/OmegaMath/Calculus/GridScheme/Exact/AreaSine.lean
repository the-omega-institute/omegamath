/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Root
public import OmegaMath.Calculus.GridScheme.Exact.Values
public import OmegaMath.Data.FiniteRatio.Comparison

/-!
Omega original.

The inverse of the hyperbolic sine on `[-1, 1]`, defined as the primitive of `1 / √(1 + x²)` that is
zero at zero, and its compositions with a function `w` whose values lie in `[-1, 1]`. With
`A = 1 / √(1 + w²)` the function `arsinh w` has the derivative `Y = w' A`, and the product
`T = w A`, which is the hyperbolic tangent of `arsinh w`, has the derivative `Y (1 - T²)`. If
`w'' = -w`, the derivative of `Y` is `-T (1 + Y²)`. Hence all derivatives of `arsinh w` are
polynomials in `T` and `Y`.
-/

noncomputable section

@[expose] public section

namespace Omega.AreaSine

open Omega.Polynomial (Variables Expr prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (eqv_of_sum)

/-- The interval `[-1, 1]`. -/
def symmetricUnit : RatioInterval := RatioInterval.ball one

/-- The endpoints of `[-1, 1]` are in order. -/
theorem ordered_symmetricUnit : Ordered symmetricUnit := FiniteRatio.ble_iff.mp rfl

/-- Zero lies in `[-1, 1]`. -/
theorem zero_inside : Inside (point zero) symmetricUnit :=
  And.intro (FiniteRatio.ble_iff.mp rfl) (FiniteRatio.ble_iff.mp rfl)

/-- The inverse of the hyperbolic sine on `[-1, 1]`: the integral of `1 / √(1 + x²)` from zero. -/
def areaSine : StreamExtension symmetricUnit :=
  (Arctangent.inverseRoot symmetricUnit).primitiveFrom zero zero_inside

/-- The derivative of the inverse of the hyperbolic sine is `1 / √(1 + x²)`. -/
theorem primitive_areaSine :
    (Arctangent.inverseRoot symmetricUnit).Primitive areaSine.value symmetricUnit :=
  (Arctangent.inverseRoot symmetricUnit).primitive_primitiveFrom zero_inside

/-- The inverse of the hyperbolic sine is zero at zero. -/
theorem areaSine_zero : areaSine.HasValue zero zero :=
  (Arctangent.inverseRoot symmetricUnit).hasValue_primitiveFrom zero_inside

/-! ### Compositions -/

variable {D : RatioInterval} {W V U : StreamExtension D}

/-- The function `arsinh w`. -/
def height (W : StreamExtension D) : StreamExtension D :=
  areaSine.compose W (fun _ => ordered_symmetricUnit)

/-- The function `1 / √(1 + w²)`. -/
def scale (W : StreamExtension D) : StreamExtension D :=
  (Arctangent.inverseRoot symmetricUnit).compose W (fun _ => ordered_symmetricUnit)

/-- The function `w / √(1 + w²)`, the hyperbolic tangent of `arsinh w`. -/
def tangent (W : StreamExtension D) : StreamExtension D := W.mul (scale W)

/-- The function `v / √(1 + w²)`; for `v = w'` it is the derivative of `arsinh w`. -/
def slope (W V : StreamExtension D) : StreamExtension D := V.mul (scale W)

/-- The derivative of `arsinh w` is `w' / √(1 + w²)`. -/
theorem primitive_height (s : W.StaysIn D symmetricUnit) (p : V.Primitive W.value D) :
    (slope W V).Primitive (height W).value D :=
  (primitive_areaSine.compose p (inside_refl D) s (fun _ => ordered_symmetricUnit)).transfer
    (prove (functionRing D) (functionRingLaws D) (.cons (scale W) (.cons V (Variables.nil
        (functionRing D)))) (.mul e0 e1) (.mul e1 e0) rfl) ((functionRingLaws D).refl (height W))

/-- The derivative of `1 / √(1 + w²)` is `-w w' (1 / √(1 + w²))³`. -/
theorem primitive_scale (s : W.StaysIn D symmetricUnit) (p : V.Primitive W.value D) :
    (((W.mul ((scale W).mul (scale W))).mul (scale W)).neg.mul V).Primitive (scale W).value D :=
  let I := symmetricUnit
  let A := Arctangent.inverseRoot I
  have o : Ordered D → Ordered I := fun _ => ordered_symmetricUnit
  have i := inside_refl D
  have outer (G : StreamExtension I) : (G.compose W o).Agree (G.compose W o) D := .refl _ i
  have square : ((Arctangent.slope I).compose W o).Agree ((scale W).mul (scale W)) D :=
    (functionRingLaws D).trans
      (Agree.compose (G' := A.mul A) (fun _ hp _ => RatioInterval.Sequence.overlap_symm
        (Arctangent.inverseRoot_mul_self hp)) (.refl W i) i i s s o o)
      ((outer A).compose_mul (outer A))
  have inner : ((identity I).compose W o).Agree W D :=
    fun _ hx => W.overlap_confine i s hx
  ((Arctangent.primitive_inverseRoot I).compose p i s o).transfer
    ((functionRingLaws D).mul_congr ((inner.compose_mul square).compose_mul (outer A)).compose_neg
      ((functionRingLaws D).refl V)) ((functionRingLaws D).refl (scale W))

/-- The derivative of `T = w / √(1 + w²)` is `Y (1 - T²)` with `Y = w' / √(1 + w²)`. -/
theorem primitive_tangent (s : W.StaysIn D symmetricUnit) (p : V.Primitive W.value D) :
    ((slope W V).mul ((constant D one).add ((tangent W).mul (tangent W)).neg)).Primitive (tangent
        W).value D :=
  have generic (A : StreamExtension D) :
      ((V.mul A).add (W.mul (((W.mul (A.mul A)).mul A).neg.mul V))).Agree ((V.mul A).mul
          ((constant D one).add ((W.mul A).mul (W.mul A)).neg)) D :=
    prove (functionRing D) (functionRingLaws D) (.cons V (.cons A (.cons W (Variables.nil
        (functionRing D))))) (.add (.mul e0 e1) (.mul e2 (.mul (.neg (.mul (.mul e2 (.mul e1 e1))
        e1)) e0))) (.mul (.mul e0 e1) (.add .one (.neg (.mul (.mul e2 e1) (.mul e2 e1))))) rfl
  (Primitive.mul (inside_refl D) p (primitive_scale s p)).transfer (generic (scale W))
    ((functionRingLaws D).refl (tangent W))

/-- If `w''` is the derivative of `w'`, the derivative of `Y = w' / √(1 + w²)` is
`w'' / √(1 + w²) - T Y²`. -/
theorem primitive_slope (s : W.StaysIn D symmetricUnit) (p : V.Primitive W.value D)
    (q : U.Primitive V.value D) :
    ((U.mul (scale W)).add ((tangent W).mul ((slope W V).mul (slope W V))).neg).Primitive
      (slope W V).value D :=
  have generic (A : StreamExtension D) :
      ((U.mul A).add (V.mul (((W.mul (A.mul A)).mul A).neg.mul V))).Agree ((U.mul A).add
          ((W.mul A).mul ((V.mul A).mul (V.mul A))).neg) D :=
    prove (functionRing D) (functionRingLaws D) (.cons U (.cons A (.cons V (.cons W (Variables.nil
        (functionRing D)))))) (.add (.mul e0 e1) (.mul e2 (.mul (.neg (.mul (.mul e3 (.mul e1 e1))
        e1)) e2))) (.add (.mul e0 e1) (.neg (.mul (.mul e3 e1) (.mul (.mul e2 e1) (.mul e2 e1)))))
        rfl
  (Primitive.mul (inside_refl D) q (primitive_scale s p)).transfer (generic (scale W))
    ((functionRingLaws D).refl (slope W V))

end Omega.AreaSine
