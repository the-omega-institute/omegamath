/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Exponential.Basic
public import OmegaMath.Calculus.GridScheme.Exact.AreaSine
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlowBounds

/-!
Omega original.

The functions `x ↦ arsinh (c cos x)` and `τ ↦ arsinh (c exp τ)` for a real number `c`, with their
derivatives up to the fourth and the second order. With the hyperbolic tangent `T` of the function
and its first derivative `Y` the derivatives of the first function are `Y`, `-T (1 + Y²)`,
`-Y (1 + Y²) (1 - 3 T²)` and `T (1 + Y²) (1 - 3 T² + Y² (9 - 15 T²))`, and the derivatives of the
second function are `T` and `T (1 - T²)`.
-/

noncomputable section

@[expose] public section

namespace Omega.AreaSine

open Omega.Polynomial (Variables Expr prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber)
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (eqv_of_sum)

variable {D : RatioInterval} {W V : StreamExtension D}

private theorem primitive_shifted (c : RealNumber) :
    (constant D zero).Primitive
      (fun x => RatioInterval.Sequence.add ((constant D zero).value x) c.val) D :=
  Primitive.add_constant (primitive_constant D zero) c.property.ordered

private theorem value_shifted (c : RealNumber) : Eq
    ((constant D zero).add (ofStream D c.val c.property)).value
      (fun x => RatioInterval.Sequence.add ((constant D zero).value x) c.val) := rfl

private theorem zero_add_function (C : StreamExtension D) : ((constant D zero).add C).Agree C D :=
  prove (functionRing D) (functionRingLaws D) (.cons C (Variables.nil (functionRing D))) (.add .zero
      e0) e0 rfl

/-- The derivative of a constant function with a real value is zero. -/
theorem primitive_ofStream (c : RealNumber) :
    (constant D zero).Primitive (ofStream D c.val c.property).value D :=
  (Eq.subst (motive := fun U => (constant D zero).Primitive U D)
    (value_shifted c).symm (primitive_shifted c)).transfer
    ((functionRingLaws D).refl (constant D zero)) (zero_add_function _)

private theorem derivative_neg {f F : StreamExtension D} (h : f.Primitive F.value D) :
    f.neg.Primitive F.neg.value D := h.neg

private theorem derivative_add {f g F G : StreamExtension D} (h : f.Primitive F.value D)
    (k : g.Primitive G.value D) : (f.add g).Primitive (F.add G).value D := h.add (inside_refl D) k

private theorem derivative_mul {f g F G : StreamExtension D} (h : f.Primitive F.value D)
    (k : g.Primitive G.value D) : ((f.mul G).add (F.mul g)).Primitive (F.mul G).value D :=
  h.mul (inside_refl D) k

private theorem derivative_one : (constant D zero).Primitive (constant D one).value D :=
  primitive_constant D one

/-! ### Solutions of `w'' = -w` -/

/-- The function `arsinh w` and the polynomials in `T = w / √(1 + w²)` and `Y = w' / √(1 + w²)` that
are its derivatives if `w'' = -w`. -/
def waveProfile (W V : StreamExtension D) (k : Nat) : StreamExtension D :=
  let T := tangent W
  let Y := slope W V
  Nat.casesOn (motive := fun _ => StreamExtension D) k (height W) (fun k =>
    Nat.casesOn (motive := fun _ => StreamExtension D) k Y (fun k =>
      Nat.casesOn (motive := fun _ => StreamExtension D) k (T.mul ((constant D one).add (Y.mul
          Y))).neg (fun k =>
        Nat.casesOn (motive := fun _ => StreamExtension D) k
          ((Y.mul ((constant D one).add (Y.mul Y))).mul ((constant D one).add
              ((((constant D one).add (constant D one)).add (constant D one)).mul (T.mul
              T)).neg)).neg
          (fun _ => ((T.mul ((constant D one).add (Y.mul Y))).mul (((constant D one).add
              ((((constant D one).add (constant D one)).add (constant D one)).mul (T.mul
              T)).neg).add ((Y.mul Y).mul
              ((((((((((constant D one).add (constant D one)).add (constant D one)).add (constant D
              one)).add (constant D one)).add (constant D one)).add (constant D one)).add (constant
              D one)).add (constant D one)).add
              ((((((((((((((((constant D one).add (constant D one)).add (constant D one)).add
              (constant D one)).add (constant D one)).add (constant D one)).add (constant D
              one)).add (constant D one)).add (constant D one)).add (constant D one)).add (constant
              D one)).add (constant D one)).add (constant D one)).add (constant D one)).add
              (constant D one)).mul (T.mul T)).neg))))))))

private theorem primitive_second {T Y : StreamExtension D}
    (t : (Y.mul ((constant D one).add (T.mul T).neg)).Primitive T.value D)
        (y : (T.mul ((constant D one).add (Y.mul Y))).neg.Primitive Y.value D) :
    ((Y.mul ((constant D one).add (Y.mul Y))).mul ((constant D one).add ((((constant D one).add
        (constant D one)).add (constant D one)).mul (T.mul T)).neg)).neg.Primitive (T.mul
        ((constant D one).add (Y.mul Y))).neg.value D :=
  (derivative_neg (derivative_mul t (derivative_add derivative_one
      (derivative_mul y y)))).transfer
    (prove (functionRing D) (functionRingLaws D) (.cons Y (.cons T (Variables.nil (functionRing
        D)))) (.neg (.add (.mul (.mul e0 (.add .one (.neg (.mul e1 e1)))) (.add .one (.mul e0 e0)))
        (.mul e1 (.add .zero (.add (.mul (.neg (.mul e1 (.add .one (.mul e0 e0)))) e0) (.mul e0
        (.neg (.mul e1 (.add .one (.mul e0 e0)))))))))) (.neg (.mul (.mul e0 (.add .one (.mul e0
        e0))) (.add .one (.neg (.mul (.add (.add .one .one) .one) (.mul e1 e1)))))) rfl)
    ((functionRingLaws D).refl _)

private theorem primitive_third {T Y : StreamExtension D}
    (t : (Y.mul ((constant D one).add (T.mul T).neg)).Primitive T.value D)
        (y : (T.mul ((constant D one).add (Y.mul Y))).neg.Primitive Y.value D) :
    ((T.mul ((constant D one).add (Y.mul Y))).mul (((constant D one).add ((((constant D one).add
        (constant D one)).add (constant D one)).mul (T.mul T)).neg).add ((Y.mul Y).mul
        ((((((((((constant D one).add (constant D one)).add (constant D one)).add (constant D
        one)).add (constant D one)).add (constant D one)).add (constant D one)).add (constant D
        one)).add (constant D one)).add
        ((((((((((((((((constant D one).add (constant D one)).add (constant D one)).add (constant D
        one)).add (constant D one)).add (constant D one)).add (constant D one)).add (constant D
        one)).add (constant D one)).add (constant D one)).add (constant D one)).add (constant D
        one)).add (constant D one)).add (constant D one)).add (constant D one)).mul (T.mul
        T)).neg)))).Primitive
      ((Y.mul ((constant D one).add (Y.mul Y))).mul ((constant D one).add ((((constant D one).add
          (constant D one)).add (constant D one)).mul (T.mul T)).neg)).neg.value D :=
  have square := derivative_mul t t
  have cube := derivative_add (derivative_add square square) square
  (derivative_neg (derivative_mul
      (derivative_mul y (derivative_add derivative_one (derivative_mul y y)))
      (derivative_add derivative_one (derivative_neg cube)))).transfer
    (prove (functionRing D) (functionRingLaws D) (.cons T (.cons Y (Variables.nil (functionRing
        D)))) (.neg (.add (.mul (.add (.mul (.neg (.mul e0 (.add .one (.mul e1 e1)))) (.add .one
        (.mul e1 e1))) (.mul e1 (.add .zero (.add (.mul (.neg (.mul e0 (.add .one (.mul e1 e1))))
        e1) (.mul e1 (.neg (.mul e0 (.add .one (.mul e1 e1))))))))) (.add .one
        (.neg (.add (.add (.mul e0 e0) (.mul e0 e0)) (.mul e0 e0))))) (.mul (.mul e1 (.add .one
        (.mul e1 e1))) (.add .zero (.neg (.add (.add (.add (.mul (.mul e1 (.add .one (.neg (.mul e0
        e0)))) e0) (.mul e0 (.mul e1 (.add .one (.neg (.mul e0 e0)))))) (.add (.mul (.mul e1
        (.add .one (.neg (.mul e0 e0)))) e0) (.mul e0 (.mul e1 (.add .one (.neg (.mul e0 e0)))))))
        (.add (.mul (.mul e1 (.add .one (.neg (.mul e0 e0)))) e0) (.mul e0 (.mul e1 (.add .one
        (.neg (.mul e0 e0)))))))))))) (.mul (.mul e0 (.add .one (.mul e1 e1))) (.add (.add .one
        (.neg (.mul (.add (.add .one .one) .one) (.mul e0 e0)))) (.mul (.mul e1 e1)
        (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) (.neg (.mul
        (.add (.add (.add (.add (.add
        (.add (.add (.add (.add (.add (.add (.add (.add (.add .one .one) .one) .one) .one) .one)
        .one) .one) .one) .one) .one) .one) .one) .one) .one) (.mul e0 e0))))))) rfl)
    (prove (functionRing D) (functionRingLaws D) (.cons Y (.cons T (Variables.nil (functionRing
        D)))) (.neg (.mul (.mul e0 (.add .one (.mul e0 e0))) (.add .one
        (.neg (.add (.add (.mul e1 e1) (.mul e1 e1)) (.mul e1 e1)))))) (.neg (.mul (.mul e0
        (.add .one (.mul e0 e0))) (.add .one (.neg (.mul (.add (.add .one .one) .one) (.mul e1
        e1)))))) rfl)

/-- If `w'' = -w`, the polynomials are successive derivatives of `arsinh w`. -/
theorem successive_waveProfile (s : W.StaysIn D symmetricUnit) (p : V.Primitive W.value D)
    (q : W.neg.Primitive V.value D) : Successive (waveProfile W V) 4 D :=
  have t := primitive_tangent s p
  have y : ((tangent W).mul ((constant D one).add ((slope W V).mul (slope W V)))).neg.Primitive
      (slope W V).value D :=
    have generic (A Y : StreamExtension D) :
        ((W.neg.mul A).add ((W.mul A).mul (Y.mul Y)).neg).Agree ((W.mul A).mul ((constant D one).add
            (Y.mul Y))).neg D :=
      prove (functionRing D) (functionRingLaws D) (.cons W (.cons A (.cons Y (Variables.nil
          (functionRing D))))) (.add (.mul (.neg e0) e1) (.neg (.mul (.mul e0 e1) (.mul e2 e2))))
          (.neg (.mul (.mul e0 e1) (.add .one (.mul e2 e2)))) rfl
    (primitive_slope s p q).transfer (generic (scale W) (slope W V))
      ((functionRingLaws D).refl (slope W V))
  let P (k : Nat) : Prop := (waveProfile W V k.succ).Primitive (waveProfile W V k).value D
  fun k =>
    Nat.casesOn (motive := fun k => Nat.lt k 4 → P k) k (fun _ => primitive_height s p) (fun k =>
      Nat.casesOn (motive := fun k => Nat.lt k.succ 4 → P k.succ) k (fun _ => y) (fun k =>
        Nat.casesOn (motive := fun k => Nat.lt k.succ.succ 4 → P k.succ.succ) k
          (fun _ => primitive_second t y) (fun k =>
            Nat.casesOn (motive := fun k => Nat.lt k.succ.succ.succ 4 → P k.succ.succ.succ) k
              (fun _ => primitive_third t y)
              (fun k h => False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))))))

/-! ### Solutions of `w' = w` -/

/-- The function `arsinh w` and the polynomials `T` and `T (1 - T²)` in `T = w / √(1 + w²)` that are
its derivatives if `w' = w`. -/
def growthProfile (W : StreamExtension D) (k : Nat) : StreamExtension D :=
  let T := tangent W
  Nat.casesOn (motive := fun _ => StreamExtension D) k (height W) (fun k =>
    Nat.casesOn (motive := fun _ => StreamExtension D) k T (fun _ => (T.mul ((constant D one).add
        (T.mul T).neg))))

/-- If `w' = w`, the polynomials are successive derivatives of `arsinh w`. -/
theorem successive_growthProfile (s : W.StaysIn D symmetricUnit) (p : W.Primitive W.value D) :
    Successive (growthProfile W) 2 D :=
  let P (k : Nat) : Prop := (growthProfile W k.succ).Primitive (growthProfile W k).value D
  fun k =>
    Nat.casesOn (motive := fun k => Nat.lt k 2 → P k) k (fun _ => primitive_height s p) (fun k =>
      Nat.casesOn (motive := fun k => Nat.lt k.succ 2 → P k.succ) k
        (fun _ => primitive_tangent s p)
        (fun k h => False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ h)))))

end Omega.AreaSine
