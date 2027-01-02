/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Ring
public import OmegaMath.Calculus.Functions.Elementary.Reciprocal
public import OmegaMath.Calculus.Functions.Logarithm.Basic

/-!
Omega original.

Functions with rational values at rational points. `F.HasValue x c` says that the value of the
stream function `F` at the rational number `x` is the rational number `c`. The rules for sums,
products, negatives, reciprocals and compositions reduce the agreement of two rational functions to
an identity between ratios. The second part defines the primitive of a function that is zero at a
given point.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (const overlap_trans_of_convergent convergent_const overlap_const)

variable {D E K : RatioInterval}

/-! ### Rational values -/

/-- The value of `F` at the rational number `x` is the rational number `c`: every level of the value
contains `c`. -/
def HasValue (F : StreamExtension D) (x c : FiniteRatio) : Prop :=
  RatioInterval.Sequence.Overlap (F.value x) (const c)

variable {F G : StreamExtension D} {x y c d : FiniteRatio}

/-- A rational value may be replaced by an equal ratio. -/
theorem HasValue.congr (h : F.HasValue x c) (e : Equivalent c d) : F.HasValue x d := fun n =>
  RatioInterval.overlap_congr (RatioInterval.same_refl _) (RatioInterval.Sequence.point_congr e)
    (h n)

/-- A function with a rational value at `x` has one value there. -/
theorem HasValue.unique (hx : Inside (point x) D) (h : F.HasValue x c) (g : F.HasValue x d) :
    Equivalent c d := RatioInterval.Sequence.equivalent_of_overlap_const
  (overlap_trans_of_convergent (convergent_const c).nested (F.convergent_value hx)
    (convergent_const d).nested (RatioInterval.Sequence.overlap_symm h) g)

/-- The constant function has its constant as value. -/
theorem hasValue_constant (c x : FiniteRatio) : (constant D c).HasValue x c :=
  RatioInterval.Sequence.overlap_self_iff.mpr (convergent_const c).ordered

/-- The identity has the value `x` at `x`. -/
theorem hasValue_identity (x : FiniteRatio) : (identity D).HasValue x x :=
  RatioInterval.Sequence.overlap_self_iff.mpr (convergent_const x).ordered

/-- The value of a sum is the sum of the values. -/
theorem HasValue.add (h : F.HasValue x c) (g : G.HasValue x d) :
    (F.add G).HasValue x (c.add d) := RatioInterval.Sequence.overlap_add h g

/-- The value of a negative is the negative of the value. -/
theorem HasValue.neg (h : F.HasValue x c) : F.neg.HasValue x c.neg :=
  RatioInterval.Sequence.overlap_neg h

/-- The value of a product is the product of the values. -/
theorem HasValue.mul (h : F.HasValue x c) (g : G.HasValue x d) :
    (F.mul G).HasValue x (c.mul d) := fun n =>
  RatioInterval.overlap_congr (RatioInterval.same_refl _) (Integral.point_mul_point c d)
    (RatioInterval.overlap_mul (h n) (g n))

/-- The value of a multiple is the multiple of the value. -/
theorem HasValue.smul (h : F.HasValue x c) (k : FiniteRatio) :
    (F.smul k).HasValue x (k.mul c) := fun n =>
  RatioInterval.overlap_congr (RatioInterval.same_refl _) (Integral.point_mul_point k c)
    (RatioInterval.overlap_mul ((RatioInterval.overlap_self_iff _).mpr
      (RatioInterval.ordered_point k)) (h n))

/-- Functions with equal rational values agree. -/
theorem agree_of_hasValue {G : StreamExtension E} {f g : FiniteRatio → FiniteRatio}
    (h : ∀ x, Inside (point x) K → F.HasValue x (f x))
    (k : ∀ x, Inside (point x) K → G.HasValue x (g x))
    (e : ∀ x, Inside (point x) K → Equivalent (f x) (g x)) (hD : Inside K D) (hE : Inside K E) :
    F.Agree G K := fun x hx =>
  overlap_trans_of_convergent (F.nested_value (inside_trans hx hD)) (convergent_const (g x))
    (G.nested_value (inside_trans hx hE)) ((h x hx).congr (e x hx))
    (RatioInterval.Sequence.overlap_symm (k x hx))

/-- A derivative with rational values may be replaced by every function with equal rational
values. -/
theorem Primitive.of_hasValue {G : StreamExtension E} {U : FiniteRatio → Nat → RatioInterval}
    {f g : FiniteRatio → FiniteRatio} (p : F.Primitive U K) (hD : Inside K D) (hE : Inside K E)
    (c : ∀ x, Inside (point x) K → RatioInterval.Sequence.Convergent (U x))
    (h : ∀ x, Inside (point x) K → F.HasValue x (f x))
    (k : ∀ x, Inside (point x) K → G.HasValue x (g x))
    (e : ∀ x, Inside (point x) K → Equivalent (f x) (g x)) : G.Primitive U K :=
  p.of_agree hD hE c (agree_of_hasValue h k e hD hE)

/-- A function whose rational values lie in an interval has its values in that interval. -/
theorem staysIn_of_hasValue {f : FiniteRatio → FiniteRatio}
    (h : ∀ x, Inside (point x) K → F.HasValue x (f x))
    (e : ∀ x, Inside (point x) K → Inside (point (f x)) E) : F.StaysIn K E := fun x hx n =>
  RatioInterval.overlap_of_inside (RatioInterval.ordered_point (f x)) (h x hx n) (e x hx)

/-- If `F` has the rational value `c` at `x`, the composition has the value of the outer function
at `c`. -/
theorem HasValue.overlap_compose {H : StreamExtension E} {o : Ordered D → Ordered E}
    (h : F.HasValue x c) (hK : Inside K D) (s : F.StaysIn K E) (hx : Inside (point x) K)
    (hc : Inside (point c) E) :
    RatioInterval.Sequence.Overlap ((H.compose F o).value x) (H.value c) :=
  H.overlap_compose F o hK s hx (convergent_const c) (fun _ => hc) h

/-- A composition of functions with rational values has the rational value of the outer function. -/
theorem HasValue.compose {H : StreamExtension E} {o : Ordered D → Ordered E}
    (h : F.HasValue x c) (g : H.HasValue c d) (hK : Inside K D) (s : F.StaysIn K E)
    (hx : Inside (point x) K) (hc : Inside (point c) E) : (H.compose F o).HasValue x d :=
  overlap_trans_of_convergent ((H.compose F o).nested_value (inside_trans hx hK))
    (H.convergent_value hc) (convergent_const d).nested (h.overlap_compose hK s hx hc) g

/-- The function `1 / x` has the value `1 / x`. -/
theorem hasValue_reciprocal (h : AvoidsZero D) (x : FiniteRatio) :
    (reciprocal D h).HasValue x x.inv :=
  RatioInterval.Sequence.overlap_self_iff.mpr (convergent_const x.inv).ordered

/-- If `F` has the rational value `c`, then `1 / F` has the value `1 / c`. -/
theorem HasValue.reciprocalOf (h : F.HasValue x c) {o : Ordered E} {a : AvoidsZero E}
    (hK : Inside K D) (s : F.StaysIn K E) (hx : Inside (point x) K) (hc : Inside (point c) E) :
    (F.reciprocalOf E o a).HasValue x c.inv :=
  h.compose (H := reciprocal E a) (o := fun _ => o) (hasValue_reciprocal a c) hK s hx hc

/-! ### The primitive that is zero at a point -/

/-- The primitive of `F` on `D` that is zero at the point `a` of `D`. -/
def primitiveFrom (F : StreamExtension D) (a : FiniteRatio) (h : Inside (point a) D) :
    StreamExtension D :=
  F.indefinite.add (ofStream D (F.indefinite.neg.stream a) (F.indefinite.neg.isDyadic_stream h))

/-- The function is a primitive of `F`. -/
theorem primitive_primitiveFrom (F : StreamExtension D) (h : Inside (point x) D) :
    F.Primitive (F.primitiveFrom x h).value D :=
  F.primitive_indefinite.add_constant (F.indefinite.neg.isDyadic_stream h).ordered

/-- The function is zero at the given point. -/
theorem hasValue_primitiveFrom (F : StreamExtension D) (h : Inside (point x) D) :
    (F.primitiveFrom x h).HasValue x zero := fun n =>
  let I := F.indefinite
  RatioInterval.overlap_congr (RatioInterval.add_congr (RatioInterval.same_refl _)
    (RatioInterval.neg_neg _)) (RatioInterval.same_refl _)
    (overlap_sub_zero_iff.mpr (RatioInterval.overlap_symm
      (RatioInterval.overlap_congr (RatioInterval.same_refl _)
        (RatioInterval.same_symm (RatioInterval.neg_neg _))
        (RatioInterval.Sequence.overlap_levels (I.nested_value h) (I.nested_value h)
          (RatioInterval.Sequence.overlap_self_iff.mpr (I.ordered_value h)) n _))))

/-- Two primitives of the same function that have the same rational value at one point agree. -/
theorem Primitive.agree_of_hasValue {f U V : StreamExtension D} (hK : Inside K D)
    (h : f.Primitive U.value K) (k : f.Primitive V.value K) {a : FiniteRatio}
    (ha : Inside (point a) K) (u : U.HasValue a c) (v : V.HasValue a c) : U.Agree V K :=
  fun _ hx => Primitive.determined hK (fun _ hs => U.convergent_value (inside_trans hs hK))
    (fun _ hs => V.convergent_value (inside_trans hs hK)) h k ha hx
    (overlap_trans_of_convergent (U.nested_value (inside_trans ha hK)) (convergent_const c)
      (V.nested_value (inside_trans ha hK)) u (RatioInterval.Sequence.overlap_symm v))

/-- A function whose derivative agrees with zero and that has the rational value `c` at one point
has the value `c` everywhere. -/
theorem Primitive.hasValue_of_zero {f U : StreamExtension D} (h : f.Primitive U.value D)
    (z : f.Agree (StreamExtension.constant D zero) D) {a : FiniteRatio} (ha : Inside (point a) D)
    (u : U.HasValue a c) (hx : Inside (point x) D) : U.HasValue x c :=
  Primitive.agree_of_hasValue (f := StreamExtension.constant D zero) (inside_refl D)
    (h.of_agree (inside_refl D) (inside_refl D) (fun _ hs => U.convergent_value hs) z)
    (primitive_constant D c) ha u (hasValue_constant c a) x hx

end Omega.Integral.StreamExtension
