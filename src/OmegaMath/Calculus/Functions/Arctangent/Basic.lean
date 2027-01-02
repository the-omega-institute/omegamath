/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.RatioFeatureKernel
public import OmegaMath.Calculus.Functions.Arctangent.RationalValue
public import OmegaMath.Calculus.Functions.Exponential.Properties
public import OmegaMath.Calculus.Integral.Stream.Between

/-!
Omega original.

The arctangent as a stream function on every rational interval `D`. It is the integral of
`1 / (1 + t²)` from `0` to `x`, computed on the smallest interval that contains `D` and zero. Its
derivative is `1 / (1 + x²)`, its value at zero is zero, its values do not depend on `D`, and it is
odd.
-/

noncomputable section

@[expose] public section

namespace Omega.Arctangent

open Omega.Polynomial (Variables prove proveOf e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (overlap_mono)
open RatioInterval.Sequence (convergent_const overlap_trans_of_convergent)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity)

variable {D E K : RatioInterval}

/-! ### The function `1 / (1 + x²)` -/

/-- The number `1 + x²`. -/
def onePlus (x : FiniteRatio) : FiniteRatio := one.add (x.mul x)

/-- The number `1 + x²` is at least one. -/
theorem one_le_onePlus (x : FiniteRatio) : Le one (onePlus x) :=
  FiniteRatio.le_congr (rationalRingLaws.add_zero one) (equivalent_refl _)
    (FiniteRatio.add_le_add_left (FiniteRatio.square_nonneg x) one)

/-- The number `1 + x²` is positive. -/
theorem onePlus_pos (x : FiniteRatio) : Lt zero (onePlus x) :=
  FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (one_le_onePlus x)

/-- The function `1 + x²` on `D`. -/
def denominator (D : RatioInterval) : StreamExtension D :=
  (constant D one).add ((identity D).mul (identity D))

/-- The interval `[1, 1 + m²]`, where `m` is the greatest absolute value in `D`. -/
def denominatorRange (D : RatioInterval) : RatioInterval := ⟨one, onePlus D.magnitude⟩

/-- The endpoints of the range are in order. -/
theorem ordered_denominatorRange (D : RatioInterval) : Ordered (denominatorRange D) :=
  one_le_onePlus D.magnitude

/-- The range contains positive numbers only. -/
theorem avoidsZero_denominatorRange (D : RatioInterval) : AvoidsZero (denominatorRange D) :=
  Or.inl (And.intro FiniteRatio.zero_lt_one (onePlus_pos D.magnitude))

/-- The value of the function at a rational number `x` is `1 + x²`. -/
theorem hasValue_denominator (x : FiniteRatio) : (denominator D).HasValue x (onePlus x) :=
  (StreamExtension.hasValue_constant one x).add
    ((StreamExtension.hasValue_identity x).mul (StreamExtension.hasValue_identity x))

/-- The number `1 + x²` lies in the range if `x` lies in `D`. -/
theorem inside_denominatorRange {x : FiniteRatio} (hx : Inside (point x) D) :
    Inside (point (onePlus x)) (denominatorRange D) :=
  And.intro (one_le_onePlus x) (FiniteRatio.add_le_add_left
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.abs_mul x x)) (equivalent_refl _)
      (FiniteRatio.mul_le_mul
        (RatioInterval.abs_le_magnitude (RatioInterval.mem_iff.mpr (Or.inl hx)))
        (RatioInterval.abs_le_magnitude (RatioInterval.mem_iff.mpr (Or.inl hx)))
        (FiniteRatio.abs_nonneg x) (RatioInterval.magnitude_nonneg D)))) one)

/-- The values of `1 + x²` on `D` lie in the range. -/
theorem staysIn_denominatorRange (D : RatioInterval) :
    (denominator D).StaysIn D (denominatorRange D) :=
  StreamExtension.staysIn_of_hasValue (fun x _ => hasValue_denominator x)
    (fun _ hx => inside_denominatorRange hx)

/-- The function `1 / (1 + x²)` on `D`. -/
def slope (D : RatioInterval) : StreamExtension D :=
  (denominator D).reciprocalOf (denominatorRange D) (ordered_denominatorRange D)
    (avoidsZero_denominatorRange D)

/-- The value of the function at a rational number `x` is `1 / (1 + x²)`. -/
theorem hasValue_slope {x : FiniteRatio} (hx : Inside (point x) D) :
    (slope D).HasValue x (onePlus x).inv :=
  (hasValue_denominator x).reciprocalOf (inside_refl D) (staysIn_denominatorRange D) hx
    (inside_denominatorRange hx)

/-- The product of `1 / (1 + x²)` and `1 + x²` is one. -/
theorem onePlus_mul_inv (x : FiniteRatio) : Equivalent ((onePlus x).mul (onePlus x).inv) one :=
  FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (onePlus_pos x))

/-- The function `1 / (1 + x²)` does not depend on the domain. -/
theorem slope_agree (hD : Inside K D) (hE : Inside K E) : (slope D).Agree (slope E) K :=
  StreamExtension.agree_of_hasValue (fun _ hx => hasValue_slope (inside_trans hx hD))
    (fun _ hx => hasValue_slope (inside_trans hx hE)) (fun _ _ => equivalent_refl _) hD hE

/-! ### The arctangent -/

/-- The smallest interval that contains `D` and zero, if the endpoints of `D` are in order. -/
def base (D : RatioInterval) : RatioInterval := Integral.span (point zero) D

/-- The interval `D` lies inside its base. -/
theorem inside_base (D : RatioInterval) : Inside D (base D) :=
  (Integral.span_inside_iff.mp (inside_refl (base D))).right

/-- The base contains zero. -/
theorem zero_inside_base (D : RatioInterval) : Inside (point zero) (base D) :=
  (Integral.span_inside_iff.mp (inside_refl (base D))).left

/-- The endpoints of the base are in order. -/
theorem ordered_base (D : RatioInterval) : Ordered (base D) :=
  Integral.ordered_span D (RatioInterval.ordered_point zero)

/-- The arctangent on the base of `D`. -/
def arctanBase (D : RatioInterval) : StreamExtension (base D) :=
  (slope (base D)).primitiveFrom zero (zero_inside_base D)

/-- The arctangent as a stream function on `D`: the integral of `1 / (1 + t²)` from `0` to the
argument. -/
def arctan (D : RatioInterval) : StreamExtension D := (arctanBase D).restrict (inside_base D)

/-- The derivative of the arctangent is `1 / (1 + x²)`. -/
theorem primitive_arctan (D : RatioInterval) : (slope D).Primitive (arctan D).value D :=
  ((StreamExtension.primitive_primitiveFrom (slope (base D)) (zero_inside_base D)).restrict
    (inside_base D)).of_agree (inside_base D) (inside_refl D)
    (fun _ hx => (arctan D).convergent_value hx) (slope_agree (inside_base D) (inside_refl D))

/-- `arctan 0 = 0`. -/
theorem hasValue_arctan_zero : (arctan D).HasValue zero zero :=
  StreamExtension.hasValue_primitiveFrom (slope (base D)) (zero_inside_base D)

private theorem overlap_base {x : FiniteRatio} (hx : Inside (point x) (base D))
    (hy : Inside (point x) (base E)) :
    RatioInterval.Sequence.Overlap ((arctanBase D).value x) ((arctanBase E).value x) :=
  let K := base (point x)
  have i : Inside K (base D) := Integral.span_inside_iff.mpr (And.intro (zero_inside_base D) hx)
  have j : Inside K (base E) := Integral.span_inside_iff.mpr (And.intro (zero_inside_base E) hy)
  have pD := (StreamExtension.primitive_primitiveFrom (slope (base D))
    (zero_inside_base D)).restrict i
  have pE := (StreamExtension.primitive_primitiveFrom (slope (base E))
    (zero_inside_base E)).restrict j
  StreamExtension.Primitive.determined i
    (fun _ hs => (arctanBase D).convergent_value (inside_trans hs i))
    (fun _ hs => (arctanBase E).convergent_value (inside_trans hs j)) pD
    (pE.of_agree j i (fun _ hs => (arctanBase E).convergent_value (inside_trans hs j))
      (slope_agree j i)) (zero_inside_base (point x)) (inside_base (point x))
    (overlap_trans_of_convergent ((arctanBase D).nested_value (zero_inside_base D))
      (convergent_const zero) ((arctanBase E).nested_value (zero_inside_base E))
      (StreamExtension.hasValue_primitiveFrom (slope (base D)) (zero_inside_base D))
      (RatioInterval.Sequence.overlap_symm
        (StreamExtension.hasValue_primitiveFrom (slope (base E)) (zero_inside_base E))))

/-- The values of the arctangent at overlapping intervals overlap at all levels, whatever the two
domains are. -/
theorem overlap_arctan (D E : RatioInterval) {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    (i : Inside I D) (j : Inside J E) (g : Overlap I J) (n m : Nat) :
    Overlap (((arctan D).map n).toFun I) (((arctan E).map m).toFun J) :=
  (RatioInterval.Sequence.common_inside oI oJ g).elim fun p hp =>
    have hD : Inside (point p) (base D) := inside_trans hp.left (inside_trans i (inside_base D))
    have hE : Inside (point p) (base E) := inside_trans hp.right (inside_trans j (inside_base E))
    overlap_mono (RatioInterval.Sequence.overlap_levels ((arctanBase D).nested_value hD)
        ((arctanBase E).nested_value hE) (overlap_base hD hE) n m)
      (((arctan D).map n).inside _ I (RatioInterval.ordered_point p) hp.left i)
      (((arctan E).map m).inside _ J (RatioInterval.ordered_point p) hp.right j)

/-- The arctangents of overlapping sequences overlap. -/
theorem overlap_arctan_along {x y : Nat → RatioInterval} (ox : RatioInterval.Sequence.Ordered x)
    (oy : RatioInterval.Sequence.Ordered y) (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E)
    (e : RatioInterval.Sequence.Overlap x y) :
    RatioInterval.Sequence.Overlap ((arctan D).along x) ((arctan E).along y) := fun n =>
  overlap_arctan D E (ox n) (oy n) (hx n) (hy n) (e n) n n

/-! ### Reflection -/

private theorem onePlus_neg (x : FiniteRatio) : Equivalent (onePlus x.neg) (onePlus x) :=
  prove rationalRing rationalRingLaws (.cons x (Variables.nil rationalRing))
    (.add .one (.mul (.neg e0) (.neg e0))) (.add .one (.mul e0 e0)) rfl

/-- The opposite of every point of `[-r, r]` lies in that interval. -/
theorem neg_inside_around {x t : FiniteRatio} (h : Inside (point t) (PowerSeries.around x)) :
    Inside (point t.neg) (PowerSeries.around x) :=
  And.intro (FiniteRatio.neg_le_neg h.right)
    (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg _)
      (FiniteRatio.neg_le_neg h.left))

private theorem slope_reflected (a : FiniteRatio) :
    Equivalent (a.mul one.neg).neg a :=
  prove rationalRing rationalRingLaws (.cons a (Variables.nil rationalRing))
    (.neg (.mul e0 (.neg .one))) e0 rfl

private theorem arctan_neg_point (x : FiniteRatio) :
    RatioInterval.Sequence.Overlap ((arctan (PowerSeries.around x)).value x)
      (RatioInterval.Sequence.neg ((arctan (PowerSeries.around x)).value x.neg)) :=
  let K := PowerSeries.around x
  have i := inside_refl K
  have h0 : Inside (point zero) K := PowerSeries.zero_inside_around x
  have hs : Inside (point x) K := PowerSeries.self_inside_around x
  have value (t : FiniteRatio) : (identity K).neg.HasValue t t.neg :=
    (StreamExtension.hasValue_identity t).neg
  have stays : (identity K).neg.StaysIn K K :=
    StreamExtension.staysIn_of_hasValue (fun t _ => value t) (fun _ => neg_inside_around)
  let R := (arctan K).compose (identity K).neg (fun o => o)
  let p := ((slope K).compose (identity K).neg (fun o => o)).mul (constant K one).neg
  have inward : (constant K one).neg.Primitive (identity K).neg.value K :=
    (StreamExtension.primitive_identity K).neg
  have derivative : p.Primitive R.value K :=
    (primitive_arctan K).compose inward i stays (fun o => o)
  have same : p.neg.Agree (slope K) K := StreamExtension.agree_of_hasValue
    (fun t ht => (((value t).compose (hasValue_slope (neg_inside_around ht)) i stays ht
      (neg_inside_around ht)).mul (StreamExtension.hasValue_constant one t).neg).neg)
    (fun _ ht => hasValue_slope ht)
    (fun t _ => equivalent_trans (slope_reflected _) (FiniteRatio.inv_congr (onePlus_neg t))) i i
  have neg_zero : Equivalent zero.neg zero := rationalRingLaws.neg_zero
  have value0 : R.HasValue zero zero :=
    ((value zero).congr neg_zero).compose hasValue_arctan_zero i stays h0 h0
  have atZero : R.neg.HasValue zero zero := value0.neg.congr neg_zero
  have moved : (slope K).Primitive R.neg.value K :=
    StreamExtension.Primitive.of_agree (F := p.neg) derivative.neg i i
      (fun _ ht => R.neg.convergent_value ht) same
  have meet : RatioInterval.Sequence.Overlap (R.neg.value x) ((arctan K).value x) :=
    StreamExtension.Primitive.agree_of_hasValue i moved (primitive_arctan K) h0 atZero
      hasValue_arctan_zero x hs
  have inner : RatioInterval.Sequence.Overlap (R.value x) ((arctan K).value x.neg) :=
    (value x).overlap_compose i stays hs (neg_inside_around hs)
  overlap_trans_of_convergent ((arctan K).nested_value hs) (R.neg.convergent_value hs)
    ((arctan K).convergent_value (neg_inside_around hs)).neg.nested
    (RatioInterval.Sequence.overlap_symm meet) (RatioInterval.Sequence.overlap_neg inner)

/-- `arctan(-x) = -arctan(x)`: the value of the arctangent at `I` and the opposite of its value at
`J` overlap at all levels if `I` overlaps the reflection of `J`, whatever the two domains are. -/
theorem overlap_arctan_neg (D E : RatioInterval) {I J : RatioInterval} (oI : Ordered I)
    (oJ : Ordered J) (i : Inside I D) (j : Inside J E) (h : Overlap I J.neg) (n m : Nat) :
    Overlap (((arctan D).map n).toFun I) (((arctan E).map m).toFun J).neg :=
  (RatioInterval.Sequence.common_inside oI ((RatioInterval.ordered_neg_iff J).mpr oJ) h).elim
    fun p hp =>
      have hq : Inside (point p.neg) J := RatioInterval.inside_trans
        (RatioInterval.inside_neg_iff.mpr hp.right)
        (RatioInterval.inside_of_same (RatioInterval.neg_neg J))
      let K := PowerSeries.around p
      have hs : Inside (point p) K := PowerSeries.self_inside_around p
      have hn := neg_inside_around hs
      have pD := inside_trans hp.left i
      have pE := inside_trans hq j
      have self (t : FiniteRatio) : Overlap (point t) (point t) :=
        (RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point t)
      have first : RatioInterval.Sequence.Overlap ((arctan D).value p) ((arctan K).value p) :=
        fun k => overlap_arctan D K (RatioInterval.ordered_point p) (RatioInterval.ordered_point p)
          pD hs (self p) k k
      have last : RatioInterval.Sequence.Overlap
          (RatioInterval.Sequence.neg ((arctan K).value p.neg))
          (RatioInterval.Sequence.neg ((arctan E).value p.neg)) :=
        RatioInterval.Sequence.overlap_neg (fun k => overlap_arctan K E
          (RatioInterval.ordered_point _) (RatioInterval.ordered_point _) hn pE (self _) k k)
      have nE := ((arctan E).convergent_value pE).neg.nested
      have all := overlap_trans_of_convergent ((arctan D).nested_value pD)
        ((arctan K).convergent_value hs) nE first
        (overlap_trans_of_convergent ((arctan K).nested_value hs)
          ((arctan K).convergent_value hn).neg nE (arctan_neg_point p) last)
      overlap_mono (RatioInterval.Sequence.overlap_levels ((arctan D).nested_value pD) nE all n m)
        (((arctan D).map n).inside _ I (RatioInterval.ordered_point p) hp.left i)
        (RatioInterval.inside_neg_iff.mpr
          (((arctan E).map m).inside _ J (RatioInterval.ordered_point _) hq j))

end Omega.Arctangent
