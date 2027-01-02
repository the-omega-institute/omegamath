/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Composition
public import OmegaMath.Calculus.Integral.Stream.Linear
public import OmegaMath.Calculus.Integral.Stream.Rational

/-!
Omega original.

Stream extensions with the same values, and the uniqueness of the derivative. Two stream extensions
agree on an interval if their values overlap at its rational points, that is if they describe the
same real numbers there. This is kept by sums, products and compositions, and the property of being
a primitive depends only on it. On an interval of positive length a function has at most one
derivative: a second stream extension is a derivative exactly when it agrees with the first one.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt Equivalent zero)
open RatioInterval (Same Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent Nested overlap_mono left_inside right_inside)

variable {D D' D'' E E' K : RatioInterval}

/-- The values of `F` and `G` overlap at the rational points of `K`. The two functions may have
different domains. -/
def Agree (F : StreamExtension D) (G : StreamExtension D') (K : RatioInterval) : Prop :=
  ∀ x, Inside (point x) K → RatioInterval.Sequence.Overlap (F.value x) (G.value x)

/-- Every stream extension agrees with itself on its domain. -/
theorem Agree.refl (F : StreamExtension D) (h : Inside K D) : F.Agree F K :=
  fun _ hx => RatioInterval.Sequence.overlap_self_iff.mpr (F.ordered_value (inside_trans hx h))

/-- Agreement is symmetric. -/
theorem Agree.symm {F : StreamExtension D} {G : StreamExtension D'} (h : F.Agree G K) :
    G.Agree F K := fun x hx => RatioInterval.Sequence.overlap_symm (h x hx)

/-- Agreement is transitive if the three domains contain `K`. -/
theorem Agree.trans {F : StreamExtension D} {G : StreamExtension D'} {H : StreamExtension D''}
    (hD : Inside K D) (hD' : Inside K D') (hD'' : Inside K D'') (h : F.Agree G K)
    (g : G.Agree H K) : F.Agree H K :=
  fun x hx => RatioInterval.Sequence.overlap_trans_of_convergent
    (F.nested_value (inside_trans hx hD)) (G.convergent_value (inside_trans hx hD'))
    (H.nested_value (inside_trans hx hD'')) (h x hx) (g x hx)

/-- Functions that agree on `K` agree on every smaller interval. -/
theorem Agree.restrict {F : StreamExtension D} {G : StreamExtension D'} (h : F.Agree G K)
    (i : Inside E K) : F.Agree G E := fun x hx => h x (inside_trans hx i)

/-- The negatives of functions that agree also agree. -/
theorem Agree.neg {F : StreamExtension D} {G : StreamExtension D'} (h : F.Agree G K) :
    F.neg.Agree G.neg K := fun x hx => RatioInterval.Sequence.overlap_neg (h x hx)

/-- Sums of functions that agree also agree. -/
theorem Agree.add {F U : StreamExtension D} {G V : StreamExtension D'} (h : F.Agree G K)
    (k : U.Agree V K) : (F.add U).Agree (G.add V) K :=
  fun x hx => RatioInterval.Sequence.overlap_add (h x hx) (k x hx)

/-- Products of functions that agree also agree. -/
theorem Agree.mul {F U : StreamExtension D} {G V : StreamExtension D'} (h : F.Agree G K)
    (k : U.Agree V K) : (F.mul U).Agree (G.mul V) K :=
  fun x hx n => RatioInterval.overlap_mul (h x hx n) (k x hx n)

/-- A function that agrees with one whose values lie in `E` has its values in `E` as well. -/
theorem StaysIn.of_agree {F : StreamExtension D} {G : StreamExtension D'} (s : F.StaysIn K E)
    (hD : Inside K D) (hD' : Inside K D') (h : F.Agree G K) : G.StaysIn K E :=
  fun x hx => RatioInterval.Sequence.overlap_trans_of_convergent (K := fun _ => E)
    (G.nested_value (inside_trans hx hD')) (F.convergent_value (inside_trans hx hD))
    (fun _ _ _ => inside_refl _) (RatioInterval.Sequence.overlap_symm (h x hx)) (s x hx)

/-- Compositions agree if the inner functions agree and the outer functions agree at the rational
points common to their domains. -/
theorem Agree.compose {G : StreamExtension E} {G' : StreamExtension E'} {F : StreamExtension D}
    {F' : StreamExtension D'}
    (g : ∀ p, Inside (point p) E → Inside (point p) E' →
      RatioInterval.Sequence.Overlap (G.value p) (G'.value p))
    (a : F.Agree F' K) (hD : Inside K D) (hD' : Inside K D') (s : F.StaysIn K E)
    (s' : F'.StaysIn K E') (h : Ordered D → Ordered E) (h' : Ordered D' → Ordered E') :
    (G.compose F h).Agree (G'.compose F' h') K :=
  fun x hx n =>
    have inD := inside_trans hx hD
    have inD' := inside_trans hx hD'
    have c := (F.confine E).convergent_value inD
    have c' := (F'.confine E').convergent_value inD'
    have i : Inside ((F.confine E).value x n) E :=
      confineInterval_inside (h (domain_ordered (RatioInterval.ordered_point x) inD)) _
    have i' : Inside ((F'.confine E').value x n) E' :=
      confineInterval_inside (h' (domain_ordered (RatioInterval.ordered_point x) inD')) _
    have near := RatioInterval.Sequence.overlap_trans_of_convergent c.nested
      (F.convergent_value inD) c'.nested (F.overlap_confine hD s hx)
      (RatioInterval.Sequence.overlap_trans_of_convergent (F.nested_value inD)
        (F'.convergent_value inD') c'.nested (a x hx)
        (RatioInterval.Sequence.overlap_symm (F'.overlap_confine hD' s' hx)))
    (RatioInterval.Sequence.common_inside (c.ordered n) (c'.ordered n) (near n)).elim (fun p hp =>
      overlap_mono (g p (inside_trans hp.left i) (inside_trans hp.right i') n)
        ((G.map n).inside (point p) _ (RatioInterval.ordered_point p) hp.left i)
        ((G'.map n).inside (point p) _ (RatioInterval.ordered_point p) hp.right i'))

/-- The composition of a sum is the sum of the compositions. -/
theorem Agree.compose_add {A B : StreamExtension E} {F : StreamExtension D}
    {h : Ordered D → Ordered E} {X Y : StreamExtension D'} (a : (A.compose F h).Agree X K)
    (b : (B.compose F h).Agree Y K) : ((A.add B).compose F h).Agree (X.add Y) K :=
  fun x hx n => RatioInterval.overlap_add (a x hx n) (b x hx n)

/-- The composition of a product is the product of the compositions. -/
theorem Agree.compose_mul {A B : StreamExtension E} {F : StreamExtension D}
    {h : Ordered D → Ordered E} {X Y : StreamExtension D'} (a : (A.compose F h).Agree X K)
    (b : (B.compose F h).Agree Y K) : ((A.mul B).compose F h).Agree (X.mul Y) K :=
  fun x hx n => RatioInterval.overlap_mul (a x hx n) (b x hx n)

/-- The composition of a negative is the negative of the composition. -/
theorem Agree.compose_neg {A : StreamExtension E} {F : StreamExtension D}
    {h : Ordered D → Ordered E} {X : StreamExtension D'} (a : (A.compose F h).Agree X K) :
    (A.neg.compose F h).Agree X.neg K :=
  fun x hx n => RatioInterval.overlap_neg_iff.mpr (a x hx n)

/-! ### Derivatives -/

/-- The derivative of a constant is zero. -/
theorem primitive_constant (D : RatioInterval) (c : FiniteRatio) :
    (constant D zero).Primitive (constant D c).value K :=
  fun x y _ _ _ => RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.same_symm (RatioInterval.same_trans (point_mul_point _ _)
      (RatioInterval.Sequence.point_congr (FiniteRatio.mul_zero (y.sub x)))))
    (RatioInterval.overlap_symm (RatioInterval.overlap_of_inside (RatioInterval.ordered_point zero)
      (inside_refl _) (And.intro (FiniteRatio.le_of_equivalent (FiniteRatio.sub_self c))
        (FiniteRatio.le_of_equivalent (FiniteRatio.equivalent_symm (FiniteRatio.sub_self c))))))

/-- The derivative of the identity is one. -/
theorem primitive_identity (D : RatioInterval) :
    (constant D FiniteRatio.one).Primitive (identity D).value K :=
  fun x y _ _ _ => RatioInterval.overlap_congr (RatioInterval.same_refl _)
    (RatioInterval.same_symm (RatioInterval.same_trans (point_mul_point _ _)
      (RatioInterval.Sequence.point_congr (rationalRingLaws.mul_one (y.sub x)))))
    (RatioInterval.overlap_of_inside (K := point (y.sub x)) (RatioInterval.ordered_point _)
      (inside_refl _) (inside_refl _))

/-- Being a derivative depends only on the values: if `U` is a primitive of `F` on `K` and `G`
agrees with `F` there, then `U` is a primitive of `G`. -/
theorem Primitive.of_agree {F : StreamExtension D} {G : StreamExtension D'}
    {U : FiniteRatio → Nat → RatioInterval} (h : F.Primitive U K) (hD : Inside K D)
    (hD' : Inside K D') (c : ∀ x, Inside (point x) K → Convergent (U x)) (a : F.Agree G K) :
    G.Primitive U K :=
  (G.primitive_iff hD' c).mpr (fun x y l i =>
    have hx := inside_trans (left_inside l) i
    have hy := inside_trans (right_inside l) i
    RatioInterval.Sequence.overlap_trans_of_convergent
      (G.nested_enclosure l (inside_trans i hD')) (F.convergent_enclosure l (inside_trans i hD))
      ((c y hy).add (c x hx).neg).nested
      (fun n => G.overlap_enclosure F l (inside_trans i hD') (inside_trans i hD)
        (fun z hz => RatioInterval.Sequence.overlap_symm (a z (inside_trans hz i))) n n)
      ((F.primitive_iff hD c).mp h x y l i))

/-- Being a primitive depends only on the values: if `U` is a primitive of `F` on `K` and the values
of `V` overlap those of `U` there, then `V` is a primitive of `F`. -/
theorem Primitive.of_overlap {F : StreamExtension D} {U V : FiniteRatio → Nat → RatioInterval}
    (h : F.Primitive U K) (hD : Inside K D) (c : ∀ x, Inside (point x) K → Convergent (U x))
    (d : ∀ x, Inside (point x) K → Convergent (V x))
    (a : ∀ x, Inside (point x) K → RatioInterval.Sequence.Overlap (U x) (V x)) :
    F.Primitive V K :=
  (F.primitive_iff hD d).mpr (fun x y l i =>
    have hx := inside_trans (left_inside l) i
    have hy := inside_trans (right_inside l) i
    RatioInterval.Sequence.overlap_trans_of_convergent
      (F.nested_enclosure l (inside_trans i hD)) ((c y hy).add (c x hx).neg)
      ((d y hy).add (d x hx).neg).nested ((F.primitive_iff hD c).mp h x y l i)
      (RatioInterval.Sequence.overlap_add (a y hy) (RatioInterval.Sequence.overlap_neg (a x hx))))

/-- The derivative is unique: if `U` is a primitive of both `F` and `G` on an interval `K` of
positive length, then `F` and `G` agree on `K`. -/
theorem Primitive.agree {F : StreamExtension D} {G : StreamExtension D'}
    {U : FiniteRatio → Nat → RatioInterval} (h : F.Primitive U K) (g : G.Primitive U K)
    (hD : Inside K D) (hD' : Inside K D') (c : ∀ x, Inside (point x) K → Convergent (U x))
    (positive : Lt K.lower K.upper) : F.Agree G K :=
  (F.overlap_value_iff G positive hD hD').mpr (fun x y l i =>
    have hx := inside_trans (left_inside l) i
    have hy := inside_trans (right_inside l) i
    RatioInterval.Sequence.overlap_trans_of_convergent
      (F.nested_enclosure l (inside_trans i hD)) ((c y hy).add (c x hx).neg)
      (G.nested_enclosure l (inside_trans i hD')) ((F.primitive_iff hD c).mp h x y l i)
      (RatioInterval.Sequence.overlap_symm ((G.primitive_iff hD' c).mp g x y l i)))

/-- Let `F` be a derivative of `U` on an interval `K` of positive length. Then `G` is a derivative
of `U` on `K` exactly when `F` and `G` agree on `K`. -/
theorem primitive_iff_agree {F : StreamExtension D} {G : StreamExtension D'}
    {U : FiniteRatio → Nat → RatioInterval} (h : F.Primitive U K) (hD : Inside K D)
    (hD' : Inside K D') (c : ∀ x, Inside (point x) K → Convergent (U x))
    (positive : Lt K.lower K.upper) : Iff (G.Primitive U K) (F.Agree G K) :=
  Iff.intro (fun g => h.agree g hD hD' c positive) (fun a => h.of_agree hD hD' c a)

end Omega.Integral.StreamExtension
