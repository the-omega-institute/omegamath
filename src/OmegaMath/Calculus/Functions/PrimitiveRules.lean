/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Common
public import OmegaMath.Calculus.Integral.Stream.Operations
public import OmegaMath.Calculus.Integral.Stream.Primitive

/-!
Omega original.

Rules for primitives of stream extensions. Negatives, sums, products and reflections `t ↦ c - t` of
stream extensions have the expected primitives, at every level. Two primitives of the same stream
extension differ by a constant, and a primitive of a function that is zero at every rational point
is constant.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Equivalent zero)
open RatioInterval (Inside Ordered Mem point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent)

namespace StreamExtension

variable {D E : RatioInterval}

/-- If `U` is a primitive of `F`, then `-U` is a primitive of `-F`. -/
theorem Primitive.neg {F : StreamExtension D} {U : FiniteRatio → Nat → RatioInterval}
    (h : F.Primitive U E) :
    F.neg.Primitive (fun x => RatioInterval.Sequence.neg (U x)) E :=
  fun x y l g n =>
    have spread (a b : FiniteRatio) : Equivalent (a.add b.neg).neg (a.neg.add b.neg.neg) :=
      prove rationalRing rationalRingLaws (.cons a (.cons b (Variables.nil rationalRing)))
        (.neg (.add e0 (.neg e1))) (.add (.neg e0) (.neg (.neg e1))) rfl
    RatioInterval.overlap_congr (And.intro (spread _ _) (spread _ _))
      (RatioInterval.same_trans
        (RatioInterval.neg_congr (RatioInterval.mul_comm _ _))
        (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.neg_mul _ _))
          (RatioInterval.mul_comm _ _)))
      (RatioInterval.overlap_neg_iff.mpr (h x y l g n))

/-- If `U` and `V` are primitives of `F` and `G`, then `U + V` is a primitive of `F + G`. -/
theorem Primitive.add {F G : StreamExtension D} {U V : FiniteRatio → Nat → RatioInterval}
    (hE : Inside E D) (h : F.Primitive U E) (k : G.Primitive V E) :
    (F.add G).Primitive (fun x => RatioInterval.Sequence.add (U x) (V x)) E :=
  fun x y l g n =>
    have shuffle (a b c d : FiniteRatio) :
        Equivalent ((a.add b.neg).add (c.add d.neg)) ((a.add c).add (b.add d).neg) :=
      prove rationalRing rationalRingLaws
        (.cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing)))))
        (.add (.add e0 (.neg e1)) (.add e2 (.neg e3)))
        (.add (.add e0 e2) (.neg (.add e1 e3))) rfl
    RatioInterval.overlap_congr
      (And.intro (shuffle (U y n).lower (U x n).upper (V y n).lower (V x n).upper)
        (shuffle (U y n).upper (U x n).lower (V y n).upper (V x n).lower))
      (RatioInterval.same_symm (RatioInterval.point_mul_add _
        ((F.map n).ordered _ l (inside_trans g hE)) ((G.map n).ordered _ l (inside_trans g hE))))
      (RatioInterval.overlap_add (h x y l g n) (k x y l g n))

/-- The product rule: if the stream extensions `U` and `V` are primitives of `F` and `G`, then `U V`
is a primitive of `F V + U G`. -/
theorem Primitive.mul {F G U V : StreamExtension D} (hE : Inside E D)
    (h : F.Primitive U.value E) (k : G.Primitive V.value E) :
    ((F.mul V).add (U.mul G)).Primitive (U.mul V).value E :=
  fun x y l g n =>
    let I : RatioInterval := ⟨x, y⟩
    let d := point (y.sub x)
    have inD : Inside I D := inside_trans g hE
    have leftI : Inside (point x) I := RatioInterval.Sequence.left_inside l
    have rightI : Inside (point y) I := RatioInterval.Sequence.right_inside l
    have order (W : StreamExtension D) {z : FiniteRatio} (hz : Inside (point z) I) :
        Ordered (W.value z n) := W.ordered_value (inside_trans hz inD) n
    (RatioInterval.exists_sub_of_overlap (order U leftI) (order U rightI) (h x y l g n)).elim
      (fun p hp => hp.elim (fun q hq =>
        (RatioInterval.exists_sub_of_overlap (order V leftI) (order V rightI)
          (k x y l g n)).elim (fun r hr => hr.elim (fun s hs =>
            have hrI : Mem r ((V.map n).toFun I) := RatioInterval.mem_of_inside (order V rightI)
              ((V.map n).inside (point y) I (FiniteRatio.le_refl y) rightI inD) hs.left.left
            have hqI : Mem q ((U.map n).toFun I) := RatioInterval.mem_of_inside (order U leftI)
              ((U.map n).inside (point x) I (FiniteRatio.le_refl x) leftI inD) hq.left.right
            have first : Mem ((p.sub q).mul r)
                (d.mul (((F.map n).toFun I).mul ((V.map n).toFun I))) :=
              RatioInterval.mem_of_same (RatioInterval.mul_assoc _ _ _)
                (RatioInterval.mem_mul hq.right hrI)
            have second : Mem (q.mul (r.sub s))
                (d.mul (((U.map n).toFun I).mul ((G.map n).toFun I))) :=
              RatioInterval.mem_of_same
                (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.mul_assoc _ _ _))
                  (RatioInterval.same_trans (RatioInterval.mul_congr (RatioInterval.mul_comm _ _)
                      (RatioInterval.same_refl _))
                    (RatioInterval.mul_assoc _ _ _)))
                (RatioInterval.mem_mul hqI hs.right)
            have total : Mem ((p.mul r).sub (q.mul s))
                (d.mul (((((F.mul V).add (U.mul G)).map n)).toFun I)) :=
              RatioInterval.mem_congr
                (prove rationalRing rationalRingLaws
                  (.cons p (.cons q (.cons r (.cons s (Variables.nil rationalRing)))))
                  (.add (.mul (.sub e0 e1) e2) (.mul e1 (.sub e2 e3)))
                  (.sub (.mul e0 e2) (.mul e1 e3)) rfl)
                (RatioInterval.mem_of_same (RatioInterval.same_symm
                    (RatioInterval.point_mul_add _ (RatioInterval.ordered_mul _ _)
                      (RatioInterval.ordered_mul _ _)))
                  (RatioInterval.mem_add_of_ordered (RatioInterval.ordered_mul _ _)
                    (RatioInterval.ordered_mul _ _) first second))
            have difference : Mem ((p.mul r).sub (q.mul s))
                (((U.mul V).value y n).add ((U.mul V).value x n).neg) :=
              RatioInterval.mem_add_of_ordered (RatioInterval.ordered_mul _ _)
                ((RatioInterval.ordered_neg_iff _).mpr (RatioInterval.ordered_mul _ _))
                (RatioInterval.mem_mul hq.left.left hs.left.left)
                (RatioInterval.mem_neg_iff.mpr (RatioInterval.mem_mul hq.left.right hs.left.right))
            RatioInterval.overlap_of_mem
              (RatioInterval.ordered_add (RatioInterval.ordered_mul _ _)
                ((RatioInterval.ordered_neg_iff _).mpr (RatioInterval.ordered_mul _ _)))
              (RatioInterval.ordered_mul _ _) difference total))))

/-- If `U` is a primitive of `F` on `D`, then `t ↦ U(c - t)` is a primitive of `t ↦ -F(c - t)`. -/
theorem Primitive.reflect {F U : StreamExtension D} (h : F.Primitive U.value D) (c : FiniteRatio)
    (hE : Inside ((point c).add E.neg) D) :
    (F.reflect c hE).neg.Primitive (U.reflect c hE).value E :=
  fun x y l g n =>
    have order : Le (c.add y.neg) (c.add x.neg) :=
      FiniteRatio.add_le_add_left (FiniteRatio.neg_le_neg l) c
    have inD : Inside ⟨c.add y.neg, c.add x.neg⟩ D :=
      inside_trans (RatioInterval.inside_add (J := RatioInterval.neg ⟨x, y⟩) (inside_refl (point c))
        (RatioInterval.inside_neg_iff.mpr g)) hE
    have width : Equivalent ((c.add x.neg).sub (c.add y.neg)) (y.sub x) :=
      prove rationalRing rationalRingLaws
        (.cons c (.cons x (.cons y (Variables.nil rationalRing))))
        (.sub (.add e0 (.neg e1)) (.add e0 (.neg e2))) (.sub e2 e1) rfl
    have back (a b : FiniteRatio) : Equivalent (a.add b.neg).neg (b.add a.neg) :=
      FiniteRatio.neg_sub a b
    RatioInterval.overlap_congr
      (And.intro (back _ _) (back _ _))
      (RatioInterval.same_trans
        (RatioInterval.neg_congr (RatioInterval.same_trans (RatioInterval.mul_congr
          (RatioInterval.Sequence.point_congr width) (RatioInterval.same_refl _))
            (RatioInterval.mul_comm _ _)))
        (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.neg_mul _ _))
          (RatioInterval.mul_comm _ _)))
      (RatioInterval.overlap_neg_iff.mpr (h _ _ order inD n))

/-! ### Uniqueness -/

/-- Two primitives `U` and `V` of the same stream extension differ by a constant: for rational
`x ≤ y` the differences `U(y) - U(x)` and `V(y) - V(x)` overlap at every level. -/
theorem Primitive.unique {F : StreamExtension D} {U V : FiniteRatio → Nat → RatioInterval}
    (hE : Inside E D) (hU : ∀ x, Inside (point x) E → Convergent (U x))
    (hV : ∀ x, Inside (point x) E → Convergent (V x)) (h : F.Primitive U E)
    (k : F.Primitive V E) {x y : FiniteRatio} (l : Le x y) (g : Inside ⟨x, y⟩ E) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add (U y) (RatioInterval.Sequence.neg (U x)))
      (RatioInterval.Sequence.add (V y) (RatioInterval.Sequence.neg (V x))) :=
  have left : Inside (point x) E := inside_trans (RatioInterval.Sequence.left_inside l) g
  have right : Inside (point y) E := inside_trans (RatioInterval.Sequence.right_inside l) g
  RatioInterval.Sequence.overlap_trans_of_convergent
    ((hU y right).add (hU x left).neg).nested (F.convergent_enclosure l (inside_trans g hE))
    ((hV y right).add (hV x left).neg).nested
    (fun n => RatioInterval.overlap_symm (((F.primitive_iff hE hU).mp h) x y l g n))
    (((F.primitive_iff hE hV).mp k) x y l g)

/-- A primitive of a stream extension whose values at the rational points of `E` overlap zero takes
overlapping values at any two rational points of `E`. -/
theorem Primitive.constant {F : StreamExtension D} {U : FiniteRatio → Nat → RatioInterval}
    (hE : Inside E D) (hU : ∀ x, Inside (point x) E → Convergent (U x)) (h : F.Primitive U E)
    (z : ∀ x, Inside (point x) E → ∀ n, Mem zero (F.value x n)) {x y : FiniteRatio}
    (hx : Inside (point x) E) (hy : Inside (point y) E) :
    RatioInterval.Sequence.Overlap (U x) (U y) :=
  have trivial : F.Primitive (fun _ => RatioInterval.Sequence.const zero) E := fun x y l g n =>
    have left : Inside (point x) ⟨x, y⟩ := RatioInterval.Sequence.left_inside l
    have hz : Mem zero ((F.map n).toFun ⟨x, y⟩) :=
      RatioInterval.mem_of_inside (F.ordered_value (inside_trans left (inside_trans g hE)) n)
        ((F.map n).inside (point x) ⟨x, y⟩ (FiniteRatio.le_refl x) left (inside_trans g hE))
        (z x (inside_trans left g) n)
    RatioInterval.overlap_of_mem (FiniteRatio.le_refl _) (RatioInterval.ordered_mul _ _)
      (RatioInterval.zero_mem_sub_self (RatioInterval.ordered_point zero))
      (RatioInterval.mem_congr (FiniteRatio.mul_zero (y.sub x))
        (RatioInterval.mem_mul (RatioInterval.mem_point _) hz))
  have go {x y : FiniteRatio} (hx : Inside (point x) E) (hy : Inside (point y) E) (l : Le x y) :
      RatioInterval.Sequence.Overlap (U x) (U y) := fun n =>
    overlap_sub_zero_iff.mp (RatioInterval.overlap_congr (RatioInterval.same_refl _)
      (RatioInterval.Sequence.point_congr (FiniteRatio.sub_self zero))
      (h.unique hE hU (fun _ _ => RatioInterval.Sequence.convergent_const zero) trivial l
        (And.intro hx.left hy.right) n))
  (FiniteRatio.le_total x y).elim (go hx hy)
    (fun l n => RatioInterval.overlap_symm (go hy hx l n))

/-! ### Integrals -/

/-- If the stream extension `G` is a primitive of `F` on `D`, the integral of `F` from `a` to `b`
overlaps `G(b) - G(a)`, for rational `a ≤ b` in `D`. -/
theorem Primitive.overlap_integral {F G : StreamExtension D} (h : F.Primitive G.value D)
    {a b : FiniteRatio} (hab : Le a b) (g : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap (F.integral a b) (G.difference b a) :=
  (F.integral_primitive_stream G hab g (h.restrict g)).right

end StreamExtension

end Omega.Integral
