/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Calculus.Functions.Elementary.Reciprocal

/-!
Omega original.

The logarithm as a stream function on every interval `D` with a positive lower end. It is the
integral of `1 / t` from `1` to `x`, computed on the smallest interval that contains `D` and `1`.
Its derivative is `1 / x`, its value at `1` is zero, its values do not depend on `D`, and it maps a
product to the sum: `log(x y) = log(x) + log(y)`.

Two primitives of one function that overlap at a rational point overlap at every rational point
(`StreamExtension.Primitive.determined`).
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (equivalent_refl zero)

/-- Adding an interval that contains zero gives a larger interval. -/
theorem inside_add_of_zero_mem {I J : RatioInterval} (oJ : Ordered J) (h : Mem zero J) :
    Inside I (I.add J) :=
  have b := (RatioInterval.mem_iff_of_ordered oJ).mp h
  And.intro (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero _)
      (FiniteRatio.add_le_add_left b.left I.lower))
    (FiniteRatio.le_congr (rationalRingLaws.add_zero _) (equivalent_refl _)
      (FiniteRatio.add_le_add_left b.right I.upper))

end Omega.RatioInterval

namespace Omega.Integral.StreamExtension

open Omega.Polynomial (Variables proveOf e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent overlap_mono left_inside right_inside)
open RatioInterval.Sequence (overlap_trans_of_convergent)

variable {D K : RatioInterval}

/-! ### Primitives are determined by one value -/

private theorem neg_difference (I J : RatioInterval) :
    RatioInterval.Same (I.add J.neg).neg (J.add I.neg) :=
  And.intro (FiniteRatio.neg_sub _ _) (FiniteRatio.neg_sub _ _)

private theorem move_term {A B C E : RatioInterval} (oA : Ordered A) (oB : Ordered B)
    (oC : Ordered C) (oE : Ordered E) (h : Overlap (A.add B.neg) (C.add E.neg)) :
    Overlap A (C.add (B.add E.neg)) :=
  have nB := (RatioInterval.ordered_neg_iff B).mpr oB
  have nE := (RatioInterval.ordered_neg_iff E).mpr oE
  (RatioInterval.common_point h).elim fun _ hp =>
    (RatioInterval.exists_add_of_mem oA nB hp.left).elim fun a ha => ha.elim fun b hb =>
      (RatioInterval.exists_add_of_mem oC nE hp.right).elim fun c hc => hc.elim fun e he =>
        RatioInterval.overlap_of_mem oA
          (RatioInterval.ordered_add oC (RatioInterval.ordered_add oB nE)) hb.left.left
          (RatioInterval.mem_congr
            (proveOf rationalRingLaws (.cons a (.cons b (.cons c (.cons e
              (.nil rationalRing))))) (e2.add (e1.neg.add e3)) e0 .one (e2.add e3) (e0.add e1)
              (equivalent_trans he.right (equivalent_symm hb.right)) rfl)
            (RatioInterval.mem_add_of_ordered oC (RatioInterval.ordered_add oB nE) he.left.left
              (RatioInterval.mem_add_of_ordered oB nE
                (RatioInterval.mem_of_same (RatioInterval.neg_neg B)
                  (RatioInterval.mem_neg_iff.mpr hb.left.right)) he.left.right)))

/-- Two primitives of the same function that overlap at one rational point overlap at every rational
point. -/
theorem Primitive.determined {F : StreamExtension D} {U V : FiniteRatio → Nat → RatioInterval}
    (hK : Inside K D) (hU : ∀ x, Inside (point x) K → Convergent (U x))
    (hV : ∀ x, Inside (point x) K → Convergent (V x)) (h : F.Primitive U K)
    (k : F.Primitive V K) {s t : FiniteRatio} (hs : Inside (point s) K) (ht : Inside (point t) K)
    (e : RatioInterval.Sequence.Overlap (U s) (V s)) :
    RatioInterval.Sequence.Overlap (U t) (V t) :=
  have difference : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add (U t) (RatioInterval.Sequence.neg (U s)))
      (RatioInterval.Sequence.add (V t) (RatioInterval.Sequence.neg (V s))) :=
    (FiniteRatio.le_total s t).elim
      (fun l => Primitive.unique hK hU hV h k l (And.intro hs.left ht.right))
      (fun l n => RatioInterval.overlap_congr (neg_difference _ _) (neg_difference _ _)
        (RatioInterval.overlap_neg_iff.mpr
          (Primitive.unique hK hU hV h k l (And.intro ht.left hs.right) n)))
  have cs := (hU s hs).add (hV s hs).neg
  overlap_trans_of_convergent (hU t ht).nested ((hV t ht).add cs) (hV t ht).nested
    (fun n => move_term ((hU t ht).ordered n) ((hU s hs).ordered n) ((hV t ht).ordered n)
      ((hV s hs).ordered n) (difference n))
    (fun n => RatioInterval.overlap_symm (RatioInterval.overlap_of_inside ((hV t ht).ordered n)
      (inside_refl _) (RatioInterval.inside_add_of_zero_mem (cs.ordered n)
        ((RatioInterval.mem_iff_of_ordered (cs.ordered n)).mpr
          (overlap_sub_zero_iff.mpr (RatioInterval.overlap_symm (e n)))))))

/-- Adding a constant to a primitive gives a primitive of the same function. -/
theorem Primitive.add_constant {F : StreamExtension D} {U : FiniteRatio → Nat → RatioInterval}
    (h : F.Primitive U K) {c : Nat → RatioInterval} (hc : RatioInterval.Sequence.Ordered c) :
    F.Primitive (fun x => RatioInterval.Sequence.add (U x) c) K := fun x y l i n =>
  RatioInterval.overlap_congr (RatioInterval.same_symm (difference_add _ _ _ _))
    (RatioInterval.same_refl _) (overlap_mono (h x y l i n)
      (RatioInterval.inside_add_of_zero_mem
        (RatioInterval.ordered_add (hc n) ((RatioInterval.ordered_neg_iff _).mpr (hc n)))
        (RatioInterval.zero_mem_sub_self (hc n))) (inside_refl _))

end Omega.Integral.StreamExtension

namespace Omega.Logarithm

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent overlap_mono left_inside right_inside)
open RatioInterval.Sequence (overlap_trans_of_convergent)
open Integral (StreamExtension)

variable {D E F : RatioInterval}

/-! ### The logarithm -/

/-- The smallest interval that contains `D` and the number one, if the endpoints of `D` are in
order. -/
def span (D : RatioInterval) : RatioInterval :=
  ⟨FiniteRatio.min D.lower one, FiniteRatio.max D.upper one⟩

/-- The interval `D` lies inside its span. -/
theorem inside_span (D : RatioInterval) : Inside D (span D) :=
  And.intro (FiniteRatio.min_le_left _ _) (FiniteRatio.le_max_left _ _)

/-- The number one lies in the span of every interval. -/
theorem one_inside_span (D : RatioInterval) : Inside (point one) (span D) :=
  And.intro (FiniteRatio.min_le_right _ _) (FiniteRatio.le_max_right _ _)

/-- The endpoints of a span are in order. -/
theorem ordered_span (D : RatioInterval) : Ordered (span D) :=
  FiniteRatio.le_trans (one_inside_span D).left (one_inside_span D).right

/-- The span of an interval with a positive lower end has a positive lower end. -/
theorem span_pos (h : Lt zero D.lower) : Lt zero (span D).lower :=
  FiniteRatio.min_elim (Lt zero) h FiniteRatio.zero_lt_one

/-- The span of an interval with a positive lower end avoids zero. -/
theorem avoidsZero_span (h : Lt zero D.lower) : AvoidsZero (span D) :=
  Or.inl (And.intro (span_pos h)
    (FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (one_inside_span D).right))

/-- If an interval contains `I` and the number one, it contains the span of `I`. -/
theorem span_inside {I J : RatioInterval} (h : Inside I J) (h1 : Inside (point one) J) :
    Inside (span I) J :=
  And.intro (FiniteRatio.le_min h.left h1.left) (FiniteRatio.max_le h.right h1.right)

/-- The integral of `1 / t` from the lower end of the span of `D` to the argument. -/
def integral (D : RatioInterval) (h : Lt zero D.lower) : StreamExtension (span D) :=
  (StreamExtension.reciprocal (span D) (avoidsZero_span h)).indefinite

/-- Minus the value at one of the integral of `1 / t`. -/
def offset (D : RatioInterval) (h : Lt zero D.lower) : Nat → RatioInterval :=
  (integral D h).neg.stream one

/-- The logarithm on the span of `D`. -/
def logSpan (D : RatioInterval) (h : Lt zero D.lower) : StreamExtension (span D) :=
  (integral D h).add (StreamExtension.ofStream (span D) (offset D h)
    ((integral D h).neg.isDyadic_stream (one_inside_span D)))

/-- The logarithm as a stream extension on an interval `D` with a positive lower end. It is the
integral of `1 / t` from `1` to the argument, computed on the smallest interval that contains `D`
and `1`. -/
def log (D : RatioInterval) (h : Lt zero D.lower) : StreamExtension D :=
  (logSpan D h).restrict (inside_span D)

/-- The logarithm on the span of `D` is a primitive of `1 / t`. -/
theorem primitive_logSpan (h : Lt zero D.lower) :
    (StreamExtension.reciprocal (span D) (avoidsZero_span h)).Primitive (logSpan D h).value
      (span D) :=
  (StreamExtension.primitive_indefinite _).add_constant
    ((integral D h).neg.isDyadic_stream (one_inside_span D)).ordered

/-- An ordered interval with a positive lower end avoids zero. -/
theorem avoidsZero_of_pos (h : Lt zero D.lower) (o : Ordered D) : AvoidsZero D :=
  Or.inl (And.intro h (FiniteRatio.lt_of_lt_of_le h o))

/-- The derivative of the logarithm is `1 / x`. -/
theorem primitive_log (h : Lt zero D.lower) (a : AvoidsZero D) :
    (StreamExtension.reciprocal D a).Primitive (log D h).value D :=
  (primitive_logSpan h).restrict (inside_span D)

/-- The logarithm on a span is zero at one: every level of the value at one contains zero. -/
theorem zero_mem_logSpan_one (h : Lt zero D.lower) (n : Nat) :
    Mem zero ((logSpan D h).value one n) :=
  have h1 := one_inside_span D
  let I := integral D h
  have near : Overlap (I.value one n) (offset D h n).neg :=
    RatioInterval.overlap_congr (RatioInterval.same_refl _)
      (RatioInterval.same_symm (RatioInterval.neg_neg _))
      (RatioInterval.Sequence.overlap_levels (I.nested_value h1) (I.nested_value h1)
        (RatioInterval.Sequence.overlap_self_iff.mpr (I.ordered_value h1)) n _)
  (RatioInterval.mem_iff_of_ordered ((logSpan D h).ordered_value h1 n)).mpr
    (RatioInterval.overlap_congr (RatioInterval.add_congr (RatioInterval.same_refl _)
      (RatioInterval.neg_neg _)) (RatioInterval.same_refl _)
      (Integral.overlap_sub_zero_iff.mpr (RatioInterval.overlap_symm near)))

/-- `log 1 = 0`: every level of the value at one contains zero. -/
theorem zero_mem_log_one (h : Lt zero D.lower) (n : Nat) : Mem zero ((log D h).value one n) :=
  zero_mem_logSpan_one h n

/-! ### The values do not depend on the domain -/

private theorem overlap_logSpan (h : Lt zero D.lower) (k : Lt zero E.lower) {x : FiniteRatio}
    (hx : Inside (point x) (span D)) (hy : Inside (point x) (span E)) :
    RatioInterval.Sequence.Overlap ((logSpan D h).value x) ((logSpan E k).value x) :=
  let K := span (point x)
  have i : Inside K (span D) := span_inside hx (one_inside_span D)
  have j : Inside K (span E) := span_inside hy (one_inside_span E)
  have a : AvoidsZero K := avoidsZero_of_pos
    (FiniteRatio.lt_of_lt_of_le (span_pos h) i.left) (ordered_span _)
  have h1 : Inside (point one) K := one_inside_span _
  StreamExtension.Primitive.determined (F := StreamExtension.reciprocal K a) (inside_refl K)
    (fun _ ht => (logSpan D h).convergent_value (inside_trans ht i))
    (fun _ ht => (logSpan E k).convergent_value (inside_trans ht j))
    ((primitive_logSpan h).restrict i) ((primitive_logSpan k).restrict j)
    h1 (inside_span (point x))
    (fun n => RatioInterval.overlap_of_mem
      ((logSpan D h).ordered_value (one_inside_span D) n)
      ((logSpan E k).ordered_value (one_inside_span E) n)
      (zero_mem_logSpan_one h n) (zero_mem_logSpan_one k n))

/-- The values of the logarithm at overlapping intervals overlap at all levels, whatever the two
domains are. -/
theorem overlap_log (h : Lt zero D.lower) (k : Lt zero E.lower) {I J : RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (i : Inside I D) (j : Inside J E) (g : Overlap I J)
    (n m : Nat) : Overlap (((log D h).map n).toFun I) (((log E k).map m).toFun J) :=
  (RatioInterval.Sequence.common_inside oI oJ g).elim fun p hp =>
    have hD : Inside (point p) (span D) :=
      inside_trans hp.left (inside_trans i (inside_span D))
    have hE : Inside (point p) (span E) :=
      inside_trans hp.right (inside_trans j (inside_span E))
    overlap_mono (RatioInterval.Sequence.overlap_levels ((logSpan D h).nested_value hD)
        ((logSpan E k).nested_value hE) (overlap_logSpan h k hD hE) n m)
      (((log D h).map n).inside _ I (RatioInterval.ordered_point p) hp.left i)
      (((log E k).map m).inside _ J (RatioInterval.ordered_point p) hp.right j)

/-! ### Products -/

private theorem scaled_reciprocal {x s t : FiniteRatio} (hx : Lt zero x) (h : Ordered ⟨s, t⟩)
    (hs : Lt zero s) :
    RatioInterval.Same ((point ((x.mul t).sub (x.mul s))).mul
        (RatioInterval.inv ⟨x.mul s, x.mul t⟩))
      ((point (t.sub s)).mul (RatioInterval.inv ⟨s, t⟩)) :=
  have cancel (u : FiniteRatio) : Equivalent (((x.mul t).sub (x.mul s)).mul (x.mul u).inv)
      ((t.sub s).mul u.inv) :=
    equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.inv_mul x u))
      (equivalent_trans (prove rationalRing rationalRingLaws
          (.cons x (.cons t (.cons s (.cons x.inv (.cons u.inv (Variables.nil rationalRing))))))
          (.mul (.sub (.mul e0 e1) (.mul e0 e2)) (.mul e3 (.var 4)))
          (.mul (.mul e0 e3) (.mul (.sub e1 e2) (.var 4))) rfl)
        (equivalent_trans (FiniteRatio.mul_congr
          (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hx)) (equivalent_refl _))
          (FiniteRatio.one_mul _)))
  have small : Le zero (t.sub s) := FiniteRatio.sub_nonneg_iff.mpr h
  have l : Le (x.mul s) (x.mul t) :=
    FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt hx) h
  have large : Le zero ((x.mul t).sub (x.mul s)) := FiniteRatio.sub_nonneg_iff.mpr l
  have a : AvoidsZero ⟨s, t⟩ := Or.inl (And.intro hs (FiniteRatio.lt_of_lt_of_le hs h))
  have b : AvoidsZero ⟨x.mul s, x.mul t⟩ := Or.inl (And.intro (FiniteRatio.mul_pos hx hs)
    (FiniteRatio.mul_pos hx (FiniteRatio.lt_of_lt_of_le hs h)))
  RatioInterval.same_trans
    (RatioInterval.point_mul_of_nonneg large ((RatioInterval.ordered_inv_iff b).mpr l))
    (RatioInterval.same_trans (J := ⟨(t.sub s).mul t.inv, (t.sub s).mul s.inv⟩)
      (And.intro (cancel t) (cancel s))
      (RatioInterval.same_symm
        (RatioInterval.point_mul_of_nonneg small ((RatioInterval.ordered_inv_iff a).mpr h))))

/-- `log(x y) = log(x) + log(y)`: the value at `x y` overlaps the sum of the values at `x` and `y`
at every level, whatever the three domains are. -/
theorem log_mul (hD : Lt zero D.lower) (hE : Lt zero E.lower) (hF : Lt zero F.lower)
    {x y : FiniteRatio} (hx : Inside (point x) D) (hy : Inside (point y) E)
    (hxy : Inside (point (x.mul y)) F) :
    RatioInterval.Sequence.Overlap ((log F hF).value (x.mul y))
      (RatioInterval.Sequence.add ((log D hD).value x) ((log E hE).value y)) :=
  have px : Lt zero x := FiniteRatio.lt_of_lt_of_le hD hx.left
  have py : Lt zero y := FiniteRatio.lt_of_lt_of_le hE hy.left
  let K := span (point y)
  have pK : Lt zero K.lower := span_pos (D := point y) py
  let C : RatioInterval := ⟨x.mul K.lower, x.mul K.upper⟩
  have pC : Lt zero C.lower := FiniteRatio.mul_pos px pK
  have inC {t : FiniteRatio} (ht : Inside (point t) K) : Inside (point (x.mul t)) C :=
    And.intro (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt px) ht.left)
      (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt px) ht.right)
  have a : AvoidsZero K := avoidsZero_of_pos pK (ordered_span _)
  have b : AvoidsZero C := avoidsZero_of_pos pC
    (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt px) (ordered_span _))
  have h1 : Inside (point one) K := one_inside_span _
  have cx := (log D hD).convergent_value hx
  have product : (StreamExtension.reciprocal K a).Primitive
      (fun t => (log C pC).value (x.mul t)) K := fun s t l i n =>
    RatioInterval.overlap_congr (RatioInterval.same_refl _)
      (scaled_reciprocal px l (FiniteRatio.lt_of_lt_of_le pK i.left))
      (primitive_log pC b (x.mul s) (x.mul t)
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt px) l)
        (And.intro (inC (inside_trans (left_inside l) i)).left
          (inC (inside_trans (right_inside l) i)).right) n)
  have shifted : (StreamExtension.reciprocal K a).Primitive
      (fun t => RatioInterval.Sequence.add ((log K pK).value t) ((log D hD).value x)) K :=
    (primitive_log pK a).add_constant cx.ordered
  have hy' : Inside (point y) K := inside_span (point y)
  have meet := StreamExtension.Primitive.determined (inside_refl K)
    (fun _ ht => (log C pC).convergent_value (inC ht))
    (fun _ ht => ((log K pK).convergent_value ht).add cx) product shifted h1 hy'
    (fun n => overlap_mono
      (overlap_log pC hD (RatioInterval.ordered_point _) (RatioInterval.ordered_point x) (inC h1) hx
        (RatioInterval.overlap_of_inside (RatioInterval.ordered_point _) (inside_refl _)
          (RatioInterval.inside_of_same
            (RatioInterval.Sequence.point_congr (rationalRingLaws.mul_one x)))) n n)
      (inside_refl _) (inside_trans (RatioInterval.inside_add_of_zero_mem
          ((log K pK).ordered_value h1 n) (zero_mem_log_one pK n))
        (RatioInterval.inside_of_same (RatioInterval.add_comm _ _))))
  have same (t : FiniteRatio) : Overlap (point t) (point t) :=
    (RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point t)
  have cK := (log K pK).convergent_value hy'
  have cy := (log E hE).convergent_value hy
  have cC := (log C pC).convergent_value (inC hy')
  have swap : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add ((log K pK).value y) ((log D hD).value x))
      (RatioInterval.Sequence.add ((log D hD).value x) ((log E hE).value y)) := fun n =>
    RatioInterval.overlap_congr (RatioInterval.same_refl _) (RatioInterval.add_comm _ _)
      (RatioInterval.overlap_add (overlap_log pK hE (RatioInterval.ordered_point y)
        (RatioInterval.ordered_point y) hy' hy (same y) n n)
        ((RatioInterval.overlap_self_iff _).mpr (cx.ordered n)))
  have nF := (log F hF).nested_value hxy
  overlap_trans_of_convergent nF cC (cx.add cy).nested
    (fun n => overlap_log hF pC (RatioInterval.ordered_point _) (RatioInterval.ordered_point _)
      hxy (inC hy') (same _) n n)
    (overlap_trans_of_convergent cC.nested (cK.add cx) (cx.add cy).nested meet swap)

end Omega.Logarithm
