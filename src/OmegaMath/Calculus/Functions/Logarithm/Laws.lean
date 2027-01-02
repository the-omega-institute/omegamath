/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Range
public import OmegaMath.Calculus.Functions.Logarithm.Basic

/-!
Omega original.

Consequences of the definition of the logarithm. The rule for products holds for interval arguments,
the logarithm of the reciprocal is the negative of the logarithm, `1 - 1 / x ≤ log(x) ≤ x - 1`, and
the integral of `1 / t` from `a` to `b` is `log(b) - log(a)`.
-/

noncomputable section

@[expose] public section

namespace Omega.Logarithm

open Omega.Polynomial (Expr Variables prove proveOf e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent overlap_mono const overlap_trans_of_convergent)
open Integral (StreamExtension)

variable {D E F I J K : RatioInterval}

private theorem inside_of_mem {x : FiniteRatio} (o : Ordered I) (h : Mem x I) :
    Inside (point x) I := (RatioInterval.mem_iff_of_ordered o).mp h

/-- `log(x y) = log(x) + log(y)` on intervals: if `K` overlaps `I J`, the value at `K` overlaps the
sum of the values at `I` and `J` at every level, whatever the three domains are. -/
theorem log_mul_of_overlap (hD : Lt zero D.lower) (hE : Lt zero E.lower) (hF : Lt zero F.lower)
    (oI : Ordered I) (oJ : Ordered J) (oK : Ordered K) (i : Inside I D) (j : Inside J E)
    (k : Inside K F) (h : Overlap K (I.mul J)) (n : Nat) :
    Overlap (((log F hF).map n).toFun K)
      ((((log D hD).map n).toFun I).add (((log E hE).map n).toFun J)) :=
  (RatioInterval.Sequence.common_inside oK (RatioInterval.ordered_mul I J) h).elim fun z hz =>
    ((RatioInterval.mul_range I J z).mp hz.right).elim fun x hx => hx.elim fun y hy =>
      have xI := inside_of_mem oI hy.left
      have yJ := inside_of_mem oJ hy.right.left
      have zK : Inside (point (x.mul y)) K := inside_trans
        (RatioInterval.inside_of_same (RatioInterval.Sequence.point_congr
          (equivalent_symm hy.right.right))) hz.left
      overlap_mono (log_mul hD hE hF (inside_trans xI i) (inside_trans yJ j)
          (inside_trans zK k) n)
        (((log F hF).map n).inside _ K (RatioInterval.ordered_point _) zK k)
        (RatioInterval.inside_add
          (((log D hD).map n).inside _ I (RatioInterval.ordered_point x) xI i)
          (((log E hE).map n).inside _ J (RatioInterval.ordered_point y) yJ j))

/-- `log(1 / x) = -log(x)`: the two sides overlap at every level, whatever the two domains are. -/
theorem log_inv (hD : Lt zero D.lower) (hE : Lt zero E.lower) {x : FiniteRatio}
    (hx : Inside (point x) D) (hy : Inside (point x.inv) E) :
    RatioInterval.Sequence.Overlap ((log E hE).value x.inv)
      (RatioInterval.Sequence.neg ((log D hD).value x)) := fun n =>
  have px : Lt zero x := FiniteRatio.lt_of_lt_of_le hD hx.left
  have unit : Equivalent (x.mul x.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos px)
  have p1 : Lt zero (point one).lower := FiniteRatio.zero_lt_one
  have i1 : Inside (point one) (point one) := inside_refl _
  have ix : Inside (point (x.mul x.inv)) (point one) :=
    RatioInterval.inside_of_same (RatioInterval.Sequence.point_congr unit)
  have cA := (log D hD).convergent_value hx
  have cB := (log E hE).convergent_value hy
  have zeros : RatioInterval.Sequence.Overlap (const zero)
      (RatioInterval.Sequence.add ((log D hD).value x) ((log E hE).value x.inv)) :=
    overlap_trans_of_convergent (RatioInterval.Sequence.convergent_const zero).nested
      ((log (point one) p1).convergent_value ix) (cA.add cB).nested
      (fun m => overlap_mono (I := point zero) (RatioInterval.overlap_symm
          ((RatioInterval.mem_iff_of_ordered ((log (point one) p1).ordered_value i1 m)).mp
            (zero_mem_log_one p1 m))) (inside_refl _)
        (RatioInterval.inside_of_same
          ((log (point one) p1).value_congr i1 (equivalent_symm unit) m)))
      (log_mul hD hE p1 hx hy ix)
  (RatioInterval.exists_add_of_overlap (cA.ordered n) (cB.ordered n)
    (RatioInterval.ordered_point zero) (zeros n)).elim fun p hp => hp.elim fun q hq =>
      have sum : Equivalent (p.add q) zero := FiniteRatio.le_antisymm hq.right.right hq.right.left
      RatioInterval.overlap_of_mem (x := q) (cB.ordered n) (cA.neg.ordered n)
        ((RatioInterval.mem_iff_of_ordered (cB.ordered n)).mpr hq.left.right)
        (RatioInterval.mem_congr (x := p.neg)
          (proveOf rationalRingLaws (.cons p (.cons q (.nil rationalRing))) e0.neg e1
            (.neg .one) (e0.add e1) .zero sum rfl)
          (RatioInterval.mem_neg_iff.mpr
            ((RatioInterval.mem_iff_of_ordered (cA.ordered n)).mpr hq.left.left)))

/-! ### Bounds -/

/-- `1 - 1 / x ≤ log(x) ≤ x - 1`: every interval of the value at `x` overlaps the interval
`[1 - 1 / x, x - 1]`. -/
theorem log_bounds (h : Lt zero D.lower) {x : FiniteRatio} (hx : Inside (point x) D) :
    RatioInterval.Sequence.Overlap ((log D h).value x)
      (fun _ => ⟨one.sub x.inv, x.sub one⟩) :=
  let L := logSpan D h
  have px : Lt zero x := FiniteRatio.lt_of_lt_of_le h hx.left
  have hs : Inside (point x) (span D) := inside_trans hx (inside_span D)
  have h1 : Inside (point one) (span D) := one_inside_span D
  have cx := L.convergent_value hs
  have c1 := L.convergent_value h1
  have one_inv : Equivalent one.inv one := equivalent_refl one
  have unit : Equivalent (x.mul x.inv) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos px)
  have first : Equivalent ((x.sub one).mul x.inv) (one.sub x.inv) :=
    proveOf rationalRingLaws (.cons x (.cons x.inv (.nil rationalRing)))
      (.mul (.sub e0 .one) e1) (.sub .one e1) .one (e0.mul e1) .one unit rfl
  have second : Equivalent ((x.sub one).mul one.inv) (x.sub one) :=
    equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) one_inv)
      (rationalRingLaws.mul_one _)
  have difference : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add (L.value x) (RatioInterval.Sequence.neg (L.value one)))
      (fun _ => ⟨one.sub x.inv, x.sub one⟩) := fun n =>
    (FiniteRatio.le_total one x).elim
      (fun l =>
        have b : AvoidsZero ⟨one, x⟩ := Or.inl (And.intro FiniteRatio.zero_lt_one px)
        RatioInterval.overlap_congr (RatioInterval.same_refl _) (RatioInterval.same_trans
          (RatioInterval.point_mul_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr l)
            ((RatioInterval.ordered_inv_iff b).mpr l)) (And.intro first second))
          (primitive_logSpan h one x l (And.intro h1.left hs.right) n))
      (fun l =>
        have b : AvoidsZero ⟨x, one⟩ := Or.inl (And.intro px FiniteRatio.zero_lt_one)
        have flip {u v : FiniteRatio} (e : Equivalent ((x.sub one).mul u) v) :
            Equivalent ((one.sub x).mul u).neg v := equivalent_trans
          (prove rationalRing rationalRingLaws (.cons x (.cons u (.nil rationalRing)))
            (.neg (.mul (.sub .one e0) e1)) (.mul (.sub e0 .one) e1) rfl) e
        RatioInterval.overlap_congr
          (And.intro (FiniteRatio.neg_sub _ _) (FiniteRatio.neg_sub _ _))
          (RatioInterval.same_trans (RatioInterval.neg_congr
            (RatioInterval.point_mul_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr l)
              ((RatioInterval.ordered_inv_iff b).mpr l))) (And.intro (flip first) (flip second)))
          (RatioInterval.overlap_neg_iff.mpr
            (primitive_logSpan h x one l (And.intro hs.left h1.right) n)))
  overlap_trans_of_convergent cx.nested (cx.add c1.neg) (fun _ _ _ => inside_refl _)
    (fun n => RatioInterval.overlap_of_inside (cx.ordered n) (inside_refl _)
      (RatioInterval.inside_add_of_zero_mem (c1.neg.ordered n)
        (RatioInterval.mem_congr FiniteRatio.neg_zero
          (RatioInterval.mem_neg_iff.mpr (zero_mem_logSpan_one h n))))) difference

/-! ### The integral of the reciprocal -/

/-- The integral of `1 / t` from `a` to `b` overlaps `log(b) - log(a)`, for rational `a ≤ b` in an
interval with a positive lower end. -/
theorem integral_reciprocal (h : Lt zero D.lower) (z : AvoidsZero D) {a b : FiniteRatio}
    (l : Le a b) (g : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((StreamExtension.reciprocal D z).integral a b)
      ((log D h).difference b a) := (primitive_log h z).overlap_integral l g

end Omega.Logarithm
