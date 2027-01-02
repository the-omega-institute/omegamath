/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Root
public import OmegaMath.Calculus.Functions.Exponential.Trigonometric

/-!
Omega original.

Sine and cosine of the arctangent: `sin(arctan x) = x cos(arctan x)` and
`cos(arctan x) = 1 / √(1 + x²)`, so the cosine of an arctangent is positive. The argument is any
convergent sequence of intervals, and `arctan x` may be given by any convergent sequence that
overlaps the computed value.

Both identities come from one computation: `cos(arctan x) + x sin(arctan x)` and
`sin(arctan x) - x cos(arctan x)` have the derivative `x / (1 + x²)` times themselves, so their
quotients by `√(1 + x²)` are constant.
-/

noncomputable section

@[expose] public section

namespace Omega.Arctangent

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap AvoidsZero point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const overlap_trans_of_convergent)
open RatioInterval.Sequence (AtMost Precedes)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity)
open PowerSeries (sin cos)

variable {D E F : RatioInterval}

/-! ### Values at rational points -/

/-- The function `√(1 + x²)` has the rational value `y ≥ 0` at `x` if `y² = 1 + x²`. -/
theorem hasValue_root {x y : FiniteRatio} (hx : Inside (point x) D) (hy : Le zero y)
    (e : Equivalent (y.mul y) (onePlus x)) : (root D).HasValue x y :=
  have i := inside_refl D
  have inE := inside_denominatorRange hx
  let h := FiniteRatio.le_of_lt FiniteRatio.zero_lt_one
  have near : RatioInterval.Sequence.Overlap ((root D).value x)
      ((SquareRoot.sqrt (denominatorRange D) h).value (onePlus x)) :=
    (hasValue_denominator x).overlap_compose (o := fun _ => ordered_denominatorRange D) i
      (staysIn_denominatorRange D) hx inE
  have square : RatioInterval.Sequence.Overlap (const y)
      ((SquareRoot.sqrt (denominatorRange D) h).value (onePlus x)) := fun n =>
    SquareRoot.overlap_of_square h (RatioInterval.ordered_point _) inE
      (RatioInterval.ordered_point y) hy
      (RatioInterval.overlap_congr (RatioInterval.same_symm (Integral.point_mul_point y y))
        (RatioInterval.same_refl _) (RatioInterval.Sequence.overlap_const e n)) n
  overlap_trans_of_convergent ((root D).nested_value hx)
    ((SquareRoot.sqrt (denominatorRange D) h).convergent_value inE) (convergent_const y).nested near
    (RatioInterval.Sequence.overlap_symm square)

/-- The interval of the values of the arctangent on `D` at level zero. It contains all values. -/
def arctanRange (D : RatioInterval) : RatioInterval := ((arctan D).map Nat.zero).toFun D

/-- The values of the arctangent at level `n` lie in the range. -/
theorem inside_arctanRange {I : RatioInterval} (o : Ordered I) (h : Inside I D) (n : Nat) :
    Inside (((arctan D).map n).toFun I) (arctanRange D) := (arctan D).inside_whole o h n

private theorem ordered_around (p : FiniteRatio) : Ordered (PowerSeries.around p) :=
  FiniteRatio.le_trans (PowerSeries.zero_inside_around p).left
    (PowerSeries.zero_inside_around p).right

/-- The sine of the arctangent on `[-|p|, |p|]`, as a function. -/
private def sinAround (p : FiniteRatio) : StreamExtension (PowerSeries.around p) :=
  (sin (arctanRange (PowerSeries.around p))).compose (arctan (PowerSeries.around p))
    (fun o => ((arctan (PowerSeries.around p)).map Nat.zero).ordered _ o (inside_refl _))

private def cosAround (p : FiniteRatio) : StreamExtension (PowerSeries.around p) :=
  (cos (arctanRange (PowerSeries.around p))).compose (arctan (PowerSeries.around p))
    (fun o => ((arctan (PowerSeries.around p)).map Nat.zero).ordered _ o (inside_refl _))

private theorem stays (p : FiniteRatio) : (arctan (PowerSeries.around p)).StaysIn
    (PowerSeries.around p) (arctanRange (PowerSeries.around p)) :=
  (arctan (PowerSeries.around p)).staysIn_of_level (inside_refl _) Nat.zero (inside_refl _)

private theorem primitive_sinAround (p : FiniteRatio) :
    ((cosAround p).mul (slope (PowerSeries.around p))).Primitive (sinAround p).value
      (PowerSeries.around p) :=
  let F := arctanRange (PowerSeries.around p)
  StreamExtension.Primitive.compose (g := cos F) (G := sin F) (PowerSeries.primitive_sin F F)
    (primitive_arctan (PowerSeries.around p)) (inside_refl _) (stays p) _

private theorem primitive_cosAround (p : FiniteRatio) :
    ((sinAround p).neg.mul (slope (PowerSeries.around p))).Primitive (cosAround p).value
      (PowerSeries.around p) :=
  let K := PowerSeries.around p
  let F := arctanRange K
  have i := inside_refl K
  have raw : (((sin F).neg.compose (arctan K)
      (fun o => ((arctan K).map Nat.zero).ordered _ o (inside_refl _))).mul (slope K)).Primitive
      (cosAround p).value K :=
    StreamExtension.Primitive.compose (g := (sin F).neg) (G := cos F)
      (PowerSeries.primitive_cos F F) (primitive_arctan K) i (stays p) _
  raw.of_agree i i (fun _ hx => (cosAround p).convergent_value hx)
    ((StreamExtension.Agree.compose_neg (StreamExtension.Agree.refl (sinAround p) i)).mul
      (StreamExtension.Agree.refl (slope K) i))

private theorem zero_inside_range (p : FiniteRatio) :
    Inside (point zero) (arctanRange (PowerSeries.around p)) :=
  have h0 := PowerSeries.zero_inside_around p
  have v := hasValue_arctan_zero (D := PowerSeries.around p) Nat.zero
  inside_trans (I := point zero) (J := (arctan (PowerSeries.around p)).value zero Nat.zero)
    (And.intro v.left v.right) (inside_arctanRange (RatioInterval.ordered_point zero) h0 Nat.zero)

private theorem cosAround_zero (p : FiniteRatio) : (cosAround p).HasValue zero one :=
  have h0 := PowerSeries.zero_inside_around p
  let F := arctanRange (PowerSeries.around p)
  have r := zero_inside_range p
  have v : (cos F).HasValue zero one := fun n =>
    (RatioInterval.mem_iff_of_ordered ((cos F).ordered_value r n)).mp
      (PowerSeries.one_mem_cos_zero r n)
  (hasValue_arctan_zero (D := PowerSeries.around p)).compose v (inside_refl _) (stays p) h0 r

private theorem sinAround_zero (p : FiniteRatio) : (sinAround p).HasValue zero zero :=
  have h0 := PowerSeries.zero_inside_around p
  let F := arctanRange (PowerSeries.around p)
  have r := zero_inside_range p
  have v : (sin F).HasValue zero zero := fun n =>
    (RatioInterval.mem_iff_of_ordered ((sin F).ordered_value r n)).mp
      (PowerSeries.zero_mem_sin_zero r n)
  (hasValue_arctan_zero (D := PowerSeries.around p)).compose v (inside_refl _) (stays p) h0 r

private theorem inverseRoot_zero (p : FiniteRatio) :
    (inverseRoot (PowerSeries.around p)).HasValue zero one :=
  let K := PowerSeries.around p
  have h0 := PowerSeries.zero_inside_around p
  have r0 : (root K).HasValue zero one := hasValue_root h0 FiniteRatio.zero_le_one
    (prove rationalRing rationalRingLaws (.nil rationalRing) (Expr.one.mul .one)
      (Expr.one.add (.mul .zero .zero)) rfl)
  let r : ConvergentSequence := (root K).element h0
  let q : ConvergentSequence := (inverseRoot K).element h0
  proveOf₂ convergentRingLaws (.cons r (.cons q (.nil convergentRing))) e1 .one
    e1.neg e0 .one .one (e0.mul e1) .one r0 (root_mul_inverseRoot h0) rfl

/-! ### The two constant quotients -/

private theorem sum_quotient (p : FiniteRatio) :
    RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul
      (RatioInterval.Sequence.add ((cosAround p).value p)
        (RatioInterval.Sequence.mul (const p) ((sinAround p).value p)))
      ((inverseRoot (PowerSeries.around p)).value p)) (const one) :=
  let K := PowerSeries.around p
  have i := inside_refl K
  have h0 := PowerSeries.zero_inside_around p
  have hp := PowerSeries.self_inside_around p
  let S := sinAround p
  let C := cosAround p
  let V : StreamExtension K := C.add ((identity K).mul S)
  let v : StreamExtension K := (S.neg.mul (slope K)).add
    (((constant K one).mul S).add ((identity K).mul (C.mul (slope K))))
  have raw : v.Primitive V.value K :=
    StreamExtension.Primitive.add i (primitive_cosAround p)
      (StreamExtension.Primitive.mul i (StreamExtension.primitive_identity K)
        (primitive_sinAround p))
  have same : v.Agree (((identity K).mul (slope K)).mul V) K := fun x hx =>
    let c : ConvergentSequence := C.element hx
    let s : ConvergentSequence := S.element hx
    let w : ConvergentSequence := (slope K).element hx
    let X : ConvergentSequence := constantSequence x
    proveOf convergentRingLaws (.cons c (.cons s (.cons w (.cons X (.nil convergentRing)))))
      ((e1.neg.mul e2).add ((Expr.one.mul e1).add (e3.mul (e0.mul e2))))
      ((e3.mul e2).mul (e0.add (e3.mul e1))) e1.neg (e2.mul (.add .one (e3.mul e3))) .one
      (slope_mul_denominator hx) rfl
  have start : (V.mul (inverseRoot K)).HasValue zero one :=
    (((cosAround_zero p).add ((StreamExtension.hasValue_identity zero).mul
      (sinAround_zero p))).mul (inverseRoot_zero p)).congr
      (prove rationalRing rationalRingLaws (.nil rationalRing)
        ((Expr.one.add (.mul .zero .zero)).mul .one) .one rfl)
  overlap_trans_of_convergent ((V.mul (inverseRoot K)).nested_value hp)
    ((V.mul (inverseRoot K)).convergent_value h0) (convergent_const one).nested
    (constant_quotient raw same hp h0) start

private theorem difference_quotient (p : FiniteRatio) :
    RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul
      (RatioInterval.Sequence.add ((sinAround p).value p) (RatioInterval.Sequence.neg
        (RatioInterval.Sequence.mul (const p) ((cosAround p).value p))))
      ((inverseRoot (PowerSeries.around p)).value p)) (const zero) :=
  let K := PowerSeries.around p
  have i := inside_refl K
  have h0 := PowerSeries.zero_inside_around p
  have hp := PowerSeries.self_inside_around p
  let S := sinAround p
  let C := cosAround p
  let V : StreamExtension K := S.add ((identity K).mul C).neg
  let v : StreamExtension K := (C.mul (slope K)).add
    (((constant K one).mul C).add ((identity K).mul (S.neg.mul (slope K)))).neg
  have inner : (((constant K one).mul C).add ((identity K).mul (S.neg.mul (slope K)))).Primitive
      ((identity K).mul C).value K :=
    StreamExtension.Primitive.mul i (StreamExtension.primitive_identity K) (primitive_cosAround p)
  have raw : v.Primitive V.value K :=
    StreamExtension.Primitive.add i (primitive_sinAround p) inner.neg
  have same : v.Agree (((identity K).mul (slope K)).mul V) K := fun x hx =>
    let c : ConvergentSequence := C.element hx
    let s : ConvergentSequence := S.element hx
    let w : ConvergentSequence := (slope K).element hx
    let X : ConvergentSequence := constantSequence x
    proveOf convergentRingLaws (.cons c (.cons s (.cons w (.cons X (.nil convergentRing)))))
      ((e0.mul e2).add ((Expr.one.mul e0).add (e3.mul (e1.neg.mul e2))).neg)
      ((e3.mul e2).mul (e1.add (e3.mul e0).neg)) e0 (e2.mul (.add .one (e3.mul e3))) .one
      (slope_mul_denominator hx) rfl
  have start : (V.mul (inverseRoot K)).HasValue zero zero :=
    (((sinAround_zero p).add ((StreamExtension.hasValue_identity zero).mul
      (cosAround_zero p)).neg).mul (inverseRoot_zero p)).congr
      (prove rationalRing rationalRingLaws (.nil rationalRing)
        ((Expr.zero.add (Expr.mul .zero .one).neg).mul .one) .zero rfl)
  overlap_trans_of_convergent ((V.mul (inverseRoot K)).nested_value hp)
    ((V.mul (inverseRoot K)).convergent_value h0) (convergent_const zero).nested
    (constant_quotient raw same hp h0) start

/-- At the point `p` the sine is `p` times the cosine, and the product of the cosine with
`√(1 + p²)` is one. -/
private theorem around_relations (p : FiniteRatio) :
    And (RatioInterval.Sequence.Overlap ((sinAround p).value p)
        (RatioInterval.Sequence.mul (const p) ((cosAround p).value p)))
      (RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul ((cosAround p).value p)
        ((root (PowerSeries.around p)).value p)) (const one)) :=
  let K := PowerSeries.around p
  have hp := PowerSeries.self_inside_around p
  let c : ConvergentSequence := (cosAround p).element hp
  let s : ConvergentSequence := (sinAround p).element hp
  let r : ConvergentSequence := (root K).element hp
  let q : ConvergentSequence := (inverseRoot K).element hp
  let X : ConvergentSequence := constantSequence p
  let vars := Variables.cons c (.cons s (.cons r (.cons q (.cons X (.nil convergentRing)))))
  have unit : convergentRing.eqv (convergentRing.mul r q) convergentRing.one :=
    root_mul_inverseRoot hp
  have sine : convergentRing.eqv s (convergentRing.mul X c) :=
    proveOf₂ convergentRingLaws vars e1 (e4.mul e0) (e1.add (e4.mul e0).neg).neg (e2.mul e3) .one
      e2 ((e1.add (e4.mul e0).neg).mul e3) .zero unit (difference_quotient p) rfl
  have first : convergentRing.eqv (convergentRing.mul (convergentRing.mul c (convergentRing.add
      convergentRing.one (convergentRing.mul X X))) q) convergentRing.one :=
    proveOf₂ convergentRingLaws vars ((e0.mul (.add .one (e4.mul e4))).mul e3) .one
      .one ((e0.add (e4.mul e1)).mul e3) .one (e4.mul e3).neg e1 (e4.mul e0) (sum_quotient p) sine
      rfl
  have second : convergentRing.eqv (convergentRing.mul (convergentRing.mul c
      (convergentRing.mul r r)) q) convergentRing.one :=
    proveOf₂ convergentRingLaws vars ((e0.mul (e2.mul e2)).mul e3) .one
      .one ((e0.mul (.add .one (e4.mul e4))).mul e3) .one (e0.mul e3) (e2.mul e2)
      (.add .one (e4.mul e4)) first (root_mul_self hp) rfl
  And.intro sine (proveOf₂ convergentRingLaws vars (e0.mul e2) .one
    .one ((e0.mul (e2.mul e2)).mul e3) .one (e0.mul e2).neg (e2.mul e3) .one second unit rfl)

/-! ### Any domain and any representation of the value -/

/-- The sine and the cosine at a sequence `z` that overlaps `arctan p`, for a rational `p`, overlap
the two functions on `[-|p|, |p|]`. -/
private theorem overlap_around {p : FiniteRatio} (hp : Inside (point p) D)
    {z : Nat → RatioInterval} (e : RatioInterval.Sequence.Overlap ((arctan D).value p) z)
    (cz : Convergent z) (hz : ∀ n, Inside (z n) F) :
    And (RatioInterval.Sequence.Overlap ((sin F).along z) ((sinAround p).value p))
      (RatioInterval.Sequence.Overlap ((cos F).along z) ((cosAround p).value p)) :=
  let K := PowerSeries.around p
  let R := arctanRange K
  have hs := PowerSeries.self_inside_around p
  have i := inside_refl K
  have cv := (arctan K).convergent_value hs
  have inR (n : Nat) : Inside ((arctan K).value p n) R :=
    inside_arctanRange (RatioInterval.ordered_point p) hs n
  have near : RatioInterval.Sequence.Overlap z ((arctan K).value p) :=
    RatioInterval.Sequence.overlap_symm (overlap_trans_of_convergent cv.nested
      ((arctan D).convergent_value hp) cz.nested (overlap_arctan_value hs hp) e)
  have self := RatioInterval.Sequence.overlap_self_iff.mpr cv.ordered
  have sineK : RatioInterval.Sequence.Overlap ((sinAround p).value p)
      ((sin R).along ((arctan K).value p)) :=
    (sin R).overlap_compose (arctan K) _ i (stays p) hs cv inR self
  have cosineK : RatioInterval.Sequence.Overlap ((cosAround p).value p)
      ((cos R).along ((arctan K).value p)) :=
    (cos R).overlap_compose (arctan K) _ i (stays p) hs cv inR self
  And.intro
    (overlap_trans_of_convergent ((sin F).nested_along cz.ordered cz.nested hz)
      ((sin R).convergent_along cv inR) ((sinAround p).nested_value hs)
      (fun n => PowerSeries.overlap_sin F R (near n) n)
      (RatioInterval.Sequence.overlap_symm sineK))
    (overlap_trans_of_convergent ((cos F).nested_along cz.ordered cz.nested hz)
      ((cos R).convergent_along cv inR) ((cosAround p).nested_value hs)
      (fun n => PowerSeries.overlap_cos F R (near n) n)
      (RatioInterval.Sequence.overlap_symm cosineK))

/-- If the product of `c` with nonnegative intervals `r` is one, no level of `c` lies below zero. -/
theorem nonneg_of_mul_one {c r : Nat → RatioInterval} (oc : RatioInterval.Sequence.Ordered c)
    (or : RatioInterval.Sequence.Ordered r) (hr : ∀ n, Le zero (r n).lower)
    (h : RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul c r) (const one)) :
    AtMost (const zero) c := fun n =>
  (FiniteRatio.lt_or_le (c n).upper zero).elim
    (fun l => ((RatioInterval.mul_range (c n) (r n) one).mp (And.intro (h n).left (h n).right)).elim
      fun a ha => ha.elim fun b hb =>
        have na : Le a zero := FiniteRatio.le_trans
          ((RatioInterval.mem_iff_of_ordered (oc n)).mp hb.left).right (FiniteRatio.le_of_lt l)
        have nb : Le zero b := FiniteRatio.le_trans (hr n)
          ((RatioInterval.mem_iff_of_ordered (or n)).mp hb.right.left).left
        have negative : Le (a.mul b) zero := FiniteRatio.le_congr (equivalent_refl _)
          (equivalent_trans (rationalRingLaws.mul_comm _ _) (rationalRingLaws.mul_zero b))
          (FiniteRatio.mul_le_mul_of_nonneg_right nb na)
        False.elim (FiniteRatio.lt_iff_not_le.mp FiniteRatio.zero_lt_one
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent hb.right.right) negative)))
    (fun l => l)

/-- If the square of a nonnegative convergent sequence `c` is the rational number `q` with
`0 ≤ q ≤ 1`, then `q ≤ c`. -/
theorem atMost_of_square {c : Nat → RatioInterval} (cc : Convergent c) (hc : AtMost (const zero) c)
    {q : FiniteRatio} (hq : Le zero q) (q1 : Le q one)
    (h : RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul c c) (const q)) :
    AtMost (const q) c :=
  have i : ∀ _ : Nat, Inside (point q) (point q) := fun _ => inside_refl (point q)
  let s := SquareRoot.sqrt (point q) hq
  have near : RatioInterval.Sequence.Overlap c (s.along (const q)) :=
    (SquareRoot.overlap_sqrt_iff hq (convergent_const q) i cc).mpr (And.intro h hc)
  have large : AtMost (const q) (s.along (const q)) := fun n =>
    have b := SquareRoot.sqrt_bounds hq (RatioInterval.ordered_point q) (inside_refl (point q)) n
    let v := ((s.map n).toFun (point q)).upper
    have hv : Le zero v := FiniteRatio.le_trans b.left
      ((s.map n).ordered _ (RatioInterval.ordered_point q) (inside_refl (point q)))
    (FiniteRatio.lt_or_le v q).elim
      (fun l => FiniteRatio.le_trans b.right.right (FiniteRatio.le_congr (equivalent_refl _)
        (rationalRingLaws.mul_one v) (FiniteRatio.mul_le_mul_of_nonneg_left hv
          (FiniteRatio.le_trans (FiniteRatio.le_of_lt l) q1))))
      (fun l => l)
  have cs := s.convergent_along (convergent_const q) i
  large.trans (convergent_const q).nested cs cc.nested
    (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm near))

/-- The functions `sin(arctan x)` and `cos(arctan x)` on `D`. -/
private def sinArctan (D : RatioInterval) : StreamExtension D :=
  (sin (arctanRange D)).comp (arctan D) (inside_refl _)

private def cosArctan (D : RatioInterval) : StreamExtension D :=
  (cos (arctanRange D)).comp (arctan D) (inside_refl _)

private theorem point_relations {p : FiniteRatio} (hp : Inside (point p) D) :
    And (RatioInterval.Sequence.Overlap ((sinArctan D).value p)
        (RatioInterval.Sequence.mul (const p) ((cosArctan D).value p)))
      (And (RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul (RatioInterval.Sequence.mul
          ((cosArctan D).value p) ((cosArctan D).value p))
          (RatioInterval.Sequence.add (const one) (RatioInterval.Sequence.mul (const p) (const p))))
          (const one))
        (AtMost (const (onePlus p).inv) ((cosArctan D).value p))) :=
  let K := PowerSeries.around p
  have hs := PowerSeries.self_inside_around p
  have cv := (arctan D).convergent_value hp
  have near := overlap_around (F := arctanRange D) hp
    (RatioInterval.Sequence.overlap_self_iff.mpr cv.ordered) cv
    (fun n => inside_arctanRange (RatioInterval.ordered_point p) hp n)
  have base := around_relations p
  let s : ConvergentSequence := (sinArctan D).element hp
  let c : ConvergentSequence := (cosArctan D).element hp
  let s0 : ConvergentSequence := (sinAround p).element hs
  let c0 : ConvergentSequence := (cosAround p).element hs
  let r : ConvergentSequence := (root K).element hs
  let X : ConvergentSequence := constantSequence p
  have es : convergentRing.eqv s s0 := near.left
  have ec : convergentRing.eqv c c0 := near.right
  have sine0 : convergentRing.eqv s0 (convergentRing.mul X c0) := base.left
  have unit0 : convergentRing.eqv (convergentRing.mul c0 r) convergentRing.one := base.right
  have sine : convergentRing.eqv s (convergentRing.mul X c) :=
    convergentRingLaws.trans es (convergentRingLaws.trans sine0
      (convergentRingLaws.mul_congr (convergentRingLaws.refl X) (convergentRingLaws.symm ec)))
  have unit : convergentRing.eqv (convergentRing.mul c r) convergentRing.one :=
    convergentRingLaws.trans (convergentRingLaws.mul_congr ec (convergentRingLaws.refl r)) unit0
  have square : convergentRing.eqv (convergentRing.mul (convergentRing.mul c c)
      (convergentRing.add convergentRing.one (convergentRing.mul X X))) convergentRing.one :=
    proveOf₂ convergentRingLaws (.cons c (.cons r (.cons X (.nil convergentRing))))
      ((e0.mul e0).mul (.add .one (e2.mul e2))) .one
      (e0.mul e0).neg (e1.mul e1) (.add .one (e2.mul e2))
      ((e0.mul e1).add .one) (e0.mul e1) .one (root_mul_self hs) unit rfl
  let Q : ConvergentSequence := constantSequence (onePlus p).inv
  have inverse : convergentRing.eqv (convergentRing.mul Q
      (convergentRing.add convergentRing.one (convergentRing.mul X X))) convergentRing.one :=
    ((StreamExtension.hasValue_constant (D := D) (onePlus p).inv p).mul
      (hasValue_denominator p)).congr
      (equivalent_trans (rationalRingLaws.mul_comm _ _) (onePlus_mul_inv p))
  have value : convergentRing.eqv (convergentRing.mul c c) Q :=
    proveOf₂ convergentRingLaws (.cons c (.cons Q (.cons X (.nil convergentRing))))
      (e0.mul e0) e1 (e0.mul e0).neg (e1.mul (.add .one (e2.mul e2))) .one
      e1 ((e0.mul e0).mul (.add .one (e2.mul e2))) .one inverse square rfl
  And.intro sine (And.intro square (atMost_of_square c.property
    (nonneg_of_mul_one c.property.ordered r.property.ordered (root_nonneg hs) unit)
    (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr (onePlus_pos p)))
    (FiniteRatio.le_congr (equivalent_refl _) FiniteRatio.inv_one
      (FiniteRatio.inv_le_inv_of_pos FiniteRatio.zero_lt_one (one_le_onePlus p))) value))

/-! ### The theorems -/

section Sequences

variable {x y : Nat → RatioInterval}

private theorem transfer (e : RatioInterval.Sequence.Overlap ((arctan D).along x) y) :
    And (RatioInterval.Sequence.Overlap ((sin F).along y) ((sinArctan D).along x))
      (RatioInterval.Sequence.Overlap ((cos F).along y) ((cosArctan D).along x)) :=
  And.intro
    (fun n => PowerSeries.overlap_sin F (arctanRange D) (RatioInterval.overlap_symm (e n)) n)
    (fun n => PowerSeries.overlap_cos F (arctanRange D) (RatioInterval.overlap_symm (e n)) n)

/-- `sin(arctan x) = x cos(arctan x)` for every convergent sequence `x` inside `D`. The sequence `y`
is any representation of `arctan x`, and the interval `F` is any domain that contains it. -/
theorem sin_arctan (cx : Convergent x) (hx : ∀ n, Inside (x n) D) (cy : Convergent y)
    (hy : ∀ n, Inside (y n) F) (e : RatioInterval.Sequence.Overlap ((arctan D).along x) y) :
    RatioInterval.Sequence.Overlap ((sin F).along y)
      (RatioInterval.Sequence.mul x ((cos F).along y)) :=
  let s : ConvergentSequence := ⟨(sin F).along y, (sin F).convergent_along cy hy⟩
  let c : ConvergentSequence := ⟨(cos F).along y, (cos F).convergent_along cy hy⟩
  let s0 : ConvergentSequence := ⟨(sinArctan D).along x, (sinArctan D).convergent_along cx hx⟩
  let c0 : ConvergentSequence := ⟨(cosArctan D).along x, (cosArctan D).convergent_along cx hx⟩
  let X : ConvergentSequence := ⟨x, cx⟩
  have t := transfer (F := F) e
  have es : convergentRing.eqv s s0 := t.left
  have ec : convergentRing.eqv c c0 := t.right
  have lifted : convergentRing.eqv s0 (convergentRing.mul X c0) :=
    (sinArctan D).overlap_along ((identity D).mul (cosArctan D))
      (fun _ hp => (point_relations hp).left) cx.ordered cx.ordered hx hx
      (RatioInterval.Sequence.overlap_self_iff.mpr cx.ordered)
  convergentRingLaws.trans es (convergentRingLaws.trans lifted
    (convergentRingLaws.mul_congr (convergentRingLaws.refl X) (convergentRingLaws.symm ec)))

/-- `cos(arctan x)² (1 + x²) = 1` for every convergent sequence `x` inside `D`. -/
theorem cos_arctan_mul_self (cx : Convergent x) (hx : ∀ n, Inside (x n) D) (cy : Convergent y)
    (hy : ∀ n, Inside (y n) F) (e : RatioInterval.Sequence.Overlap ((arctan D).along x) y) :
    RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.mul (RatioInterval.Sequence.mul ((cos F).along y) ((cos F).along y))
        (RatioInterval.Sequence.add (const one) (RatioInterval.Sequence.mul x x))) (const one) :=
  let c : ConvergentSequence := ⟨(cos F).along y, (cos F).convergent_along cy hy⟩
  let c0 : ConvergentSequence := ⟨(cosArctan D).along x, (cosArctan D).convergent_along cx hx⟩
  let X : ConvergentSequence := ⟨x, cx⟩
  have ec : convergentRing.eqv c c0 := (transfer (F := F) e).right
  let d : ConvergentSequence := convergentRing.add convergentRing.one (convergentRing.mul X X)
  have lifted : convergentRing.eqv (convergentRing.mul (convergentRing.mul c0 c0) d)
      convergentRing.one :=
    (((cosArctan D).mul (cosArctan D)).mul (denominator D)).overlap_along (constant D one)
      (fun _ hp => (point_relations hp).right.left) cx.ordered cx.ordered hx hx
      (RatioInterval.Sequence.overlap_self_iff.mpr cx.ordered)
  convergentRingLaws.trans (convergentRingLaws.mul_congr (convergentRingLaws.mul_congr ec ec)
    (convergentRingLaws.refl d)) lifted

/-- The cosine of the arctangent on `D` is at least `1 / (1 + m²)`, where `m` is the greatest
absolute value in `D`. -/
theorem cos_arctan_ge (cx : Convergent x) (hx : ∀ n, Inside (x n) D) (cy : Convergent y)
    (hy : ∀ n, Inside (y n) F) (e : RatioInterval.Sequence.Overlap ((arctan D).along x) y) :
    AtMost (const (onePlus D.magnitude).inv) ((cos F).along y) :=
  have lifted : AtMost (const (onePlus D.magnitude).inv) ((cosArctan D).along x) :=
    atMost_along (F := constant D (onePlus D.magnitude).inv) (fun p hp n =>
      FiniteRatio.le_trans (FiniteRatio.inv_le_inv_of_pos (onePlus_pos p)
        (onePlus_le (RatioInterval.abs_le_magnitude (RatioInterval.mem_iff.mpr (Or.inl hp)))))
        ((point_relations hp).right.right n)) cx.ordered hx
  lifted.trans (convergent_const _).nested ((cosArctan D).convergent_along cx hx)
    ((cos F).nested_along cy.ordered cy.nested hy)
    (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm (transfer (F := F) e).right))

/-- `cos(arctan x) > 0` for every convergent sequence `x` inside `D`. -/
theorem cos_arctan_pos (cx : Convergent x) (hx : ∀ n, Inside (x n) D) (cy : Convergent y)
    (hy : ∀ n, Inside (y n) F) (e : RatioInterval.Sequence.Overlap ((arctan D).along x) y) :
    Precedes (const zero) ((cos F).along y) :=
  RatioInterval.Sequence.precedes_of_gap_of_convergent (convergent_const zero)
    ((cos F).convergent_along cy hy)
    (FiniteRatio.inv_pos_iff.mpr (onePlus_pos D.magnitude)) (fun n =>
      FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (rationalRingLaws.zero_add _))
        (cos_arctan_ge cx hx cy hy e n))

/-- `cos(arctan x) = 1 / √(1 + x²)`: if `z (1 + x²) = 1`, the cosine of `arctan x` is the square
root of `z`. -/
theorem cos_arctan (cx : Convergent x) (hx : ∀ n, Inside (x n) D) (cy : Convergent y)
    (hy : ∀ n, Inside (y n) F) (e : RatioInterval.Sequence.Overlap ((arctan D).along x) y)
    {z : Nat → RatioInterval} (cz : Convergent z) (hE : Le zero E.lower)
    (hz : ∀ n, Inside (z n) E) (h : RatioInterval.Sequence.Overlap (RatioInterval.Sequence.mul z
      (RatioInterval.Sequence.add (const one) (RatioInterval.Sequence.mul x x))) (const one)) :
    RatioInterval.Sequence.Overlap ((cos F).along y) ((SquareRoot.sqrt E hE).along z) :=
  let c : ConvergentSequence := ⟨(cos F).along y, (cos F).convergent_along cy hy⟩
  let Z : ConvergentSequence := ⟨z, cz⟩
  let X : ConvergentSequence := ⟨x, cx⟩
  have value : convergentRing.eqv (convergentRing.mul c c) Z :=
    proveOf₂ convergentRingLaws (.cons c (.cons Z (.cons X (.nil convergentRing))))
      (e0.mul e0) e1 (e0.mul e0).neg (e1.mul (.add .one (e2.mul e2))) .one
      e1 ((e0.mul e0).mul (.add .one (e2.mul e2))) .one h (cos_arctan_mul_self cx hx cy hy e) rfl
  (SquareRoot.overlap_sqrt_iff hE cz hz c.property).mpr (And.intro value (fun n =>
    FiniteRatio.le_trans (FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr
      (onePlus_pos D.magnitude))) (cos_arctan_ge cx hx cy hy e n)))

end Sequences

end Omega.Arctangent
