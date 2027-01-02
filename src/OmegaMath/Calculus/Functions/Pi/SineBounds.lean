/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Bounds
public import OmegaMath.Calculus.Functions.IntervalArguments

/-!
Omega original.

Bounds of sine and cosine by polynomials: `cos x ≤ 1`, and for rational `x ≥ 0` the inequalities
`x - x³/6 ≤ sin x ≤ x` and `1 - x²/2 ≤ cos x`. Each one follows from the one before by comparing
derivatives. For `0 ≤ x ≤ 2` they give `x / 3 ≤ sin x`.
-/

noncomputable section

@[expose] public section

namespace Omega.PowerSeries

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws)
open RatioInterval.Sequence (const Convergent convergent_const AtMost left_inside right_inside)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity powers hasValue_powers primitive_powers)
open Arithmetic.Machin (natural)
open Arctangent (atMost_of_derivative)

variable {D : RatioInterval}

/-- `cos x ≤ 1` for every convergent sequence `x` inside the domain. -/
theorem cos_atMost_one {x : Nat → RatioInterval} (cx : Convergent x) (hx : ∀ n, Inside (x n) D) :
    AtMost ((cos D).along x) (const one) :=
  let c : ConvergentSequence := ⟨(cos D).along x, (cos D).convergent_along cx hx⟩
  let s : ConvergentSequence := ⟨(sin D).along x, (sin D).convergent_along cx hx⟩
  have circle : convergentRing.eqv convergentRing.one (convergentRing.add (convergentRing.mul c c)
      (convergentRing.mul s s)) := fun n =>
    cos_sin_square_of_overlap (cx.ordered n) (cx.ordered n) (hx n) (hx n)
      ((RatioInterval.overlap_self_iff _).mpr (cx.ordered n)) n
  have square : convergentRing.eqv (convergentRing.mul c c) (convergentRing.add
      convergentRing.one (convergentRing.neg (convergentRing.mul s s))) :=
    proveOf convergentRingLaws (.cons c (.cons s (.nil convergentRing)))
      (e0.mul e0) (Expr.one.add (e1.mul e1).neg) Expr.one.neg .one
      ((e0.mul e0).add (e1.mul e1)) circle rfl
  have nonneg : AtMost (const zero) (RatioInterval.Sequence.mul s.val s.val) :=
    RatioInterval.Sequence.square_nonneg s.val
  have small : AtMost (convergentRing.add convergentRing.one
      (convergentRing.neg (convergentRing.mul s s))).val (const one) :=
    ((AtMost.refl (convergent_const one).ordered).add nonneg.neg).trans
      (convergentRing.add convergentRing.one (convergentRing.neg (convergentRing.mul s s))
        ).property.nested ((convergent_const one).add (convergent_const zero).neg)
      (convergent_const one).nested
      (AtMost.of_overlap (RatioInterval.Sequence.overlap_const (FiniteRatio.sub_zero one)))
  RatioInterval.Sequence.le_one_of_square c.property.ordered
    ((AtMost.of_overlap square).trans (convergentRing.mul c c).property.nested
      (convergentRing.add convergentRing.one (convergentRing.neg (convergentRing.mul s s))).property
      (convergent_const one).nested small)

/-! ### The quadratic and the cubic polynomial -/

/-- The number `1 / 2`. -/
def halfCoefficient : FiniteRatio := (natural Nat.zero.succ.succ).inv

/-- The number `1 / 6`. -/
def sixthCoefficient : FiniteRatio := (natural Nat.zero.succ.succ.succ.succ.succ.succ).inv

private theorem natural_inv (n : Nat) :
    Equivalent ((natural n.succ).mul (natural n.succ).inv) one :=
  FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero n)))

private theorem sixth_three : Equivalent (sixthCoefficient.mul (natural Nat.zero.succ.succ.succ))
    halfCoefficient :=
  let a := natural Nat.zero.succ.succ
  let b := natural Nat.zero.succ.succ.succ
  let c := natural Nat.zero.succ.succ.succ.succ.succ.succ
  have product : Equivalent c (a.mul b) :=
    Arithmetic.Machin.natural_mul Nat.zero.succ.succ Nat.zero.succ.succ.succ
  have uc : Equivalent (c.mul c.inv) one := natural_inv _
  have ua : Equivalent (a.mul a.inv) one := natural_inv _
  have step : Equivalent ((a.mul b).mul c.inv) one :=
    equivalent_trans (FiniteRatio.mul_congr (equivalent_symm product) (equivalent_refl _)) uc
  proveOf₂ rationalRingLaws
    (.cons a (.cons b (.cons c.inv (.cons a.inv (.nil rationalRing)))))
    (e2.mul e1) e3 e3 ((e0.mul e1).mul e2) .one (e1.mul e2).neg (e0.mul e3) .one step ua rfl

/-- The function `1 - x² / 2`. -/
def quadratic (D : RatioInterval) : StreamExtension D :=
  (constant D one).add ((powers D Nat.zero.succ.succ).smul halfCoefficient).neg

/-- The function `x - x³ / 6`. -/
def cubic (D : RatioInterval) : StreamExtension D :=
  (identity D).add ((powers D Nat.zero.succ.succ.succ).smul sixthCoefficient).neg

/-- The value of `1 - x² / 2` at a rational number. -/
theorem hasValue_quadratic (x : FiniteRatio) : (quadratic D).HasValue x
    (one.sub (halfCoefficient.mul (x.pow Nat.zero.succ.succ))) :=
  (StreamExtension.hasValue_constant one x).add
    ((hasValue_powers x Nat.zero.succ.succ).smul halfCoefficient).neg

/-- The value of `x - x³ / 6` at a rational number. -/
theorem hasValue_cubic (x : FiniteRatio) : (cubic D).HasValue x
    (x.sub (sixthCoefficient.mul (x.pow Nat.zero.succ.succ.succ))) :=
  (StreamExtension.hasValue_identity x).add
    ((hasValue_powers x Nat.zero.succ.succ.succ).smul sixthCoefficient).neg

/-- The derivative of `1 - x² / 2` is `-x`. -/
theorem primitive_quadratic (D : RatioInterval) :
    (identity D).neg.Primitive (quadratic D).value D :=
  have i := inside_refl D
  let two := Nat.zero.succ.succ
  have raw : ((constant D zero).add (((powers D Nat.zero.succ).smul (natural two)).smul
      halfCoefficient).neg).Primitive (quadratic D).value D :=
    StreamExtension.Primitive.add i (StreamExtension.primitive_constant D one)
      ((primitive_powers (D := D) Nat.zero.succ).smul halfCoefficient
        (fun _ ht => (powers D two).ordered_value ht)).neg
  raw.of_hasValue i i (fun _ ht => (quadratic D).convergent_value ht)
    (fun t _ => (StreamExtension.hasValue_constant zero t).add
      (((hasValue_powers t Nat.zero.succ).smul (natural two)).smul halfCoefficient).neg)
    (fun t _ => (StreamExtension.hasValue_identity t).neg)
    (fun t _ => proveOf rationalRingLaws
      (.cons t (.cons (natural two) (.cons halfCoefficient (.nil rationalRing))))
      (Expr.zero.add (e2.mul (e1.mul (Expr.one.mul e0))).neg) e0.neg e0.neg (e1.mul e2) .one
      (natural_inv _) rfl)

/-- The derivative of `x - x³ / 6` is `1 - x² / 2`. -/
theorem primitive_cubic (D : RatioInterval) : (quadratic D).Primitive (cubic D).value D :=
  have i := inside_refl D
  let two := Nat.zero.succ.succ
  have raw : ((constant D one).add (((powers D two).smul (natural two.succ)).smul
      sixthCoefficient).neg).Primitive (cubic D).value D :=
    StreamExtension.Primitive.add i (StreamExtension.primitive_identity D)
      ((primitive_powers (D := D) two).smul sixthCoefficient
        (fun _ ht => (powers D two.succ).ordered_value ht)).neg
  raw.of_hasValue i i (fun _ ht => (cubic D).convergent_value ht)
    (fun t _ => (StreamExtension.hasValue_constant one t).add
      (((hasValue_powers t two).smul (natural two.succ)).smul sixthCoefficient).neg)
    (fun t _ => hasValue_quadratic t)
    (fun t _ => proveOf rationalRingLaws
      (.cons (t.pow two) (.cons (natural two.succ) (.cons sixthCoefficient
        (.cons halfCoefficient (.nil rationalRing)))))
      (Expr.one.sub (e2.mul (e1.mul e0))) (Expr.one.sub (e3.mul e0)) e0.neg (e2.mul e1) e3
      sixth_three rfl)

/-! ### Bounds at nonnegative rational numbers -/

private theorem atMost_of_value {F G : StreamExtension D} {x a b : FiniteRatio}
    (h : F.HasValue x a) (k : G.HasValue x b) (l : Le a b) : AtMost (F.value x) (G.value x) :=
  fun n => FiniteRatio.le_trans (h n).left (FiniteRatio.le_trans l (k n).right)

private theorem value_of_mem {F : StreamExtension D} {x a : FiniteRatio} (hx : Inside (point x) D)
    (h : ∀ n, Mem a (F.value x n)) : F.HasValue x a := fun n =>
  RatioInterval.overlap_symm (RatioInterval.overlap_of_inside (RatioInterval.ordered_point a)
    (inside_refl _) ((RatioInterval.mem_iff_of_ordered (F.ordered_value hx n)).mp (h n)))

private theorem from_derivative {x : FiniteRatio} {f F g G : StreamExtension ⟨zero, x⟩}
    (h : f.Primitive F.value ⟨zero, x⟩) (k : g.Primitive G.value ⟨zero, x⟩)
    (b : ∀ u, Inside (point u) ⟨zero, x⟩ → AtMost (f.value u) (g.value u))
    (start : AtMost (F.value zero) (G.value zero)) (t : FiniteRatio)
    (ht : Inside (point t) ⟨zero, x⟩) : AtMost (F.value t) (G.value t) :=
  have i : Inside ⟨zero, t⟩ ⟨zero, x⟩ := And.intro (FiniteRatio.le_refl zero) ht.right
  atMost_of_derivative ht.left (h.restrict i) (k.restrict i) i i
    (fun u hu => b u (inside_trans hu i)) start

/- `sin x ≤ x`, `1 - x² / 2 ≤ cos x` and `x - x³ / 6 ≤ sin x` on `[0, x]`. -/
private theorem bounds_on {x : FiniteRatio} (hx : Le zero x) :
    let K : RatioInterval := ⟨zero, x⟩
    And (∀ t, Inside (point t) K → AtMost ((sin K).value t) ((identity K).value t))
      (And (∀ t, Inside (point t) K → AtMost ((quadratic K).value t) ((cos K).value t))
        (∀ t, Inside (point t) K → AtMost ((cubic K).value t) ((sin K).value t))) :=
  let K : RatioInterval := ⟨zero, x⟩
  have h0 : Inside (point zero) K := left_inside hx
  have s0 : (sin K).HasValue zero zero := value_of_mem h0 (zero_mem_sin_zero h0)
  have c0 : (cos K).HasValue zero one := value_of_mem h0 (one_mem_cos_zero h0)
  have first : ∀ t, Inside (point t) K → AtMost ((sin K).value t) ((identity K).value t) :=
    from_derivative (f := cos K) (g := constant K one) (primitive_sin K K)
      (StreamExtension.primitive_identity K)
      (fun _ hu => cos_atMost_one (convergent_const _) (fun _ => hu))
      (atMost_of_value s0 (StreamExtension.hasValue_identity zero) (FiniteRatio.le_refl zero))
  have second : ∀ t, Inside (point t) K → AtMost ((quadratic K).value t) ((cos K).value t) :=
    from_derivative (f := (identity K).neg) (g := (sin K).neg) (primitive_quadratic K)
      (primitive_cos K K) (fun u hu => (first u hu).neg)
      (atMost_of_value (hasValue_quadratic zero) c0 (FiniteRatio.le_of_equivalent
        (prove rationalRing rationalRingLaws (.cons halfCoefficient (.nil rationalRing))
          (Expr.one.sub (e0.mul ((Expr.one.mul .zero).mul .zero))) .one rfl)))
  And.intro first (And.intro second
    (from_derivative (f := quadratic K) (g := cos K) (primitive_cubic K) (primitive_sin K K) second
      (atMost_of_value (hasValue_cubic zero) s0 (FiniteRatio.le_of_equivalent
        (prove rationalRing rationalRingLaws (.cons sixthCoefficient (.nil rationalRing))
          (Expr.zero.sub (e0.mul (((Expr.one.mul .zero).mul .zero).mul .zero))) .zero rfl)))))

/-- For a rational number `x ≥ 0` the sine is at most `x`. -/
theorem sin_le {x : FiniteRatio} (hx : Le zero x) (h : Inside (point x) D) :
    AtMost ((sin D).value x) (const x) :=
  have i := right_inside hx
  have b := (bounds_on hx).left x i
  have c := (sin ⟨zero, x⟩).convergent_value i
  ((AtMost.of_overlap (fun n => overlap_sin D ⟨zero, x⟩
    ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x)) n)).trans
    ((sin D).nested_value h) c (convergent_const x).nested b)

/-- For a rational number `x ≥ 0` the cosine is at least `1 - x² / 2`. -/
theorem cos_ge {x : FiniteRatio} (hx : Le zero x) (h : Inside (point x) D) :
    AtMost (const (one.sub (halfCoefficient.mul (x.pow Nat.zero.succ.succ))))
      ((cos D).value x) :=
  have i := right_inside hx
  have b := (bounds_on hx).right.left x i
  have c := (cos ⟨zero, x⟩).convergent_value i
  (((AtMost.of_overlap (RatioInterval.Sequence.overlap_symm (hasValue_quadratic x))).trans
    (convergent_const _).nested ((quadratic ⟨zero, x⟩).convergent_value i) c.nested b).trans
      (convergent_const _).nested c ((cos D).nested_value h)
      (AtMost.of_overlap (fun n => overlap_cos ⟨zero, x⟩ D
        ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x)) n)))

/-- For a rational number `x ≥ 0` the sine is at least `x - x³ / 6`. -/
theorem sin_ge {x : FiniteRatio} (hx : Le zero x) (h : Inside (point x) D) :
    AtMost (const (x.sub (sixthCoefficient.mul (x.pow Nat.zero.succ.succ.succ))))
      ((sin D).value x) :=
  have i := right_inside hx
  have b := (bounds_on hx).right.right x i
  have c := (sin ⟨zero, x⟩).convergent_value i
  (((AtMost.of_overlap (RatioInterval.Sequence.overlap_symm (hasValue_cubic x))).trans
    (convergent_const _).nested ((cubic ⟨zero, x⟩).convergent_value i) c.nested b).trans
      (convergent_const _).nested c ((sin D).nested_value h)
      (AtMost.of_overlap (fun n => overlap_sin ⟨zero, x⟩ D
        ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x)) n)))

/-- The number `1 / 3`. -/
def thirdCoefficient : FiniteRatio := (natural Nat.zero.succ.succ.succ).inv

private theorem two_sixth : Equivalent thirdCoefficient
    ((natural Nat.zero.succ.succ).mul sixthCoefficient) :=
  let a := natural Nat.zero.succ.succ
  let b := natural Nat.zero.succ.succ.succ
  have ua : Equivalent (a.mul halfCoefficient) one := natural_inv _
  have ub : Equivalent (b.mul thirdCoefficient) one := natural_inv _
  have step : Equivalent ((a.mul sixthCoefficient).mul b) one :=
    proveOf₂ rationalRingLaws
      (.cons a (.cons b (.cons sixthCoefficient (.cons halfCoefficient (.nil rationalRing)))))
      ((e0.mul e2).mul e1) .one e0 (e2.mul e1) e3 .one (e0.mul e3) .one sixth_three ua rfl
  proveOf₂ rationalRingLaws
    (.cons a (.cons b (.cons sixthCoefficient (.cons thirdCoefficient (.nil rationalRing)))))
    e3 (e0.mul e2) (e0.mul e2) (e1.mul e3) .one e3.neg ((e0.mul e2).mul e1) .one ub step rfl

/-- For a rational number `x` between `0` and `2` the sine is at least `x / 3`. -/
theorem sin_ge_third {x : FiniteRatio} (hx : Le zero x)
    (h2 : Le x (natural Nat.zero.succ.succ)) (h : Inside (point x) D) :
    AtMost (const (thirdCoefficient.mul x)) ((sin D).value x) :=
  let two := natural Nat.zero.succ.succ
  let six := natural Nat.zero.succ.succ.succ.succ.succ.succ
  have s6 : Lt zero sixthCoefficient := FiniteRatio.inv_pos_iff.mpr
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _))
  have square : Le (x.mul x) (two.mul two) := FiniteRatio.mul_le_mul h2 h2 hx
    (FiniteRatio.le_trans hx h2)
  have unit : Equivalent (six.mul sixthCoefficient) one := natural_inv _
  have sum : Equivalent six (two.add (two.mul two)) :=
    IntRatio.Equivalent.symm (IntRatio.value_add_same (Int.ofNat Nat.zero.succ.succ)
      (Int.ofNat Nat.zero.succ.succ.succ.succ) Nat.zero.succ)
  have gap : Le zero ((sixthCoefficient.mul x).mul ((two.mul two).sub (x.mul x))) :=
    FiniteRatio.mul_nonneg (FiniteRatio.mul_nonneg (FiniteRatio.le_of_lt s6) hx)
      (FiniteRatio.sub_nonneg_iff.mpr square)
  have same : Equivalent ((x.sub (sixthCoefficient.mul (x.pow Nat.zero.succ.succ.succ))).sub
      (two.mul (sixthCoefficient.mul x)))
      ((sixthCoefficient.mul x).mul ((two.mul two).sub (x.mul x))) :=
    proveOf₂ rationalRingLaws
      (.cons x (.cons two (.cons sixthCoefficient (.cons six (.nil rationalRing)))))
      ((e0.sub (e2.mul (((Expr.one.mul e0).mul e0).mul e0))).sub (e1.mul (e2.mul e0)))
      ((e2.mul e0).mul ((e1.mul e1).sub (e0.mul e0)))
      e0.neg (e3.mul e2) .one (e0.mul e2) e3 (e1.add (e1.mul e1)) unit sum rfl
  have rate : Equivalent (two.mul (sixthCoefficient.mul x)) (thirdCoefficient.mul x) :=
    equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc _ _ _))
      (FiniteRatio.mul_congr (equivalent_symm two_sixth) (equivalent_refl x))
  (RatioInterval.Sequence.atMost_const_iff.mpr (FiniteRatio.le_congr rate (equivalent_refl _)
    (FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm same) gap)))).trans
    (convergent_const _).nested (convergent_const _) ((sin D).nested_value h) (sin_ge hx h)

end Omega.PowerSeries
