/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.Machin.Enclosure
public import OmegaMath.Calculus.Functions.Arctangent.Order

/-!
Omega original.

Bounds of the arctangent by the alternating sums `x - x³/3 + x⁵/5 - ...`. For every rational `x`
and every `M` the number `arctan x` lies between the sums of `M` and of `M + 1` terms. No bound for
the size of `x` is needed. The case `M = 1` is `x - x³/3 ≤ arctan x ≤ x` for `x ≥ 0` and
`x ≤ arctan x ≤ x - x³/3` for `x ≤ 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside point inside_trans inside_refl)
open Arithmetic.Machin (natural sign partialSum oddNumber oddTerm)

variable {D K : RatioInterval}

/-! ### Powers and alternating sums as functions -/

/-- The function `x ↦ x ^ n`. -/
def powers (D : RatioInterval) (n : Nat) : StreamExtension D :=
  Nat.rec (constant D one) (fun _ F => F.mul (identity D)) n

/-- The value of `x ↦ x ^ n` at a rational number `x` is `x ^ n`. -/
theorem hasValue_powers (x : FiniteRatio) (n : Nat) : (powers D n).HasValue x (x.pow n) :=
  Nat.rec (motive := fun n => (powers D n).HasValue x (x.pow n)) (hasValue_constant one x)
    (fun _ h => h.mul (hasValue_identity x)) n

/-- The next natural number as a ratio. -/
theorem natural_succ (n : Nat) : Equivalent (natural n.succ) ((natural n).add one) :=
  IntRatio.Equivalent.symm
    (IntRatio.value_add_same (Int.ofNat n) (Int.ofNat Nat.zero.succ) Nat.zero.succ)

private theorem power_step (x p c d : FiniteRatio) (h : Equivalent d (c.add one)) :
    Equivalent (((c.mul p).mul x).add ((p.mul x).mul one)) (d.mul (p.mul x)) :=
  equivalent_trans (prove rationalRing rationalRingLaws
      (.cons x (.cons p (.cons c (Variables.nil rationalRing))))
      (((e2.mul e1).mul e0).add ((e1.mul e0).mul .one)) ((e2.add .one).mul (e1.mul e0)) rfl)
    (FiniteRatio.mul_congr (equivalent_symm h) (equivalent_refl _))

/-- The derivative of `x ↦ x ^ (n + 1)` is `x ↦ (n + 1) x ^ n`. -/
theorem primitive_powers (n : Nat) :
    ((powers D n).smul (natural n.succ)).Primitive (powers D n.succ).value D :=
  have i := inside_refl D
  Nat.rec (motive := fun n =>
      ((powers D n).smul (natural n.succ)).Primitive (powers D n.succ).value D)
    (Primitive.of_hasValue
      (Primitive.mul i (primitive_constant D one) (primitive_identity D)) i i
      (fun _ hx => (powers D Nat.zero.succ).convergent_value hx)
      (fun x _ => ((hasValue_constant zero x).mul (hasValue_identity x)).add
        ((hasValue_constant one x).mul (hasValue_constant one x)))
      (fun x _ => (hasValue_powers x Nat.zero).smul (natural Nat.zero.succ))
      (fun x _ => prove rationalRing rationalRingLaws (.cons x (Variables.nil rationalRing))
        ((Polynomial.Expr.zero.mul e0).add (.mul .one .one)) (.mul .one .one) rfl))
    (fun n ih => Primitive.of_hasValue (Primitive.mul i ih (primitive_identity D)) i i
      (fun _ hx => (powers D n.succ.succ).convergent_value hx)
      (fun x _ => (((hasValue_powers x n).smul (natural n.succ)).mul (hasValue_identity x)).add
        ((hasValue_powers x n.succ).mul (hasValue_constant one x)))
      (fun x _ => (hasValue_powers x n.succ).smul (natural n.succ.succ))
      (fun x _ => power_step x (x.pow n) (natural n.succ) (natural n.succ.succ)
        (natural_succ n.succ))) n

/-- The alternating sum `x - x³/3 + x⁵/5 - ...` of the first `M` terms as a function. -/
def oddSum (D : RatioInterval) (M : Nat) : StreamExtension D :=
  Nat.rec (constant D zero) (fun k F => F.add
    (((powers D (oddNumber k)).smul (natural (oddNumber k)).inv).smul (sign k))) M

/-- The alternating sum `1 - x² + x⁴ - ...` of the first `M` terms as a function. -/
def evenSum (D : RatioInterval) (M : Nat) : StreamExtension D :=
  Nat.rec (constant D zero) (fun k F => F.add ((powers D (k.add k)).smul (sign k))) M

/-- The values of the first alternating sum. -/
theorem hasValue_oddSum (x : FiniteRatio) (M : Nat) :
    (oddSum D M).HasValue x (partialSum (oddTerm x) M) :=
  Nat.rec (motive := fun M => (oddSum D M).HasValue x (partialSum (oddTerm x) M))
    (hasValue_constant zero x)
    (fun k h => h.add ((((hasValue_powers x (oddNumber k)).smul (natural (oddNumber k)).inv).congr
      (rationalRingLaws.mul_comm _ _)).smul (sign k))) M

/-- The values of the second alternating sum. -/
theorem hasValue_evenSum (x : FiniteRatio) (M : Nat) :
    (evenSum D M).HasValue x (partialSum (fun k => x.pow (k.add k)) M) :=
  Nat.rec (motive := fun M => (evenSum D M).HasValue x (partialSum (fun k => x.pow (k.add k)) M))
    (hasValue_constant zero x)
    (fun k h => h.add ((hasValue_powers x (k.add k)).smul (sign k))) M

private theorem cancel_odd (k : Nat) (p : FiniteRatio) :
    Equivalent ((natural (oddNumber k)).inv.mul ((natural (oddNumber k)).mul p)) p :=
  equivalent_trans (equivalent_symm (rationalRingLaws.mul_assoc _ _ _))
    (equivalent_trans (FiniteRatio.mul_congr (equivalent_trans (rationalRingLaws.mul_comm _ _)
      (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
        (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero (k.add k)))))) (equivalent_refl p))
      (FiniteRatio.one_mul p))

/-- The derivative of `x - x³/3 + x⁵/5 - ...` is `1 - x² + x⁴ - ...`, with the same number of
terms. -/
theorem primitive_oddSum (M : Nat) : (evenSum D M).Primitive (oddSum D M).value D :=
  have i := inside_refl D
  Nat.rec (motive := fun M => (evenSum D M).Primitive (oddSum D M).value D)
    (primitive_constant D zero)
    (fun k ih =>
      have term : (powers D (k.add k)).Primitive
          ((powers D (oddNumber k)).smul (natural (oddNumber k)).inv).value D :=
        Primitive.of_hasValue ((primitive_powers (k.add k)).smul (natural (oddNumber k)).inv
            (fun _ hx => (powers D (oddNumber k)).ordered_value hx)) i i
          (fun _ hx => ((powers D (oddNumber k)).smul (natural (oddNumber k)).inv).convergent_value
            hx)
          (fun x _ => ((hasValue_powers x (k.add k)).smul (natural (oddNumber k))).smul
            (natural (oddNumber k)).inv)
          (fun x _ => hasValue_powers x (k.add k)) (fun x _ => cancel_odd k (x.pow (k.add k)))
      Primitive.add i ih (term.smul (sign k) (fun _ hx =>
        ((powers D (oddNumber k)).smul (natural (oddNumber k)).inv).ordered_value hx))) M

end Omega.Integral.StreamExtension

namespace Omega.Arctangent

open Omega.Polynomial (Variables prove proveOf e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (AtMost const convergent_const left_inside right_inside)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity oddSum evenSum hasValue_oddSum hasValue_evenSum)
open Arithmetic.Machin (natural sign partialSum oddNumber oddTerm lowerSum upperSum)

variable {D : RatioInterval} {x : FiniteRatio}

/-! ### The geometric sum -/

private theorem even_power_succ (x : FiniteRatio) (M : Nat) :
    Eq (x.pow (M.succ.add M.succ)) (((x.pow (M.add M)).mul x).mul x) :=
  congrArg (fun n : Nat => x.pow n.succ) (Nat.succ_add M M)

private theorem even_power_nonneg (x : FiniteRatio) (M : Nat) : Le zero (x.pow (M.add M)) :=
  Nat.rec (motive := fun M => Le zero (x.pow (M.add M))) (FiniteRatio.le_of_lt
      FiniteRatio.zero_lt_one)
    (fun M ih => Eq.subst (motive := fun y => Le zero y) (even_power_succ x M).symm
      (FiniteRatio.le_congr (equivalent_refl zero)
        (equivalent_symm (rationalRingLaws.mul_assoc _ _ _))
        (FiniteRatio.mul_nonneg ih (FiniteRatio.square_nonneg x)))) M

private theorem geometric (x : FiniteRatio) (M : Nat) :
    Equivalent ((partialSum (fun k => x.pow (k.add k)) M).mul (onePlus x))
      (one.sub ((sign M).mul (x.pow (M.add M)))) :=
  Nat.rec (motive := fun M => Equivalent ((partialSum (fun k => x.pow (k.add k)) M).mul
      (onePlus x)) (one.sub ((sign M).mul (x.pow (M.add M)))))
    (prove rationalRing rationalRingLaws (.cons x (Variables.nil rationalRing))
      (Polynomial.Expr.mul .zero (.add .one (.mul e0 e0))) (.sub .one (.mul .one .one)) rfl)
    (fun M ih =>
      let S := partialSum (fun k => x.pow (k.add k)) M
      let p := x.pow (M.add M)
      let s := sign M
      have step : Equivalent ((S.add (s.mul p)).mul (onePlus x))
          (one.sub (s.neg.mul ((p.mul x).mul x))) :=
        proveOf rationalRingLaws (.cons x (.cons S (.cons p (.cons s (.nil rationalRing)))))
          ((e1.add (e3.mul e2)).mul (.add .one (.mul e0 e0)))
          (.sub .one (e3.neg.mul ((e2.mul e0).mul e0))) .one
          (e1.mul (.add .one (.mul e0 e0))) (.sub .one (e3.mul e2)) ih rfl
      Eq.subst (motive := fun y => Equivalent ((S.add (s.mul p)).mul (onePlus x))
        (one.sub (s.neg.mul y))) (even_power_succ x M).symm step) M

/-! ### Sums of an even and of an odd number of terms -/

private theorem parity (M : Nat) :
    Or (Equivalent (sign M) one) (Equivalent (sign M) one.neg) :=
  Nat.rec (motive := fun M => Or (Equivalent (sign M) one) (Equivalent (sign M) one.neg))
    (Or.inl (equivalent_refl one))
    (fun _ ih => ih.elim (fun h => Or.inr (FiniteRatio.neg_congr h))
      (fun h => Or.inl (equivalent_trans (FiniteRatio.neg_congr h) (FiniteRatio.neg_neg one)))) M

private theorem opposite {M : Nat} (h : Equivalent (sign M) one.neg) :
    Equivalent (sign M.succ) one :=
  equivalent_trans (FiniteRatio.neg_congr h) (FiniteRatio.neg_neg one)

private theorem mul_inv_right {a : FiniteRatio} (ha : Lt zero a) (s : FiniteRatio) :
    Equivalent ((s.mul a).mul a.inv) s :=
  equivalent_trans (rationalRingLaws.mul_assoc s a a.inv)
    (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl s)
      (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos ha)))
      (rationalRingLaws.mul_one s))

private theorem slope_ge {M : Nat} (h : Equivalent (sign M) one) (x : FiniteRatio) :
    Le (partialSum (fun k => x.pow (k.add k)) M) (onePlus x).inv :=
  have small : Le ((partialSum (fun k => x.pow (k.add k)) M).mul (onePlus x)) one :=
    FiniteRatio.le_congr (equivalent_symm (equivalent_trans (geometric x M)
        (rationalRingLaws.sub_congr (equivalent_refl one) (equivalent_trans
          (FiniteRatio.mul_congr h (equivalent_refl _)) (FiniteRatio.one_mul _)))))
      (FiniteRatio.sub_zero one) (FiniteRatio.add_le_add_left
        (FiniteRatio.neg_le_neg (even_power_nonneg x M)) one)
  FiniteRatio.le_congr (mul_inv_right (onePlus_pos x) _) (FiniteRatio.one_mul _)
    (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt
      (FiniteRatio.inv_pos_iff.mpr (onePlus_pos x))) small)

private theorem slope_le {M : Nat} (h : Equivalent (sign M) one.neg) (x : FiniteRatio) :
    Le (onePlus x).inv (partialSum (fun k => x.pow (k.add k)) M) :=
  have large : Le one ((partialSum (fun k => x.pow (k.add k)) M).mul (onePlus x)) :=
    FiniteRatio.le_congr (rationalRingLaws.add_zero one) (equivalent_symm
        (equivalent_trans (geometric x M) (FiniteRatio.add_congr (equivalent_refl one)
          (equivalent_trans (FiniteRatio.neg_congr (equivalent_trans
            (FiniteRatio.mul_congr h (equivalent_refl _)) (equivalent_trans
              (FiniteRatio.neg_mul one _) (FiniteRatio.neg_congr (FiniteRatio.one_mul _)))))
            (FiniteRatio.neg_neg _)))))
      (FiniteRatio.add_le_add_left (even_power_nonneg x M) one)
  FiniteRatio.le_congr (FiniteRatio.one_mul _) (mul_inv_right (onePlus_pos x) _)
    (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt
      (FiniteRatio.inv_pos_iff.mpr (onePlus_pos x))) large)

private theorem oddTerm_zero (k : Nat) : Equivalent (oddTerm zero k) zero :=
  prove rationalRing rationalRingLaws (.cons (zero.pow (k.add k))
      (.cons (natural (oddNumber k)).inv (Variables.nil rationalRing)))
    ((e0.mul .zero).mul e1) .zero rfl

private theorem partialSum_zero (M : Nat) : Equivalent (partialSum (oddTerm zero) M) zero :=
  Nat.rec (motive := fun M => Equivalent (partialSum (oddTerm zero) M) zero)
    (equivalent_refl zero)
    (fun k ih => equivalent_trans (FiniteRatio.add_congr ih (equivalent_trans
        (FiniteRatio.mul_congr (equivalent_refl (sign k)) (oddTerm_zero k))
        (rationalRingLaws.mul_zero (sign k)))) (rationalRingLaws.add_zero zero)) M

private theorem sum_le {M : Nat} (h : Equivalent (sign M) one) (hx : Le zero x)
    (i : Inside (point x) D) :
    AtMost (const (partialSum (oddTerm x) M)) ((arctan D).value x) :=
  let K : RatioInterval := ⟨zero, x⟩
  have iK := inside_refl K
  have hs := right_inside hx
  have near := atMost_of_derivative hx (StreamExtension.primitive_oddSum (D := K) M)
    (primitive_arctan K) iK iK
    (fun u hu n => FiniteRatio.le_trans (hasValue_evenSum (D := K) u M n).left
      (FiniteRatio.le_trans (slope_ge h u) (hasValue_slope hu n).right))
    (fun n => FiniteRatio.le_trans (hasValue_oddSum (D := K) zero M n).left
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (partialSum_zero M))
        (hasValue_arctan_zero (D := K) n).right))
  ((AtMost.of_overlap (RatioInterval.Sequence.overlap_symm (hasValue_oddSum (D := K) x M))).trans
    (convergent_const _).nested ((oddSum K M).convergent_value hs) ((arctan K).nested_value hs)
    near).trans (convergent_const _).nested ((arctan K).convergent_value hs)
    ((arctan D).nested_value i) (AtMost.of_overlap (overlap_arctan_value hs i))

private theorem le_sum {M : Nat} (h : Equivalent (sign M) one.neg) (hx : Le zero x)
    (i : Inside (point x) D) :
    AtMost ((arctan D).value x) (const (partialSum (oddTerm x) M)) :=
  let K : RatioInterval := ⟨zero, x⟩
  have iK := inside_refl K
  have hs := right_inside hx
  have near := atMost_of_derivative hx (primitive_arctan K)
    (StreamExtension.primitive_oddSum (D := K) M) iK iK
    (fun u hu n => FiniteRatio.le_trans (hasValue_slope hu n).left
      (FiniteRatio.le_trans (slope_le h u) (hasValue_evenSum (D := K) u M n).right))
    (fun n => FiniteRatio.le_trans (hasValue_arctan_zero (D := K) n).left
      (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (partialSum_zero M))
        (hasValue_oddSum (D := K) zero M n).right))
  ((AtMost.of_overlap (overlap_arctan_value i hs)).trans ((arctan D).nested_value i)
    ((arctan K).convergent_value hs) ((oddSum K M).nested_value hs) near).trans
    ((arctan D).nested_value i) ((oddSum K M).convergent_value hs) (convergent_const _).nested
    (AtMost.of_overlap (hasValue_oddSum (D := K) x M))

/-! ### The bounds -/

private theorem bounds_of_nonneg (hx : Le zero x) (i : Inside (point x) D) (M : Nat) :
    And (AtMost (const (lowerSum (oddTerm x) M)) ((arctan D).value x))
      (AtMost ((arctan D).value x) (const (upperSum (oddTerm x) M))) :=
  (parity M).elim
    (fun h => And.intro
      (fun n => FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) (sum_le h hx i n))
      (fun n => FiniteRatio.le_trans (le_sum (M := M.succ) (FiniteRatio.neg_congr h) hx i n)
        (FiniteRatio.le_max_right _ _)))
    (fun h => And.intro
      (fun n => FiniteRatio.le_trans (FiniteRatio.min_le_right _ _) (sum_le (opposite h) hx i n))
      (fun n => FiniteRatio.le_trans (le_sum h hx i n) (FiniteRatio.le_max_left _ _)))

private theorem even_power_neg (x : FiniteRatio) (k : Nat) :
    Equivalent (x.neg.pow (k.add k)) (x.pow (k.add k)) :=
  Nat.rec (motive := fun k => Equivalent (x.neg.pow (k.add k)) (x.pow (k.add k)))
    (equivalent_refl one)
    (fun k ih => Eq.subst (motive := fun y => Equivalent y (x.pow (k.succ.add k.succ)))
      (even_power_succ x.neg k).symm (Eq.subst
        (motive := fun y => Equivalent (((x.neg.pow (k.add k)).mul x.neg).mul x.neg) y)
        (even_power_succ x k).symm
        (equivalent_trans (FiniteRatio.mul_congr
            (FiniteRatio.mul_congr ih (equivalent_refl x.neg)) (equivalent_refl x.neg))
          (prove rationalRing rationalRingLaws
            (.cons (x.pow (k.add k)) (.cons x (Variables.nil rationalRing)))
            ((e0.mul e1.neg).mul e1.neg) ((e0.mul e1).mul e1) rfl)))) k

private theorem oddTerm_neg (x : FiniteRatio) (k : Nat) :
    Equivalent (oddTerm x.neg k) (oddTerm x k).neg :=
  let c := (natural (oddNumber k)).inv
  equivalent_trans (FiniteRatio.mul_congr
      (FiniteRatio.mul_congr (even_power_neg x k) (equivalent_refl x.neg)) (equivalent_refl c))
    (prove rationalRing rationalRingLaws
      (.cons (x.pow (k.add k)) (.cons x (.cons c (Variables.nil rationalRing))))
      ((e0.mul e1.neg).mul e2) ((e0.mul e1).mul e2).neg rfl)

/-- The alternating sums change the sign together with `x`. -/
theorem partialSum_oddTerm_neg (x : FiniteRatio) (M : Nat) :
    Equivalent (partialSum (oddTerm x.neg) M) (partialSum (oddTerm x) M).neg :=
  Nat.rec (motive := fun M =>
      Equivalent (partialSum (oddTerm x.neg) M) (partialSum (oddTerm x) M).neg)
    (equivalent_symm rationalRingLaws.neg_zero)
    (fun k ih => equivalent_trans (FiniteRatio.add_congr ih
        (FiniteRatio.mul_congr (equivalent_refl (sign k)) (oddTerm_neg x k)))
      (prove rationalRing rationalRingLaws (.cons (partialSum (oddTerm x) k)
          (.cons (sign k) (.cons (oddTerm x k) (Variables.nil rationalRing))))
        (e0.neg.add (e1.mul e2.neg)) (e0.add (e1.mul e2)).neg rfl)) M

private theorem reflect {x a b : FiniteRatio} (i : Inside (point x) D)
    (h : AtMost (const b.neg) ((arctan (point x.neg)).value x.neg))
    (g : AtMost ((arctan (point x.neg)).value x.neg) (const a.neg)) :
    And (AtMost (const a) ((arctan D).value x)) (AtMost ((arctan D).value x) (const b)) :=
  have j := inside_refl (point x.neg)
  have back : RatioInterval.Same (point x) (point x.neg).neg :=
    And.intro (equivalent_symm (FiniteRatio.neg_neg x)) (equivalent_symm (FiniteRatio.neg_neg x))
  have turn : RatioInterval.Sequence.Overlap ((arctan D).value x)
      (RatioInterval.Sequence.neg ((arctan (point x.neg)).value x.neg)) := fun n =>
    overlap_arctan_neg D (point x.neg) (RatioInterval.ordered_point x)
      (RatioInterval.ordered_point x.neg) i j
      (RatioInterval.overlap_congr (RatioInterval.same_refl _) back
        ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point x))) n n
  have cv := ((arctan (point x.neg)).convergent_value j).neg
  have both := RatioInterval.Sequence.overlap_iff_atMost.mp turn
  And.intro
    (AtMost.trans (convergent_const _).nested cv ((arctan D).nested_value i)
      (fun n => FiniteRatio.le_congr (FiniteRatio.neg_neg a) (equivalent_refl _) (g.neg n))
      both.right)
    (AtMost.trans ((arctan D).nested_value i) cv (convergent_const _).nested both.left
      (fun n => FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg b) (h.neg n)))

private theorem neg_nonneg (hx : Le x zero) : Le zero x.neg :=
  FiniteRatio.le_congr rationalRingLaws.neg_zero (equivalent_refl _) (FiniteRatio.neg_le_neg hx)

/-- For every rational `x` and every `M` the number `arctan x` lies between the alternating sums
`x - x³/3 + x⁵/5 - ...` of `M` and of `M + 1` terms. -/
theorem arctan_bounds (i : Inside (point x) D) (M : Nat) :
    And (AtMost (const (lowerSum (oddTerm x) M)) ((arctan D).value x))
      (AtMost ((arctan D).value x) (const (upperSum (oddTerm x) M))) :=
  (FiniteRatio.le_total zero x).elim (fun hx => bounds_of_nonneg hx i M) (fun hx =>
    have b := bounds_of_nonneg (neg_nonneg hx) (inside_refl (point x.neg)) M
    have low : Equivalent (lowerSum (oddTerm x.neg) M) (upperSum (oddTerm x) M).neg :=
      equivalent_trans (FiniteRatio.min_congr (partialSum_oddTerm_neg x M)
        (partialSum_oddTerm_neg x M.succ)) (equivalent_symm (FiniteRatio.neg_max _ _))
    have high : Equivalent (upperSum (oddTerm x.neg) M) (lowerSum (oddTerm x) M).neg :=
      equivalent_trans (FiniteRatio.max_congr (partialSum_oddTerm_neg x M)
        (partialSum_oddTerm_neg x M.succ)) (equivalent_symm (FiniteRatio.neg_min _ _))
    reflect i (fun n => FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent low) (b.left n))
      (fun n => FiniteRatio.le_trans (b.right n) (FiniteRatio.le_of_equivalent high)))

/-- The value of the arctangent at a rational `x` overlaps at every level the interval between the
alternating sums of `M` and of `M + 1` terms. -/
theorem overlap_arctan_bounds (i : Inside (point x) D) (M n : Nat) :
    Overlap ((arctan D).value x n) ⟨lowerSum (oddTerm x) M, upperSum (oddTerm x) M⟩ :=
  And.intro ((arctan_bounds i M).right n) ((arctan_bounds i M).left n)

/-- `x - x³/3 ≤ arctan x ≤ x` for every rational `x ≥ 0`. -/
theorem arctan_cubic_bounds (hx : Le zero x) (i : Inside (point x) D) :
    And (AtMost (const (x.sub (((x.mul x).mul x).mul (natural (oddNumber Nat.zero.succ)).inv)))
        ((arctan D).value x))
      (AtMost ((arctan D).value x) (const x)) :=
  have first : Equivalent (partialSum (oddTerm x) Nat.zero.succ) x :=
    equivalent_trans (FiniteRatio.add_congr (equivalent_refl zero) (FiniteRatio.mul_congr
        (equivalent_refl one) (FiniteRatio.mul_congr (equivalent_refl (one.mul x))
          FiniteRatio.inv_one)))
      (prove rationalRing rationalRingLaws (.cons x (Variables.nil rationalRing))
        (Polynomial.Expr.zero.add (.mul .one ((Polynomial.Expr.one.mul e0).mul .one))) e0 rfl)
  let c := (natural (oddNumber Nat.zero.succ)).inv
  have second : Equivalent (partialSum (oddTerm x) Nat.zero.succ.succ)
      (x.sub (((x.mul x).mul x).mul c)) :=
    equivalent_trans (FiniteRatio.add_congr first (equivalent_refl _))
      (prove rationalRing rationalRingLaws (.cons x (.cons c (Variables.nil rationalRing)))
        (e0.add (.mul (.neg .one) ((((Polynomial.Expr.one.mul e0).mul e0).mul e0).mul e1)))
        (e0.sub (((e0.mul e0).mul e0).mul e1)) rfl)
  And.intro
    (fun n => FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent second)
      (sum_le (M := Nat.zero.succ.succ) (FiniteRatio.neg_neg one) hx i n))
    (fun n => FiniteRatio.le_trans (le_sum (M := Nat.zero.succ) (equivalent_refl _) hx i n)
      (FiniteRatio.le_of_equivalent first))

/-- `x ≤ arctan x ≤ x - x³/3` for every rational `x ≤ 0`. -/
theorem arctan_cubic_bounds_of_nonpos (hx : Le x zero) (i : Inside (point x) D) :
    And (AtMost (const x) ((arctan D).value x))
      (AtMost ((arctan D).value x)
        (const (x.sub (((x.mul x).mul x).mul (natural (oddNumber Nat.zero.succ)).inv)))) :=
  have b := arctan_cubic_bounds (neg_nonneg hx) (inside_refl (point x.neg))
  let c := (natural (oddNumber Nat.zero.succ)).inv
  have cubic : Equivalent (x.sub (((x.mul x).mul x).mul c)).neg
      (x.neg.sub (((x.neg.mul x.neg).mul x.neg).mul c)) :=
    prove rationalRing rationalRingLaws (.cons x (.cons c (Variables.nil rationalRing)))
      (e0.sub (((e0.mul e0).mul e0).mul e1)).neg
      (e0.neg.sub (((e0.neg.mul e0.neg).mul e0.neg).mul e1)) rfl
  reflect i (fun n => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent cubic) (b.left n)) b.right

end Omega.Arctangent
