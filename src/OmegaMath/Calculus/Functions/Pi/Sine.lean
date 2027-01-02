/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Pi.Periods
public import OmegaMath.Calculus.Functions.Pi.SineBounds

/-!
Omega original.

The signs of sine and cosine between the multiples of `pi / 2`. The sine is positive at every number
strictly between `0` and `pi`: with `u = x / 2` and `v = (pi - x) / 2` the value is `2 sin u sin v`,
and both factors are positive because `sin u ≥ u / 3` for `0 ≤ u ≤ 2`. The cosine is positive
strictly between `-pi / 2` and `pi / 2`.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const overlap_trans_of_convergent)
open RatioInterval.Sequence (AtMost Precedes)
open Integral (StreamExtension)
open Integral.StreamExtension (constant identity natural_succ)
open PowerSeries (sin cos halfCoefficient thirdCoefficient)
open Arctangent (arctan)
open Arithmetic.Machin (natural four)
open Arithmetic.MachinNumerals (two)

variable {D : RatioInterval} {x : Nat → RatioInterval}

/-! ### Rough bounds of `pi` -/

private theorem quarter_bounds : And (AtMost (const (one.sub thirdCoefficient)) quarterElement.val)
    (AtMost quarterElement.val (const one)) :=
  have b := Arctangent.arctan_cubic_bounds FiniteRatio.zero_le_one (inside_refl (point one))
  have same : Equivalent (one.sub thirdCoefficient) (one.sub (((one.mul one).mul one).mul
      thirdCoefficient)) := prove rationalRing rationalRingLaws
    (.cons thirdCoefficient (.nil rationalRing)) (Expr.one.sub e0)
      (Expr.one.sub (((Expr.one.mul .one).mul .one).mul e0)) rfl
  And.intro ((RatioInterval.Sequence.atMost_const_iff.mpr (FiniteRatio.le_of_equivalent same)).trans
    (convergent_const _).nested (convergent_const _) quarterElement.property.nested b.left) b.right

private theorem scaled_bounds {y : Nat → RatioInterval} (cy : Convergent y) {c : FiniteRatio}
    (hc : Le zero c) (e : RatioInterval.Sequence.Overlap y
      (RatioInterval.Sequence.mul (const c) quarterElement.val)) :
    And (AtMost (const (c.mul (one.sub thirdCoefficient))) y) (AtMost y (const c)) :=
  let M := convergentRing.mul (constantSequence c) quarterElement
  have cc (a : FiniteRatio) : Convergent (RatioInterval.Sequence.mul (const c) (const a)) :=
    (convergent_const c).mul (convergent_const a)
  have same (a : FiniteRatio) := RatioInterval.Sequence.overlap_const_mul c a
  And.intro
    (((AtMost.of_overlap (same _)).trans (convergent_const _).nested (cc _) M.property.nested
      (quarter_bounds.left.scale hc)).trans (convergent_const _).nested M.property cy.nested
        (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm e)))
    (((AtMost.of_overlap e).trans cy.nested M.property (cc one).nested
      (quarter_bounds.right.scale hc)).trans cy.nested (cc one) (convergent_const c).nested
        (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm (overlap_trans_of_convergent
          (convergent_const c).nested (convergent_const (c.mul one)) (cc one).nested
          (RatioInterval.Sequence.overlap_const (equivalent_symm (rationalRingLaws.mul_one c)))
          (same one)))))

private theorem numeral_nonneg (n : Nat) : Le zero (natural n.succ) :=
  FiniteRatio.le_of_lt (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero n))

/-- `4 (1 - 1 / 3) ≤ pi ≤ 4`. -/
theorem pi_bounds : And (AtMost (const ((natural four).mul (one.sub thirdCoefficient))) pi)
    (AtMost pi (const (natural four))) :=
  scaled_bounds isDyadic_pi.convergent (numeral_nonneg _) (overlap_pi (inside_refl (point one)))

/-- `2 (1 - 1 / 3) ≤ pi / 2 ≤ 2`. -/
theorem halfPi_bounds : And (AtMost (const ((natural two).mul (one.sub thirdCoefficient))) halfPi)
    (AtMost halfPi (const (natural two))) :=
  scaled_bounds isDyadic_halfPi.convergent (numeral_nonneg _)
    (overlap_halfPi (inside_refl (point one)))

/-- `1 / 3 < 1`. -/
theorem third_lt_one : Lt thirdCoefficient one :=
  let b := natural Nat.zero.succ.succ.succ
  have pb : Lt zero b := Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)
  have one_lt : Lt one b := FiniteRatio.sub_pos_iff.mp (FiniteRatio.lt_congr (equivalent_refl _)
    (proveOf rationalRingLaws (.cons b (.cons (natural two) (.nil rationalRing))) e1
      (e0.sub .one) Expr.one.neg e0 (e1.add .one) (natural_succ two) rfl)
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero Nat.zero.succ)))
  have pt : Lt zero b.inv := FiniteRatio.inv_pos_iff.mpr pb
  FiniteRatio.lt_congr (rationalRingLaws.mul_one b.inv) (equivalent_trans
    (rationalRingLaws.mul_comm _ _) (FiniteRatio.mul_inv_cancel_of_ne
      (FiniteRatio.ne_zero_of_pos pb)))
    (FiniteRatio.mul_lt_mul_of_pos_left pt one_lt)

private theorem positive_of_bound {y : Nat → RatioInterval} (cy : Convergent y) {c : FiniteRatio}
    (hc : Lt zero c) (h : AtMost (const (c.mul (one.sub thirdCoefficient))) y) :
    Precedes (const zero) y :=
  (RatioInterval.Sequence.precedes_const_iff.mpr (FiniteRatio.mul_pos hc
    (FiniteRatio.sub_pos_iff.mpr third_lt_one))).trans_atMost (convergent_const zero)
    (convergent_const _).nested cy h

/-- `pi` is positive. -/
theorem pi_pos : Precedes (const zero) pi :=
  positive_of_bound isDyadic_pi.convergent
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)) pi_bounds.left

/-- `pi / 2` is positive. -/
theorem halfPi_pos : Precedes (const zero) halfPi :=
  positive_of_bound isDyadic_halfPi.convergent
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)) halfPi_bounds.left

/-! ### The sine between `0` and `pi` -/

/-- `sin y ≥ y / 3` for every convergent sequence `y` with `0 ≤ y ≤ 2`. -/
theorem sin_ge_third_along {y : Nat → RatioInterval} (cy : Convergent y)
    (hy : ∀ n, Inside (y n) D) (h0 : AtMost (const zero) y)
    (h2 : AtMost y (const (natural two))) :
    AtMost (RatioInterval.Sequence.mul (const thirdCoefficient) y) ((sin D).along y) :=
  Arctangent.atMost_along_of_between (F := (identity D).smul thirdCoefficient)
    (G := sin D) (numeral_nonneg _)
    (fun p hp l0 l2 => (AtMost.of_overlap ((StreamExtension.hasValue_identity p).smul
      thirdCoefficient)).trans (((identity D).smul thirdCoefficient).nested_value hp)
      (convergent_const _) ((sin D).nested_value hp) (PowerSeries.sin_ge_third l0 l2 hp))
    cy.ordered hy h0 h2

/-- The sine is positive at every convergent sequence `y` with `0 < y ≤ 2`. -/
theorem sin_pos_of_le_two {y : Nat → RatioInterval} (cy : Convergent y)
    (hy : ∀ n, Inside (y n) D) (h0 : Precedes (const zero) y)
    (h2 : AtMost y (const (natural two))) : Precedes (const zero) ((sin D).along y) :=
  have ct := convergent_const thirdCoefficient
  have positive : Precedes (const zero) (RatioInterval.Sequence.mul (const thirdCoefficient) y) :=
    Precedes.mul_pos ct.nested ct.ordered cy.nested cy.ordered
      (RatioInterval.Sequence.precedes_const_iff.mpr (FiniteRatio.inv_pos_iff.mpr
        (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)))) h0
  positive.trans_atMost (convergent_const zero) (ct.mul cy).nested
    ((sin D).convergent_along cy hy) (sin_ge_third_along cy hy (h0.atMost
      (convergent_const zero).ordered (convergent_const zero).nested cy.ordered cy.nested) h2)

private theorem two_half : Equivalent ((one.add one).mul halfCoefficient) one :=
  equivalent_trans (FiniteRatio.mul_congr (equivalent_symm natural_two) (equivalent_refl _))
    (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
      (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _))))

private theorem half_four : Equivalent (halfCoefficient.mul (natural four)) (natural two) :=
  have h : Equivalent ((natural two).mul halfCoefficient) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
      (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)))
  proveOf₂ rationalRingLaws (.cons halfCoefficient (.cons (natural two) (.cons (natural four)
    (.nil rationalRing)))) (e0.mul e2) e1 e0 e2 (e1.mul e1) e1 (e1.mul e0) .one
    (Arithmetic.Machin.natural_mul two two) h rfl

private theorem half_nonneg : Le zero halfCoefficient :=
  FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr
    (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero Nat.zero.succ)))

/-- The half of a number between `0` and `4` is at most `2`. -/
private theorem half_le_two {y : Nat → RatioInterval} (cy : Convergent y)
    (h : AtMost y (const (natural four))) :
    AtMost (RatioInterval.Sequence.mul (const halfCoefficient) y) (const (natural two)) :=
  have ch := convergent_const halfCoefficient
  have cf := ch.mul (convergent_const (natural four))
  (h.scale half_nonneg).trans (ch.mul cy).nested cf
    (convergent_const _).nested (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm
      (overlap_trans_of_convergent (convergent_const (natural two)).nested
        (convergent_const (halfCoefficient.mul (natural four))) cf.nested
        (RatioInterval.Sequence.overlap_const (equivalent_symm half_four))
        (RatioInterval.Sequence.overlap_const_mul _ _))))

/-- The sine is positive at every number strictly between `0` and `pi`. -/
theorem sin_pos (cx : Convergent x) (hx : ∀ n, Inside (x n) D) (h0 : Precedes (const zero) x)
    (h1 : Precedes x pi) : Precedes (const zero) ((sin D).along x) :=
  have cp := isDyadic_pi.convergent
  have cz := convergent_const zero
  let X : ConvergentSequence := ⟨x, cx⟩
  let H : ConvergentSequence := constantSequence halfCoefficient
  let Y : ConvergentSequence := convergentRing.add piElement (convergentRing.neg X)
  let U : ConvergentSequence := convergentRing.mul H X
  let V : ConvergentSequence := convergentRing.mul H Y
  have pH : Precedes (const zero) H.val := RatioInterval.Sequence.precedes_const_iff.mpr
    (FiniteRatio.inv_pos_iff.mpr (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)))
  have half (Z : ConvergentSequence) (h : Precedes (const zero) Z.val) :
      Precedes (const zero) (convergentRing.mul H Z).val :=
    Precedes.mul_pos H.property.nested H.property.ordered Z.property.nested Z.property.ordered pH h
  have pU := half X h0
  have pV := half Y h1.sub_pos
  have x4 : AtMost x (const (natural four)) :=
    (h1.atMost cx.ordered cx.nested cp.ordered cp.nested).trans cx.nested cp
      (convergent_const _).nested pi_bounds.right
  have y4 : AtMost Y.val (const (natural four)) :=
    (pi_bounds.right.add (h0.atMost cz.ordered cz.nested cx.ordered cx.nested).neg).trans
      Y.property.nested ((convergent_const _).add cz.neg) (convergent_const _).nested
      (AtMost.of_overlap (RatioInterval.Sequence.overlap_const (FiniteRatio.sub_zero _)))
  have inside (Z : ConvergentSequence) (n : Nat) : Inside (Z.val n) (Z.val Nat.zero) :=
    Z.property.nested Nat.zero n (Nat.zero_le n)
  let s := sinAt (U.val Nat.zero) U.val U.property (inside U)
  let c := cosAt (U.val Nat.zero) U.val U.property (inside U)
  let t := sinAt (V.val Nat.zero) V.val V.property (inside V)
  have ps : Precedes (const zero) s.val :=
    sin_pos_of_le_two U.property (inside U) pU (half_le_two cx x4)
  have pt : Precedes (const zero) t.val :=
    sin_pos_of_le_two V.property (inside V) pV (half_le_two Y.property y4)
  have hh : convergentRing.eqv (convergentRing.mul (convergentRing.add convergentRing.one
      convergentRing.one) H) convergentRing.one :=
    convergentRingLaws.symm (overlap_trans_of_convergent
      (convergent_const one).nested (convergent_const ((one.add one).mul halfCoefficient))
      (convergentRing.mul (convergentRing.add convergentRing.one convergentRing.one) H
        ).property.nested (RatioInterval.Sequence.overlap_const (equivalent_symm two_half))
      (RatioInterval.Sequence.overlap_const_mul (one.add one) halfCoefficient))
  have double : convergentRing.eqv X (convergentRing.add U U) :=
    proveOf convergentRingLaws (.cons X (.cons H (.nil convergentRing))) e0
      ((e1.mul e0).add (e1.mul e0)) e0.neg ((Expr.one.add .one).mul e1) .one hh rfl
  have turn : convergentRing.eqv V (convergentRing.add halfElement (convergentRing.neg U)) :=
    proveOf₂ convergentRingLaws
      (.cons X (.cons H (.cons piElement (.cons halfElement (.nil convergentRing)))))
      (e1.mul (e2.add e0.neg)) (e3.add (e1.mul e0).neg) e1 e2 (e3.add e3) e3
      ((Expr.one.add .one).mul e1) .one pi_eq hh rfl
  have ct : convergentRing.eqv t c :=
    (sin_cos_halfPi_sub U.property V.property (inside U) (inside V) turn).left
  have sine : convergentRing.eqv (sinAt D x cx hx) (convergentRing.add (convergentRing.mul s c)
      (convergentRing.mul c s)) :=
    sin_add U.property U.property cx (inside U) (inside U) hx double
  let T := constantSequence (one.add one)
  let P := convergentRing.mul T (convergentRing.mul s t)
  have product : convergentRing.eqv P (sinAt D x cx hx) :=
    convergentRingLaws.symm (convergentRingLaws.trans sine (proveOf convergentRingLaws
      (.cons s (.cons c (.cons t (.nil convergentRing))))
      ((e0.mul e1).add (e1.mul e0)) ((Expr.one.add .one).mul (e0.mul e2))
      ((Expr.one.add .one).mul e0).neg e2 e1 ct rfl))
  have positive : Precedes (const zero) P.val :=
    Precedes.mul_pos T.property.nested T.property.ordered
      (convergentRing.mul s t).property.nested (convergentRing.mul s t).property.ordered
      (RatioInterval.Sequence.precedes_const_iff.mpr (FiniteRatio.lt_of_lt_of_le
        FiniteRatio.zero_lt_one (FiniteRatio.le_congr (rationalRingLaws.add_zero one)
          (equivalent_refl _) (FiniteRatio.add_le_add_left FiniteRatio.zero_le_one one))))
      (Precedes.mul_pos s.property.nested s.property.ordered t.property.nested t.property.ordered
        ps pt)
  Precedes.congr_of_convergent cz.nested P.property.nested cz (sinAt D x cx hx).property
    (RatioInterval.Sequence.overlap_self_iff.mpr cz.ordered) product positive

/-- The sine is negative at every number strictly between `-pi` and `0`. -/
theorem sin_neg (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    (h0 : Precedes (RatioInterval.Sequence.neg pi) x) (h1 : Precedes x (const zero)) :
    Precedes ((sin D).along x) (const zero) :=
  have cn := cx.neg
  have inN (n : Nat) : Inside (RatioInterval.Sequence.neg x n) D.neg :=
    RatioInterval.inside_neg_iff.mpr (hx n)
  have cz := convergent_const zero
  have z0 : RatioInterval.Sequence.Overlap (RatioInterval.Sequence.neg (const zero)) (const zero) :=
    RatioInterval.Sequence.overlap_const FiniteRatio.neg_zero
  have low : Precedes (const zero) (RatioInterval.Sequence.neg x) :=
    Precedes.congr_of_convergent cz.neg.nested cn.nested cz cn z0
      (RatioInterval.Sequence.overlap_self_iff.mpr cn.ordered) h1.neg
  have cp := isDyadic_pi.convergent
  have high : Precedes (RatioInterval.Sequence.neg x) pi :=
    Precedes.congr_of_convergent cn.nested cp.neg.neg.nested cn cp
      (RatioInterval.Sequence.overlap_self_iff.mpr cn.ordered)
      (convergentRingLaws.neg_neg piElement) h0.neg
  have positive := (sin_pos cn inN low high).neg
  have reflected := (sin_cos_neg (F := D.neg) (D := D) (x := x)
    (RatioInterval.Sequence.overlap_self_iff.mpr cn.ordered)).left
  let s := sinAt D x cx hx
  let t := sinAt D.neg _ cn inN
  have st : convergentRing.eqv t (convergentRing.neg s) := reflected
  have back : convergentRing.eqv (convergentRing.neg t) s :=
    convergentRingLaws.trans (convergentRingLaws.neg_congr st) (convergentRingLaws.neg_neg s)
  Precedes.congr_of_convergent t.property.neg.nested cz.neg.nested s.property cz back z0 positive

/-- The cosine is positive at every number strictly between `-pi / 2` and `pi / 2`. -/
theorem cos_pos (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    (h0 : Precedes (RatioInterval.Sequence.neg halfPi) x) (h1 : Precedes x halfPi) :
    Precedes (const zero) ((cos D).along x) :=
  have ch := isDyadic_halfPi.convergent
  have cp := isDyadic_pi.convergent
  have cz := convergent_const zero
  let X : ConvergentSequence := ⟨x, cx⟩
  let Z := convergentRing.add halfElement (convergentRing.neg X)
  have inZ (n : Nat) : Inside (Z.val n) (Z.val Nat.zero) :=
    Z.property.nested Nat.zero n (Nat.zero_le n)
  have minus : Precedes (RatioInterval.Sequence.neg x) halfPi :=
    Precedes.congr_of_convergent cx.neg.nested ch.neg.neg.nested cx.neg ch
      (RatioInterval.Sequence.overlap_self_iff.mpr cx.neg.ordered)
      (convergentRingLaws.neg_neg halfElement) h0.neg
  have high : Precedes Z.val pi :=
    Precedes.congr_of_convergent Z.property.nested (ch.add ch).nested Z.property cp
      (RatioInterval.Sequence.overlap_self_iff.mpr Z.property.ordered)
      (convergentRingLaws.symm pi_eq) (minus.add_left ch cx.neg ch)
  have positive := sin_pos Z.property inZ h1.sub_pos high
  have same := (sin_cos_halfPi_sub cx Z.property hx inZ (convergentRingLaws.refl Z)).left
  Precedes.congr_of_convergent cz.nested ((sin (Z.val Nat.zero)).convergent_along Z.property
    inZ).nested cz ((cos D).convergent_along cx hx)
    (RatioInterval.Sequence.overlap_self_iff.mpr cz.ordered) same positive

/-- Between `-pi` and `pi` the sine vanishes at zero only. -/
theorem sin_eq_zero_iff_of_between (cx : Convergent x) (hx : ∀ n, Inside (x n) D)
    (h0 : Precedes (RatioInterval.Sequence.neg pi) x) (h1 : Precedes x pi) :
    Iff (RatioInterval.Sequence.Overlap ((sin D).along x) (const zero))
      (RatioInterval.Sequence.Overlap x (const zero)) :=
  Iff.intro
    (fun h => RatioInterval.Sequence.overlap_iff_not_precedes.mpr (And.intro
      (fun l => (sin_neg cx hx h0 l).not_overlap h)
      (fun l => (sin_pos cx hx l h1).not_overlap (RatioInterval.Sequence.overlap_symm h))))
    (fun h =>
      have cz := convergent_const zero
      have h0 : Inside (point zero) (point zero) := inside_refl _
      have start : RatioInterval.Sequence.Overlap ((sin (point zero)).value zero) (const zero) :=
        fun n => RatioInterval.overlap_symm (RatioInterval.overlap_of_inside
          (RatioInterval.ordered_point zero) (inside_refl _) ((RatioInterval.mem_iff_of_ordered
            ((sin (point zero)).ordered_value h0 n)).mp (PowerSeries.zero_mem_sin_zero h0 n)))
      overlap_trans_of_convergent ((sin D).convergent_along cx hx).nested
        ((sin (point zero)).convergent_value h0) cz.nested
        (fun n => PowerSeries.overlap_sin D (point zero) (h n) n) start)

end Omega.Pi
