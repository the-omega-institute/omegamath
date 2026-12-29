/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Bisection
public import OmegaMath.Calculus.PolynomialError.Enclosure

/-!
Omega original.

A polynomial with rational coefficients is strictly monotone on a rational interval on whose
rational points its derivative has one strict sign. The derivative may come arbitrarily close to
zero there: no positive lower bound is assumed.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one max dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open CoeffList (hasse)
open RatioInterval (Mem Ordered StrictlyIncreasing StrictlyDecreasing AvoidsZero mem_iff
  mem_iff_of_ordered)

/-- If a polynomial has the same value at all rational points from `x` to `y > x`, its derivative
at `x` is zero. -/
theorem derivativeAt_eq_zero_of_constant (p : List FiniteRatio) {x y : FiniteRatio} (l : Lt x y)
    (c : ∀ z, Le x z → Le z y → Equivalent (value p z) (value p x)) :
    Equivalent (derivativeAt Nat.zero.succ p x) zero :=
  let w := y.sub x
  let X := FiniteRatio.max x.abs y.abs
  let M := derivativeAt Nat.zero.succ.succ (absolute p) X
  let D := derivativeAt Nat.zero.succ p x
  have hw : Lt zero w := FiniteRatio.sub_pos_iff.mpr l
  have small : ∀ k, Le D.abs ((w.mul M).mul (dyadic k)) := fun k =>
    let h := w.mul (dyadic k)
    let q := quotient Nat.zero.succ p x h
    have hh : Lt zero h := FiniteRatio.mul_pos hw (FiniteRatio.dyadic_pos k)
    have le : Le h w := FiniteRatio.le_congr (equivalent_refl _)
      (rationalRingLaws.mul_one w) (FiniteRatio.mul_le_mul_of_nonneg_left hw.left
        (FiniteRatio.le_congr (equivalent_refl _) FiniteRatio.dyadic_zero
          (FiniteRatio.dyadic_le_iff.mpr (Nat.zero_le k))))
    have low : Le x (x.add h) := (FiniteRatio.lt_add_of_pos hh x).left
    have high : Le (x.add h) y := FiniteRatio.le_sub_iff_add_le.mp le
    have flat : Equivalent (h.mul q) zero := equivalent_trans
      (equivalent_symm (increment_eq p x h))
      (equivalent_trans (FiniteRatio.add_congr (c (x.add h) low high) (equivalent_refl _))
        (FiniteRatio.sub_self (value p x)))
    have hq : Equivalent q zero := (FiniteRatio.mul_eq_zero_iff.mp flat).elim
      (fun e => False.elim (FiniteRatio.ne_zero_of_pos hh e)) (fun e => e)
    have bound := abs_quotient_sub_derivativeAt_le Nat.zero.succ p (h := h) (X := X)
      (FiniteRatio.le_max_left x.abs y.abs)
      (abs_le_of_between (FiniteRatio.le_max_left x.abs y.abs)
        (FiniteRatio.le_max_right x.abs y.abs) (mem_iff.mpr (Or.inl (And.intro low high))))
    FiniteRatio.le_congr
      (equivalent_trans (FiniteRatio.abs_congr (equivalent_trans
        (FiniteRatio.add_congr hq (equivalent_refl D.neg)) (rationalRingLaws.zero_add D.neg)))
        (FiniteRatio.abs_neg D))
      (equivalent_trans (FiniteRatio.mul_congr (FiniteRatio.abs_of_nonneg hh.left)
          (equivalent_refl M))
        (prove rationalRing rationalRingLaws
          (.cons w (.cons M (.cons (dyadic k) (Variables.nil rationalRing))))
          (.mul (.mul e0 e2) e1) (.mul (.mul e0 e1) e2) rfl)) bound
  have none : Le D.abs zero := FiniteRatio.le_of_forall_dyadic (fun k => FiniteRatio.le_congr
    (equivalent_refl _) (equivalent_symm (rationalRingLaws.zero_add _)) (small k))
  FiniteRatio.le_antisymm (FiniteRatio.le_trans (FiniteRatio.le_abs_self D) none)
    (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm FiniteRatio.neg_zero)
      (FiniteRatio.le_trans (FiniteRatio.neg_le_abs D) none)))

/-- A polynomial whose derivative is positive at every rational point of `K` is strictly increasing
on `K`. -/
theorem strictlyIncreasing_of_derivativeAt_pos (p : List FiniteRatio) {K : RatioInterval}
    (pos : ∀ z, Mem z K → Lt zero (derivativeAt Nat.zero.succ p z)) :
    StrictlyIncreasing (value p) K :=
  have inside : ∀ {x y z}, Mem x K → Mem y K → Le x z → Le z y → Mem z K := fun hx hy l g =>
    RatioInterval.mem_of_between hx hy (mem_iff.mpr (Or.inl (And.intro l g)))
  have up : ∀ {x y}, Mem x K → Mem y K → Le x y → Le (value p x) (value p y) := fun hx hy l =>
    value_le_value p l (fun _ a b => (pos _ (inside hx hy a b)).left)
  fun x y hx hy => Iff.intro (up hx hy) (fun g =>
    (FiniteRatio.lt_or_le y x).elim (fun l =>
      False.elim (FiniteRatio.ne_zero_of_pos (pos y hy)
        (derivativeAt_eq_zero_of_constant p l (fun _ a b =>
          have hz := inside hy hx a b
          FiniteRatio.le_antisymm (FiniteRatio.le_trans (up hz hx b) g) (up hy hz a)))))
      (fun l => l))

/-- Where the derivative is at most zero at the rational points from `a` to `b ≥ a`, the value at
`b` is at most the value at `a`. -/
theorem value_le_value_of_derivativeAt_nonpos (p : List FiniteRatio) {a b : FiniteRatio}
    (l : Le a b) (hd : ∀ x, Le a x → Le x b → Le (derivativeAt Nat.zero.succ p x) zero) :
    Le (value p b) (value p a) :=
  let h := b.sub a
  have hh : Le zero h := FiniteRatio.sub_nonneg_iff.mpr l
  have e : Equivalent (a.add h) b := equivalent_trans (rationalRingLaws.add_comm a h)
    (FiniteRatio.sub_add_cancel b a)
  have q : Le (quotient Nat.zero.succ p a h) zero := quotient_le Nat.zero.succ p (fun z hz =>
    have r := (mem_iff_of_ordered (I := ⟨a, a.add h⟩) (FiniteRatio.le_congr (equivalent_refl a)
      (equivalent_symm e) l)).mp hz
    hd z r.left (FiniteRatio.le_congr (equivalent_refl z) e r.right))
  FiniteRatio.le_congr (value_congr p e) (rationalRingLaws.add_zero _)
    (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_congr (equivalent_symm (increment_eq p a h))
      (rationalRingLaws.mul_zero h) (FiniteRatio.mul_le_mul_of_nonneg_left hh q)))

/-- A polynomial whose derivative is negative at every rational point of `K` is strictly decreasing
on `K`. -/
theorem strictlyDecreasing_of_derivativeAt_neg (p : List FiniteRatio) {K : RatioInterval}
    (neg : ∀ z, Mem z K → Lt (derivativeAt Nat.zero.succ p z) zero) :
    StrictlyDecreasing (value p) K :=
  have inside : ∀ {x y z}, Mem x K → Mem y K → Le x z → Le z y → Mem z K := fun hx hy l g =>
    RatioInterval.mem_of_between hx hy (mem_iff.mpr (Or.inl (And.intro l g)))
  have down : ∀ {x y}, Mem x K → Mem y K → Le x y → Le (value p y) (value p x) := fun hx hy l =>
    value_le_value_of_derivativeAt_nonpos p l (fun _ a b => (neg _ (inside hx hy a b)).left)
  fun x y hx hy => Iff.intro (down hx hy) (fun g =>
    (FiniteRatio.lt_or_le y x).elim (fun l =>
      False.elim (lt_iff_not_le.mp (neg y hy) (FiniteRatio.ge_of_equivalent
        (derivativeAt_eq_zero_of_constant p l (fun _ a b =>
          have hz := inside hy hx a b
          FiniteRatio.le_antisymm (down hy hz a) (FiniteRatio.le_trans g (down hz hx b)))))))
      (fun l => l))

/-- If the interval value of the derivative on `K` avoids zero, the polynomial is strictly
monotone on `K`. -/
theorem strictlyMonotone_of_avoidsZero (p : List FiniteRatio) {K : RatioInterval}
    (h : AvoidsZero (horner (hasse ratios Nat.zero.succ p) K)) :
    Or (StrictlyIncreasing (value p) K) (StrictlyDecreasing (value p) K) :=
  let q := hasse ratios Nat.zero.succ p
  have range := fun z (hz : Mem z K) =>
    (mem_iff_of_ordered (ordered_horner q K)).mp (value_mem_horner q hz)
  h.elim
    (fun pos => Or.inl (strictlyIncreasing_of_derivativeAt_pos p
      (fun z hz => FiniteRatio.lt_of_lt_of_le pos.left (range z hz).left)))
    (fun neg => Or.inr (strictlyDecreasing_of_derivativeAt_neg p
      (fun z hz => FiniteRatio.lt_of_le_of_lt (range z hz).right neg.right)))

end Omega.RatioPolynomial
