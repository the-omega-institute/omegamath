/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelNormIdentities
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentEpsilonQuadraticBound

/-!
Omega original.

Pointwise range of the existing normalized Laurent kernel at the actual parameters.
Only the two displayed nodes are required unit. The raw lower expression is a
nonnegative finite sum of canonical squared norms. The upper defect is split
into three nonnegative gaps, using the existing unit power-distance bound and
the actual epsilon quadratic estimate. No alternate kernel or range premise
is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentKernelRange

open Polynomial RationalLaurentKernelNormIdentities

private theorem nonnegative_congr {a b : FiniteRatio}
    (h : a.Equivalent b) (ha : RatioNonneg a) : RatioNonneg b :=
  (Int.nonneg_mul_ofNat_succ b.num a.denPred).mp
    (Eq.subst (motive := Int.NonNeg) h
      ((Int.nonneg_mul_ofNat_succ a.num b.denPred).mpr ha))

private theorem sum_nonnegative (f : Nat → FiniteRatio)
    (hf : ∀ j, RatioNonneg (f j)) (count : Nat) :
    RatioNonneg (sumRange FiniteRatio.zero FiniteRatio.add f count) :=
  Nat.rec (motive := fun count =>
    RatioNonneg (sumRange FiniteRatio.zero FiniteRatio.add f count))
    (Int.NonNeg.mk Nat.zero)
    (fun j ih => ratio_nonneg_add _ _ ih (hf j)) count

private theorem subtract_zero (a : FiniteRatio) : (a.sub FiniteRatio.zero).Equivalent a :=
  rationalRingLaws.trans
    (rationalRingLaws.add_congr (rationalRingLaws.refl a) rationalRingLaws.neg_zero)
    (rationalRingLaws.add_zero a)

private theorem normalization_nonnegative (n : Nat) :
    RatioNonneg (RationalLaurentParameters.normalizationDenominator n).inv :=
  ratio_positive_nonneg (RationalLaurentParameters.normalizationDenominator n).inv
    (RationalLaurentNormalizedKernel.normalization_factor_positive n)

private theorem five_as_four_add_one :
    (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).Equivalent
      ((rationalRing.two.add rationalRing.two).add FiniteRatio.one) :=
  rationalRingLaws.trans
    (rationalRingLaws.symm (RationalUnitPowerDistance.sum_ones Nat.zero.succ.succ.succ.succ.succ))
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (.add (.add (.add (.add (.add .zero .one) .one) .one) .one) .one)
      (.add (.add .two .two) .one) rfl)

private theorem one_sub_epsilon_square_nonnegative (n : Nat) :
    RatioNonneg (FiniteRatio.one.sub
      ((RationalLaurentParameters.epsilon n).mul
        (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square)) :=
  let e := RationalLaurentParameters.epsilon n
  let q := (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square
  let u := e.mul q
  let five := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)
  let extra := (u.add u).add (u.add u)
  have hu : RatioNonneg u :=
    ratio_nonneg_mul _ _ (RationalLaurentParameters.epsilon_nonnegative n)
      (ratio_nonneg_square (FiniteRatio.ofInt (Int.ofNat n.succ.succ)))
  have supplied : RatioNonneg ((FiniteRatio.one.sub (five.mul u)).add extra) :=
    ratio_nonneg_add _ _
      (RationalLaurentEpsilonQuadraticBound.one_sub_five_epsilon_count_square_nonnegative n)
      (ratio_nonneg_add _ _ (ratio_nonneg_add _ _ hu hu) (ratio_nonneg_add _ _ hu hu))
  have recover : ((FiniteRatio.one.sub (five.mul u)).add extra).Equivalent
      (FiniteRatio.one.sub u) :=
    rationalRingLaws.trans
      (rationalRingLaws.add_congr
        (rationalRingLaws.sub_congr (rationalRingLaws.refl FiniteRatio.one)
          (rationalRingLaws.mul_congr five_as_four_add_one (rationalRingLaws.refl u)))
        (rationalRingLaws.refl extra))
      (prove rationalRing rationalRingLaws (Variables.cons u (Variables.nil rationalRing))
        (.add (.sub .one (.mul (.add (.add .two .two) .one) e0))
          (.add (.add e0 e0) (.add e0 e0)))
        (.sub .one e0) rfl)
  nonnegative_congr recover supplied

/-- Pointwise nonnegativity of the actual raw kernel with A=2(n+1)+2epsilon. -/
theorem raw_nonnegative (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    RatioNonneg
      (RationalLaurentGramEnergy.laurentKernel
        (RationalLaurentParameters.leadingCoefficient n) (RationalLaurentParameters.epsilon n)
        z n.succ i j) :=
  let q := relativeNode z i j
  have bandNonnegative : RatioNonneg (plusBand z n.succ i j) :=
    sum_nonnegative _
      (fun h => RationalComplexNormOrder.norm_nonnegative
        (QuadPoly.add rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing q h.succ)))
      n.succ
  have highestNonnegative : RatioNonneg
      ((RationalLaurentParameters.epsilon n).mul
        (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
          (QuadPoly.pow rationalRing q n.succ.succ)))) :=
    ratio_nonneg_mul _ _ (RationalLaurentParameters.epsilon_nonnegative n)
      (RationalComplexNormOrder.norm_nonnegative
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing q n.succ.succ)))
  nonnegative_congr (rationalRingLaws.symm (raw_lower_sos n z i j hi hj))
    (ratio_nonneg_add _ _ bandNonnegative highestNonnegative)

/-- The actual normalized kernel is nonnegative at the two displayed unit nodes. -/
theorem kernel_nonnegative (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    FiniteRatio.zero.Le (RationalLaurentNormalizedKernel.kernel n z i j) :=
  let a := RationalLaurentNormalizedKernel.kernel n z i j
  have nonnegative : RatioNonneg a :=
    ratio_nonneg_mul _ _ (normalization_nonnegative n) (raw_nonnegative n z i j hi hj)
  ratio_le_of_gap FiniteRatio.zero a a (subtract_zero a) nonnegative

private theorem band_minus_first_nonnegative (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat) :
    RatioNonneg ((minusBand z n.succ i j).sub
      (QuadPoly.norm rationalRing
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j)))) :=
  let q : RatQuadPoly Int.zero Int.one.neg := relativeNode z i j
  let f : Nat → FiniteRatio := fun (h : Nat) => QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing q h.succ))
  let d : FiniteRatio := QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
  let tail : FiniteRatio := sumRange FiniteRatio.zero FiniteRatio.add (fun (h : Nat) => f h.succ) n
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have powerOne : gr.eqv (QuadPoly.pow rationalRing q Nat.zero.succ) q :=
    QuadPoly.mul_one rationalRingLaws q
  have first : (QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
        (QuadPoly.pow rationalRing q Nat.zero.succ))).Equivalent d :=
    QuadPoly.norm_congr rationalRingLaws
      (gl.sub_congr (gl.refl gr.one) powerOne)
  have split : (minusBand z n.succ i j).Equivalent (d.add tail) :=
    rationalRingLaws.trans (RangeRing.sum_succ_head rationalRing rationalRingLaws f n)
      (rationalRingLaws.add_congr first (rationalRingLaws.refl tail))
  have gap : ((minusBand z n.succ i j).sub d).Equivalent tail :=
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr split (rationalRingLaws.refl d))
      (prove rationalRing rationalRingLaws
        (Variables.cons d (.cons tail (Variables.nil rationalRing)))
        (.sub (.add e0 e1) e0) e1 rfl)
  nonnegative_congr (rationalRingLaws.symm gap)
    (sum_nonnegative (fun h => f h.succ)
      (fun h => RationalComplexNormOrder.norm_nonnegative
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
          (QuadPoly.pow rationalRing q h.succ.succ))) n)

/-- The actual minus-norm defect is nonnegative; the band is nonempty since m=n+1. -/
theorem upper_defect_nonnegative (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    RatioNonneg
      ((minusBand z n.succ i j).sub
        ((RationalLaurentParameters.epsilon n).mul
          (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
            (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))))) :=
  let q := relativeNode z i j
  let d := QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
  let h := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing q n.succ.succ))
  let s := minusBand z n.succ i j
  let e := RationalLaurentParameters.epsilon n
  let c := (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square
  have unit : (QuadPoly.norm rationalRing q).Equivalent FiniteRatio.one :=
    relative_node_unit z i j hi hj
  have powerGap : RatioNonneg ((c.mul d).sub h) :=
    (ratio_le_iff_nonneg_sub h (c.mul d)).mp
      (RationalUnitPowerDistance.power_difference_norm_bound q unit n.succ.succ)
  have supplied : RatioNonneg
      (((s.sub d).add ((FiniteRatio.one.sub (e.mul c)).mul d)).add
        (e.mul ((c.mul d).sub h))) :=
    ratio_nonneg_add _ _
      (ratio_nonneg_add _ _ (band_minus_first_nonnegative n z i j)
        (ratio_nonneg_mul _ _ (one_sub_epsilon_square_nonnegative n)
          (RationalComplexNormOrder.norm_nonnegative
            (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q))))
      (ratio_nonneg_mul _ _ (RationalLaurentParameters.epsilon_nonnegative n) powerGap)
  have recover :
      (((s.sub d).add ((FiniteRatio.one.sub (e.mul c)).mul d)).add
        (e.mul ((c.mul d).sub h))).Equivalent (s.sub (e.mul h)) :=
    let vars := Variables.cons s (.cons d (.cons e (.cons c (.cons h (Variables.nil rationalRing)))))
    prove rationalRing rationalRingLaws vars
      (.add (.add (.sub e0 e1) (.mul (.sub .one (.mul e2 e3)) e1))
        (.mul e2 (.sub (.mul e3 e1) e4)))
      (.sub e0 (.mul e2 e4)) rfl
  nonnegative_congr recover supplied

/-- The actual existing normalized kernel is at most one at the displayed unit nodes. -/
theorem kernel_le_one (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (RationalLaurentNormalizedKernel.kernel n z i j).Le FiniteRatio.one :=
  let defect := (minusBand z n.succ i j).sub
    ((RationalLaurentParameters.epsilon n).mul
      (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
        (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))))
  let factor := (RationalLaurentParameters.normalizationDenominator n).inv
  ratio_le_of_gap (RationalLaurentNormalizedKernel.kernel n z i j) FiniteRatio.one (factor.mul defect)
    (one_sub_kernel n z i j hi hj)
    (ratio_nonneg_mul _ _ (normalization_nonnegative n) (upper_defect_nonnegative n z i j hi hj))

/-- Pointwise [0,1] range of the same kernel; only the two actual sampled nodes are unit. -/
theorem kernel_bounds (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    And (FiniteRatio.zero.Le (RationalLaurentNormalizedKernel.kernel n z i j))
      ((RationalLaurentNormalizedKernel.kernel n z i j).Le FiniteRatio.one) :=
  And.intro (kernel_nonnegative n z i j hi hj) (kernel_le_one n z i j hi hj)

/-- Existing finite range sum of1^2 throughm^2, without a closed-form formula. -/
def powerSquareSum (m : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add
    (fun (h : Nat) => (FiniteRatio.ofInt (Int.ofNat h.succ)).square) m

private theorem band_power_square_gap_nonnegative (m : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    RatioNonneg
      (((powerSquareSum m).mul
        (QuadPoly.norm rationalRing
          (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j)))).sub
        (minusBand z m i j)) :=
  let q : RatQuadPoly Int.zero Int.one.neg := relativeNode z i j
  let d : FiniteRatio := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
  let c : Nat → FiniteRatio :=
    fun (h : Nat) => (FiniteRatio.ofInt (Int.ofNat h.succ)).square
  let f : Nat → FiniteRatio := fun (h : Nat) => QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing q h.succ))
  let gaps : Nat → FiniteRatio := fun (h : Nat) => ((c h).mul d).sub (f h)
  have unit : (QuadPoly.norm rationalRing q).Equivalent FiniteRatio.one :=
    relative_node_unit z i j hi hj
  have pointwise : ∀ h : Nat, RatioNonneg (gaps h) :=
    fun h => (ratio_le_iff_nonneg_sub (f h) ((c h).mul d)).mp
      (RationalUnitPowerDistance.power_difference_norm_bound q unit h.succ)
  have nonnegative : RatioNonneg
      (sumRange FiniteRatio.zero FiniteRatio.add gaps m) :=
    sum_nonnegative gaps pointwise m
  have summed : (sumRange FiniteRatio.zero FiniteRatio.add gaps m).Equivalent
      (((powerSquareSum m).mul d).sub (minusBand z m i j)) :=
    rationalRingLaws.trans
      (RangeRing.sum_sub rationalRing rationalRingLaws
        (fun (h : Nat) => (c h).mul d) f m)
      (rationalRingLaws.sub_congr
        (RangeRing.sum_mul_right rationalRing rationalRingLaws c d m)
        (rationalRingLaws.refl (minusBand z m i j)))
  nonnegative_congr summed nonnegative

/-- Upper bound for the actual one-minus-kernel gap, including n=0 (k=2).
The coefficient is D^-1 times the existing finite sum1^2+...+(n+1)^2.
No closed-form sum, distance division, or new node/carrier is used. -/
theorem kernel_gap_upper_bound (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j)).Le
      ((((RationalLaurentParameters.normalizationDenominator n).inv.mul
        (powerSquareSum n.succ)).mul
        (QuadPoly.norm rationalRing
          (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j))))) :=
  let q : RatQuadPoly Int.zero Int.one.neg := relativeNode z i j
  let d : FiniteRatio := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
  let c : FiniteRatio := powerSquareSum n.succ
  let s : FiniteRatio := minusBand z n.succ i j
  let cost : FiniteRatio := (RationalLaurentParameters.epsilon n).mul
    (QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
        (QuadPoly.pow rationalRing q n.succ.succ)))
  let factor : FiniteRatio := (RationalLaurentParameters.normalizationDenominator n).inv
  let lhs : FiniteRatio := FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j)
  let rhs : FiniteRatio := (factor.mul c).mul d
  let gap : FiniteRatio := factor.mul (((c.mul d).sub s).add cost)
  have bandGap : RatioNonneg ((c.mul d).sub s) :=
    band_power_square_gap_nonnegative n.succ z i j hi hj
  have costNonnegative : RatioNonneg cost :=
    ratio_nonneg_mul _ _ (RationalLaurentParameters.epsilon_nonnegative n)
      (RationalComplexNormOrder.norm_nonnegative
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
          (QuadPoly.pow rationalRing q n.succ.succ)))
  have gapNonnegative : RatioNonneg gap :=
    ratio_nonneg_mul _ _ (normalization_nonnegative n)
      (ratio_nonneg_add _ _ bandGap costNonnegative)
  have gapValue : (rhs.sub lhs).Equivalent gap :=
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr (rationalRingLaws.refl rhs)
        (one_sub_kernel n z i j hi hj))
      (let vars := Variables.cons factor (.cons c (.cons d (.cons s
        (.cons cost (Variables.nil rationalRing)))))
       prove rationalRing rationalRingLaws vars
         (.sub (.mul (.mul e0 e1) e2) (.mul e0 (.sub e3 e4)))
         (.mul e0 (.add (.sub (.mul e1 e2) e3) e4)) rfl)
  ratio_le_of_gap lhs rhs gap gapValue gapNonnegative

end Omega.LagrangeSchur.RationalLaurentKernelRange
