/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelRange
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelGeometry

/-!
Omega original.

Quantitative separation for the existing normalized Laurent kernel.
For k=n+2, the actual one-minus-kernel defect controls the first squared
unit-circle distance by 5D(1-K)>=4d. Equality with one therefore holds
exactly when the two displayed unit nodes are equivalent.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentKernelSeparation

open Polynomial RationalLaurentKernelNormIdentities RationalLaurentGramEnergy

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

private theorem four_as_two_add_two :
    (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).Equivalent
      (rationalRing.two.add rationalRing.two) :=
  rationalRingLaws.trans
    (rationalRingLaws.symm
      (RationalUnitPowerDistance.sum_ones Nat.zero.succ.succ.succ.succ))
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (.add (.add (.add (.add .zero .one) .one) .one) .one)
      (.add .two .two) rfl)

private theorem five_as_four_add_one :
    (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).Equivalent
      ((rationalRing.two.add rationalRing.two).add FiniteRatio.one) :=
  rationalRingLaws.trans
    (rationalRingLaws.symm
      (RationalUnitPowerDistance.sum_ones Nat.zero.succ.succ.succ.succ.succ))
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (.add (.add (.add (.add (.add .zero .one) .one) .one) .one) .one)
      (.add (.add .two .two) .one) rfl)

private theorem band_minus_first_nonnegative (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat) :
    RatioNonneg ((minusBand z n.succ i j).sub
      (QuadPoly.norm rationalRing
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j)))) :=
  let q : RatQuadPoly Int.zero Int.one.neg := relativeNode z i j
  let f : Nat → FiniteRatio := fun (h : Nat) => QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
      (QuadPoly.pow rationalRing q h.succ))
  let d : FiniteRatio := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
  let tail : FiniteRatio :=
    sumRange FiniteRatio.zero FiniteRatio.add (fun (h : Nat) => f h.succ) n
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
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

private theorem defect_coercivity (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    let d := QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j))
    let highest := QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
        (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))
    RatioNonneg
      (((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).mul
        ((minusBand z n.succ i j).sub
          ((RationalLaurentParameters.epsilon n).mul highest))).sub
        ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul d)) :=
  let q := relativeNode z i j
  let d := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
  let h := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
      (QuadPoly.pow rationalRing q n.succ.succ))
  let s := minusBand z n.succ i j
  let e := RationalLaurentParameters.epsilon n
  let c := (FiniteRatio.ofInt (Int.ofNat n.succ.succ)).square
  let four := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)
  let five := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)
  let fourRing := rationalRing.two.add rationalRing.two
  let fiveRing := fourRing.add FiniteRatio.one
  have powerGap : RatioNonneg ((c.mul d).sub h) :=
    (ratio_le_iff_nonneg_sub h (c.mul d)).mp
      (RationalUnitPowerDistance.power_difference_norm_bound q
        (relative_node_unit z i j hi hj) n.succ.succ)
  have margin : RatioNonneg (FiniteRatio.one.sub (five.mul (e.mul c))) :=
    RationalLaurentEpsilonQuadraticBound.one_sub_five_epsilon_count_square_nonnegative n
  have supplied : RatioNonneg
      (((five.mul (s.sub d)).add
        ((FiniteRatio.one.sub (five.mul (e.mul c))).mul d)).add
        ((five.mul e).mul ((c.mul d).sub h))) :=
    ratio_nonneg_add _ _
      (ratio_nonneg_add _ _
        (ratio_nonneg_mul _ _
          (Int.NonNeg.mk Nat.zero.succ.succ.succ.succ.succ)
          (band_minus_first_nonnegative n z i j))
        (ratio_nonneg_mul _ _ margin
          (RationalComplexNormOrder.norm_nonnegative
            (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q))))
      (ratio_nonneg_mul _ _
        (ratio_nonneg_mul _ _
          (Int.NonNeg.mk Nat.zero.succ.succ.succ.succ.succ)
          (RationalLaurentParameters.epsilon_nonnegative n))
        powerGap)
  have rightCongr :
      (((five.mul (s.sub d)).add
        ((FiniteRatio.one.sub (five.mul (e.mul c))).mul d)).add
        ((five.mul e).mul ((c.mul d).sub h))).Equivalent
      (((fiveRing.mul (s.sub d)).add
        ((FiniteRatio.one.sub (fiveRing.mul (e.mul c))).mul d)).add
        ((fiveRing.mul e).mul ((c.mul d).sub h))) :=
    rationalRingLaws.add_congr
      (rationalRingLaws.add_congr
        (rationalRingLaws.mul_congr five_as_four_add_one (rationalRingLaws.refl (s.sub d)))
        (rationalRingLaws.mul_congr
          (rationalRingLaws.sub_congr (rationalRingLaws.refl FiniteRatio.one)
            (rationalRingLaws.mul_congr five_as_four_add_one (rationalRingLaws.refl (e.mul c))))
          (rationalRingLaws.refl d)))
      (rationalRingLaws.mul_congr
        (rationalRingLaws.mul_congr five_as_four_add_one (rationalRingLaws.refl e))
        (rationalRingLaws.refl ((c.mul d).sub h)))
  have algebra :
      (((fiveRing.mul (s.sub d)).add
        ((FiniteRatio.one.sub (fiveRing.mul (e.mul c))).mul d)).add
        ((fiveRing.mul e).mul ((c.mul d).sub h))).Equivalent
      ((fiveRing.mul (s.sub (e.mul h))).sub (fourRing.mul d)) :=
    let vars := Variables.cons s (.cons d (.cons e (.cons c
      (.cons h (Variables.nil rationalRing)))))
    let fiveExpr : Expr := .add (.add .two .two) .one
    prove rationalRing rationalRingLaws vars
      (.add
        (.add (.mul fiveExpr (.sub e0 e1))
          (.mul (.sub .one (.mul fiveExpr (.mul e2 e3))) e1))
        (.mul (.mul fiveExpr e2) (.sub (.mul e3 e1) e4)))
      (.sub (.mul fiveExpr (.sub e0 (.mul e2 e4))) (.mul (.add .two .two) e1)) rfl
  have leftCongr :
      ((five.mul (s.sub (e.mul h))).sub (four.mul d)).Equivalent
      ((fiveRing.mul (s.sub (e.mul h))).sub (fourRing.mul d)) :=
    rationalRingLaws.sub_congr
      (rationalRingLaws.mul_congr five_as_four_add_one
        (rationalRingLaws.refl (s.sub (e.mul h))))
      (rationalRingLaws.mul_congr four_as_two_add_two (rationalRingLaws.refl d))
  nonnegative_congr
    (rationalRingLaws.trans rightCongr
      (rationalRingLaws.trans algebra (rationalRingLaws.symm leftCongr))) supplied

private theorem denominator_mul_defect (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    ((RationalLaurentParameters.normalizationDenominator n).mul
      (FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j))).Equivalent
      ((minusBand z n.succ i j).sub
        ((RationalLaurentParameters.epsilon n).mul
          (QuadPoly.norm rationalRing
            (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
              (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))))) :=
  let d := RationalLaurentParameters.normalizationDenominator n
  let e := (minusBand z n.succ i j).sub
    ((RationalLaurentParameters.epsilon n).mul
      (QuadPoly.norm rationalRing
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
          (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))))
  have cancel : (d.mul d.inv).Equivalent FiniteRatio.one :=
    FiniteRatio.mul_inv_cancel d
      (ratio_positive_num_ne_zero d (RationalLaurentParameters.normalization_denominator_positive n))
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl d)
      (one_sub_kernel n z i j hi hj))
    (rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.mul_assoc d d.inv e))
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr cancel (rationalRingLaws.refl e))
        (rationalRingLaws.one_mul e)))

/-- The actual defect controls the first squared distance, including n=0 (k=2). -/
theorem kernel_coercivity (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    RatioNonneg
      (((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)).mul
        ((RationalLaurentParameters.normalizationDenominator n).mul
          (FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j)))).sub
        ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
          (QuadPoly.norm rationalRing
            (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j))))) :=
  nonnegative_congr
    (rationalRingLaws.symm
      (rationalRingLaws.sub_congr
        (rationalRingLaws.mul_congr
          (rationalRingLaws.refl
            (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)))
          (denominator_mul_defect n z i j hi hj))
        (rationalRingLaws.refl
          ((FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).mul
            (QuadPoly.norm rationalRing
              (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (relativeNode z i j)))))))
    (defect_coercivity n z i j hi hj)

private theorem int_zero_of_nonnegative_neg (a : Int)
    (ha : Int.NonNeg a) (hna : Int.NonNeg a.neg) : Eq a Int.zero :=
  (Int.NonNeg.rec
    (motive := fun a _ => Int.NonNeg a.neg → Eq a Int.zero)
    (fun n => Nat.rec
      (motive := fun n => Int.NonNeg (Int.ofNat n).neg → Eq (Int.ofNat n) Int.zero)
      (fun _ => rfl)
      (fun n _ h => False.elim
        (Omega.Int.not_nonneg_negSucc n
          (Eq.subst (motive := Int.NonNeg) (Int.neg_ofNat_succ n) h))) n) ha) hna

private theorem ratio_zero_of_nonnegative_neg (a : FiniteRatio)
    (ha : RatioNonneg a) (hna : RatioNonneg a.neg) :
    a.Equivalent FiniteRatio.zero :=
  have numer : Eq a.num Int.zero := int_zero_of_nonnegative_neg a.num ha hna
  Eq.trans (Int.mul_one a.num)
    (Eq.trans numer (Eq.symm (Int.zero_mul (IntRatio.denominator a.denPred))))

private theorem power_congr {a b : RatQuadPoly Int.zero Int.one.neg}
    (h : QuadPoly.Equivalent rationalRing a b) (k : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing a k)
      (QuadPoly.pow rationalRing b k) :=
  Nat.rec (motive := fun k => QuadPoly.Equivalent rationalRing
    (QuadPoly.pow rationalRing a k) (QuadPoly.pow rationalRing b k))
    (QuadPoly.refl rationalRingLaws (QuadPoly.one rationalRing))
    (fun _ ih => QuadPoly.mul_congr rationalRingLaws h ih) k

private theorem kernel_congr_diagonal (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (h : QuadPoly.Equivalent rationalRing (z i) (z j)) :
    (RationalLaurentNormalizedKernel.kernel n z i j).Equivalent
      (RationalLaurentNormalizedKernel.kernel n z i i) :=
  have positive (k : Nat) :
      (positiveKernel z k i j).Equivalent (positiveKernel z k i i) :=
    (power_congr
      (QuadPoly.mul_congr rationalRingLaws
        (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing (z i)))
        (QuadPoly.symm rationalRingLaws h)) k).left
  have negative (k : Nat) :
      (negativeKernel z k i j).Equivalent (negativeKernel z k i i) :=
    rationalRingLaws.trans
      (RationalLaurentKernelGeometry.negative_kernel_eq_positive z k i j)
      (rationalRingLaws.trans (positive k)
        (rationalRingLaws.symm
          (RationalLaurentKernelGeometry.negative_kernel_eq_positive z k i i)))
  have band : (bandKernel z n.succ i j).Equivalent (bandKernel z n.succ i i) :=
    RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun t => rationalRingLaws.add_congr (positive t.succ) (negative t.succ)) n.succ
  rationalRingLaws.mul_congr
    (rationalRingLaws.refl (RationalLaurentParameters.normalizationDenominator n).inv)
    (rationalRingLaws.sub_congr
      (rationalRingLaws.add_congr
        (rationalRingLaws.refl (RationalLaurentParameters.leadingCoefficient n)) band)
      (rationalRingLaws.mul_congr
        (rationalRingLaws.refl (RationalLaurentParameters.epsilon n))
        (rationalRingLaws.add_congr (positive n.succ.succ) (negative n.succ.succ))))

/-- The actual kernel equals one exactly on equivalent displayed unit nodes. -/
theorem kernel_eq_one_iff (n : Nat)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    Iff ((RationalLaurentNormalizedKernel.kernel n z i j).Equivalent FiniteRatio.one)
      (QuadPoly.Equivalent rationalRing (z i) (z j)) :=
  Iff.intro
    (fun hk =>
      let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
          (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
      let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
      let q : RatQuadPoly Int.zero Int.one.neg := relativeNode z i j
      let d : FiniteRatio :=
        QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)
      let four := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)
      let five := FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ)
      let den := RationalLaurentParameters.normalizationDenominator n
      have kernelGapZero :
          (FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j)).Equivalent
            FiniteRatio.zero :=
        rationalRingLaws.trans
          (rationalRingLaws.sub_congr (rationalRingLaws.refl FiniteRatio.one) hk)
          (rationalRingLaws.add_neg FiniteRatio.one)
      have leftZero :
          (five.mul (den.mul
            (FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j)))).Equivalent
              FiniteRatio.zero :=
        rationalRingLaws.trans
          (rationalRingLaws.mul_congr (rationalRingLaws.refl five)
            (rationalRingLaws.trans
              (rationalRingLaws.mul_congr (rationalRingLaws.refl den) kernelGapZero)
              (rationalRingLaws.mul_zero den)))
          (rationalRingLaws.mul_zero five)
      have negativeFour : RatioNonneg (four.mul d.neg) :=
        nonnegative_congr
          (rationalRingLaws.trans
            (rationalRingLaws.sub_congr leftZero (rationalRingLaws.refl (four.mul d)))
            (prove rationalRing rationalRingLaws
              (Variables.cons four (.cons d (Variables.nil rationalRing)))
              (.sub .zero (.mul e0 e1)) (.mul e0 (.neg e1)) rfl))
          (kernel_coercivity n z i j hi hj)
      have negativeScaled : Int.NonNeg
          (d.num.neg.mul (Int.ofNat Nat.zero.succ.succ.succ.succ)) :=
        Eq.subst (motive := Int.NonNeg)
          (Int.mul_comm (Int.ofNat Nat.zero.succ.succ.succ.succ) d.num.neg) negativeFour
      have negativeDistance : RatioNonneg d.neg :=
        (Int.nonneg_mul_ofNat_succ d.num.neg Nat.zero.succ.succ.succ).mp negativeScaled
      have distanceZero : d.Equivalent FiniteRatio.zero :=
        ratio_zero_of_nonnegative_neg d
          (RationalComplexNormOrder.norm_nonnegative
            (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) q)) negativeDistance
      have differenceZero : gr.eqv (gr.sub gr.one q) gr.zero :=
        (RationalComplexNormOrder.norm_eqv_zero_iff (gr.sub gr.one q)).mp distanceZero
      have relativeOne : gr.eqv q gr.one :=
        let vars := Variables.cons q (Variables.nil gr)
        gl.trans (prove gr gl vars e0 (.sub .one (.sub .one e0)) rfl)
          (gl.trans (gl.sub_congr (gl.refl gr.one) differenceZero)
            (prove gr gl vars (.sub .one .zero) .one rfl))
      have unitProduct : gr.eqv
          (gr.mul (z i) (QuadPoly.conj rationalRing (z i))) gr.one :=
        gl.trans (QuadPoly.mul_conj rationalRingLaws (z i))
          (And.intro hi (rationalRingLaws.refl rationalRing.zero))
      have reverse : gr.eqv (z j) (z i) :=
        gl.trans (gl.symm (gl.one_mul (z j)))
          (gl.trans
            (gl.mul_congr (gl.symm unitProduct) (gl.refl (z j)))
            (gl.trans (gl.mul_assoc (z i) (QuadPoly.conj rationalRing (z i)) (z j))
              (gl.trans (gl.mul_congr (gl.refl (z i)) relativeOne) (gl.mul_one (z i)))))
      gl.symm reverse)
    (fun h => rationalRingLaws.trans (kernel_congr_diagonal n z i j h)
      (RationalLaurentKernelGeometry.kernel_diagonal n z i hi))

end Omega.LagrangeSchur.RationalLaurentKernelSeparation
