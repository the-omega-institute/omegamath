/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentNormalizedKernel
public import OmegaMath.Matrix.LagrangeSchur.RationalUnitPowerDistance

/-!
Omega original.

Exact pointwise norm identities for the actual normalized Laurent kernel.
Only the two sampled nodes are required unit. The relative node is
conj(z_i)*z_j, and all bands are existing finite sums over powers1 throughm.
No Gram positivity or prospective kernel range conclusion is assumed.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentKernelNormIdentities

open Polynomial

abbrev relativeNode (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat) :
    RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.mul rationalRing (QuadPoly.conj rationalRing (z i)) (z j)

abbrev minusBand (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i j : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add
    (fun h => QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
        (QuadPoly.pow rationalRing (relativeNode z i j) h.succ))) m

abbrev plusBand (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i j : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add
    (fun h => QuadPoly.norm rationalRing
      (QuadPoly.add rationalRing (QuadPoly.one rationalRing)
        (QuadPoly.pow rationalRing (relativeNode z i j) h.succ))) m

private theorem norm_conjugate (x : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing x)).Equivalent
      (QuadPoly.norm rationalRing x) :=
  let vars := Variables.cons x.scalar (.cons x.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.conj rationalRing x))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.add e0 (.mul .zero e1)).square (Expr.neg e1).square)
        (.add e0.square e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws x)))

/-- Two unit sampled nodes give the actual unit relative node. -/
theorem relative_node_unit (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing (relativeNode z i j)).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans
    (QuadPoly.norm_mul rationalRingLaws (QuadPoly.conj rationalRing (z i)) (z j))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.trans (norm_conjugate (z i)) hi) hj)
      (rationalRingLaws.one_mul FiniteRatio.one))

private theorem conjugate_one :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.one rationalRing) :
        RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.one rationalRing) :=
  And.intro
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl rationalRing.one)
        (rationalRingLaws.zero_mul rationalRing.zero))
      (rationalRingLaws.add_zero rationalRing.one))
    rationalRingLaws.neg_zero

private theorem conjugate_power (x : RatQuadPoly Int.zero Int.one.neg) (h : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing x h))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing x) h) :=
  Nat.rec (motive := fun h =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing x h))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing x) h))
    conjugate_one
    (fun h ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.conj_mul rationalRingLaws x (QuadPoly.pow rationalRing x h))
      (QuadPoly.mul_congr rationalRingLaws
        (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing x)) ih)) h

private theorem unit_minus_norm (x : RatQuadPoly Int.zero Int.one.neg)
    (hx : (QuadPoly.norm rationalRing x).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) x)).Equivalent
      (rationalRing.two.sub (x.scalar.add (QuadPoly.conj rationalRing x).scalar)) :=
  let vars := Variables.cons x.scalar (.cons x.linear (Variables.nil rationalRing))
  have expanded :
      (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) x)).Equivalent
        ((FiniteRatio.one.add (QuadPoly.norm rationalRing x)).sub
          (x.scalar.add (QuadPoly.conj rationalRing x).scalar)) :=
    rationalRingLaws.trans
      (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws
        (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) x))
      (rationalRingLaws.trans
        (prove rationalRing rationalRingLaws vars
          (.add (Expr.sub .one e0).square (Expr.sub .zero e1).square)
          (.sub (.add .one (.add e0.square e1.square))
            (.add e0 (.add e0 (.mul .zero e1)))) rfl)
        (rationalRingLaws.sub_congr
          (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one)
            (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws x)))
          (rationalRingLaws.refl (x.scalar.add (QuadPoly.conj rationalRing x).scalar))))
  rationalRingLaws.trans expanded
    (rationalRingLaws.sub_congr
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) hx)
      (rationalRingLaws.refl (x.scalar.add (QuadPoly.conj rationalRing x).scalar)))

private theorem unit_plus_norm (x : RatQuadPoly Int.zero Int.one.neg)
    (hx : (QuadPoly.norm rationalRing x).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing (QuadPoly.add rationalRing (QuadPoly.one rationalRing) x)).Equivalent
      (rationalRing.two.add (x.scalar.add (QuadPoly.conj rationalRing x).scalar)) :=
  let vars := Variables.cons x.scalar (.cons x.linear (Variables.nil rationalRing))
  have expanded :
      (QuadPoly.norm rationalRing (QuadPoly.add rationalRing (QuadPoly.one rationalRing) x)).Equivalent
        ((FiniteRatio.one.add (QuadPoly.norm rationalRing x)).add
          (x.scalar.add (QuadPoly.conj rationalRing x).scalar)) :=
    rationalRingLaws.trans
      (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws
        (QuadPoly.add rationalRing (QuadPoly.one rationalRing) x))
      (rationalRingLaws.trans
        (prove rationalRing rationalRingLaws vars
          (.add (Expr.add .one e0).square (Expr.add .zero e1).square)
          (.add (.add .one (.add e0.square e1.square))
            (.add e0 (.add e0 (.mul .zero e1)))) rfl)
        (rationalRingLaws.add_congr
          (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one)
            (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws x)))
          (rationalRingLaws.refl (x.scalar.add (QuadPoly.conj rationalRing x).scalar))))
  rationalRingLaws.trans expanded
    (rationalRingLaws.add_congr
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) hx)
      (rationalRingLaws.refl (x.scalar.add (QuadPoly.conj rationalRing x).scalar)))

/-- The minus distance of a mode is exactly two minus the actual positive/negative pair. -/
theorem mode_minus_norm (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j h : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
      (QuadPoly.pow rationalRing (relativeNode z i j) h))).Equivalent
      (rationalRing.two.sub
        ((RationalLaurentGramEnergy.positiveKernel z h i j).add
          (RationalLaurentGramEnergy.negativeKernel z h i j))) :=
  let q := relativeNode z i j
  let p := QuadPoly.pow rationalRing q h
  rationalRingLaws.trans
    (unit_minus_norm p
      (RationalUnitPowerDistance.power_norm_one q (relative_node_unit z i j hi hj) h))
    (rationalRingLaws.sub_congr (rationalRingLaws.refl rationalRing.two)
      (rationalRingLaws.add_congr (rationalRingLaws.refl p.scalar)
        (conjugate_power q h).left))

/-- The plus norm of a mode is exactly two plus the same actual mode pair. -/
theorem mode_plus_norm (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j h : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (QuadPoly.norm rationalRing (QuadPoly.add rationalRing (QuadPoly.one rationalRing)
      (QuadPoly.pow rationalRing (relativeNode z i j) h))).Equivalent
      (rationalRing.two.add
        ((RationalLaurentGramEnergy.positiveKernel z h i j).add
          (RationalLaurentGramEnergy.negativeKernel z h i j))) :=
  let q := relativeNode z i j
  let p := QuadPoly.pow rationalRing q h
  rationalRingLaws.trans
    (unit_plus_norm p
      (RationalUnitPowerDistance.power_norm_one q (relative_node_unit z i j hi hj) h))
    (rationalRingLaws.add_congr (rationalRingLaws.refl rationalRing.two)
      (rationalRingLaws.add_congr (rationalRingLaws.refl p.scalar)
        (conjugate_power q h).left))

private theorem sum_constant (a : FiniteRatio) (m : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add (fun _ => a) m).Equivalent
      (a.mul (FiniteRatio.ofInt (Int.ofNat m))) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws (fun _ => a)
      (fun _ => FiniteRatio.one.mul a) (fun _ => rationalRingLaws.symm (rationalRingLaws.one_mul a)) m)
    (rationalRingLaws.trans
      (RangeRing.sum_mul_right rationalRing rationalRingLaws (fun _ => FiniteRatio.one) a m)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (RationalUnitPowerDistance.sum_ones m) (rationalRingLaws.refl a))
        (rationalRingLaws.mul_comm (FiniteRatio.ofInt (Int.ofNat m)) a)))

theorem minus_band_eq (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (minusBand z m i j).Equivalent
      ((rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat m))).sub
        (RationalLaurentGramEnergy.bandKernel z m i j)) :=
  let f : Nat → FiniteRatio := fun t =>
    (RationalLaurentGramEnergy.positiveKernel z t.succ i j).add
      (RationalLaurentGramEnergy.negativeKernel z t.succ i j)
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun t => mode_minus_norm z i j t.succ hi hj) m)
    (rationalRingLaws.trans
      (RangeRing.sum_sub rationalRing rationalRingLaws (fun _ => rationalRing.two) f m)
      (rationalRingLaws.sub_congr (sum_constant rationalRing.two m)
        (rationalRingLaws.refl (RationalLaurentGramEnergy.bandKernel z m i j))))

theorem plus_band_eq (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (plusBand z m i j).Equivalent
      ((rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat m))).add
        (RationalLaurentGramEnergy.bandKernel z m i j)) :=
  let f : Nat → FiniteRatio := fun t =>
    (RationalLaurentGramEnergy.positiveKernel z t.succ i j).add
      (RationalLaurentGramEnergy.negativeKernel z t.succ i j)
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun t => mode_plus_norm z i j t.succ hi hj) m)
    (rationalRingLaws.trans
      (RangeRing.sum_add rationalRing rationalRingLaws (fun _ => rationalRing.two) f m)
      (rationalRingLaws.add_congr (sum_constant rationalRing.two m)
        (rationalRingLaws.refl (RationalLaurentGramEnergy.bandKernel z m i j))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_eq_two_add_two :
    (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).Equivalent
      (rationalRing.two.add rationalRing.two) := rfl

private theorem denominator_as_two_bands (n : Nat) :
    (RationalLaurentParameters.normalizationDenominator n).Equivalent
      ((rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat n.succ))).add
        (rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat n.succ)))) :=
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr four_eq_two_add_two
      (rationalRingLaws.refl (FiniteRatio.ofInt (Int.ofNat n.succ))))
    (rationalRingLaws.add_mul rationalRing.two rationalRing.two
      (FiniteRatio.ofInt (Int.ofNat n.succ)))

/-- The actual raw kernel is the finite plus-norm sum plus the highest minus norm. -/
theorem raw_lower_sos (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (RationalLaurentGramEnergy.laurentKernel
      (RationalLaurentParameters.leadingCoefficient n) (RationalLaurentParameters.epsilon n)
      z n.succ i j).Equivalent
      ((plusBand z n.succ i j).add
        ((RationalLaurentParameters.epsilon n).mul
          (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
            (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))))) :=
  let s := rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat n.succ))
  let b := RationalLaurentGramEnergy.bandKernel z n.succ i j
  let e := RationalLaurentParameters.epsilon n
  let h := (RationalLaurentGramEnergy.positiveKernel z n.succ.succ i j).add
    (RationalLaurentGramEnergy.negativeKernel z n.succ.succ i j)
  have algebra :
      (RationalLaurentGramEnergy.laurentKernel
        (RationalLaurentParameters.leadingCoefficient n) e z n.succ i j).Equivalent
      ((s.add b).add (e.mul (rationalRing.two.sub h))) :=
    let vars := Variables.cons s (.cons b (.cons e (.cons h (Variables.nil rationalRing))))
    prove rationalRing rationalRingLaws vars
      (.sub (.add (.add e0 (.mul .two e2)) e1) (.mul e2 e3))
      (.add (.add e0 e1) (.mul e2 (.sub .two e3))) rfl
  rationalRingLaws.trans algebra
    (rationalRingLaws.symm
      (rationalRingLaws.add_congr (plus_band_eq z n.succ i j hi hj)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl e)
          (mode_minus_norm z i j n.succ.succ hi hj))))

/-- The actual normalization denominator minus the raw kernel is the minus-norm defect. -/
theorem denominator_sub_raw (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    ((RationalLaurentParameters.normalizationDenominator n).sub
      (RationalLaurentGramEnergy.laurentKernel
        (RationalLaurentParameters.leadingCoefficient n) (RationalLaurentParameters.epsilon n)
        z n.succ i j)).Equivalent
      ((minusBand z n.succ i j).sub
        ((RationalLaurentParameters.epsilon n).mul
          (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
            (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ))))) :=
  let s := rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat n.succ))
  let b := RationalLaurentGramEnergy.bandKernel z n.succ i j
  let e := RationalLaurentParameters.epsilon n
  let h := (RationalLaurentGramEnergy.positiveKernel z n.succ.succ i j).add
    (RationalLaurentGramEnergy.negativeKernel z n.succ.succ i j)
  let raw := RationalLaurentGramEnergy.laurentKernel
    (RationalLaurentParameters.leadingCoefficient n) e z n.succ i j
  have algebra :
      ((RationalLaurentParameters.normalizationDenominator n).sub raw).Equivalent
        ((s.sub b).sub (e.mul (rationalRing.two.sub h))) :=
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr (denominator_as_two_bands n) (rationalRingLaws.refl raw))
      (let vars := Variables.cons s (.cons b (.cons e (.cons h (Variables.nil rationalRing))))
       prove rationalRing rationalRingLaws vars
         (.sub (.add e0 e0)
           (.sub (.add (.add e0 (.mul .two e2)) e1) (.mul e2 e3)))
         (.sub (.sub e0 e1) (.mul e2 (.sub .two e3))) rfl)
  rationalRingLaws.trans algebra
    (rationalRingLaws.symm
      (rationalRingLaws.sub_congr (minus_band_eq z n.succ i j hi hj)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl e)
          (mode_minus_norm z i j n.succ.succ hi hj))))

/-- Exact one-minus-kernel identity at the actual parameters, with no target bound assumed. -/
theorem one_sub_kernel (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg) (i j : Nat)
    (hi : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one)
    (hj : (QuadPoly.norm rationalRing (z j)).Equivalent FiniteRatio.one) :
    (FiniteRatio.one.sub (RationalLaurentNormalizedKernel.kernel n z i j)).Equivalent
      ((RationalLaurentParameters.normalizationDenominator n).inv.mul
        ((minusBand z n.succ i j).sub
          ((RationalLaurentParameters.epsilon n).mul
            (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing)
              (QuadPoly.pow rationalRing (relativeNode z i j) n.succ.succ)))))) :=
  let d := RationalLaurentParameters.normalizationDenominator n
  let raw := RationalLaurentGramEnergy.laurentKernel
    (RationalLaurentParameters.leadingCoefficient n) (RationalLaurentParameters.epsilon n)
    z n.succ i j
  have cancellation : (d.mul d.inv).Equivalent FiniteRatio.one :=
    FiniteRatio.mul_inv_cancel d
      (ratio_positive_num_ne_zero d (RationalLaurentParameters.normalization_denominator_positive n))
  have oneAsProduct : FiniteRatio.one.Equivalent (d.inv.mul d) :=
    rationalRingLaws.symm
      (rationalRingLaws.trans (rationalRingLaws.mul_comm d.inv d) cancellation)
  have distribute :
      ((d.inv.mul d).sub (d.inv.mul raw)).Equivalent (d.inv.mul (d.sub raw)) :=
    let vars := Variables.cons d.inv (.cons d (.cons raw (Variables.nil rationalRing)))
    prove rationalRing rationalRingLaws vars
      (.sub (.mul e0 e1) (.mul e0 e2)) (.mul e0 (.sub e1 e2)) rfl
  rationalRingLaws.trans
    (rationalRingLaws.sub_congr oneAsProduct
      (rationalRingLaws.refl (RationalLaurentNormalizedKernel.kernel n z i j)))
    (rationalRingLaws.trans distribute
      (rationalRingLaws.mul_congr (rationalRingLaws.refl d.inv)
        (denominator_sub_raw n z i j hi hj)))

end Omega.LagrangeSchur.RationalLaurentKernelNormIdentities
