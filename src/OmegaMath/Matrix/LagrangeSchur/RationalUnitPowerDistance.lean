/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.BigOperators.PowerGapFactorization
public import OmegaMath.Matrix.LagrangeSchur.RangeComplexCauchy
public import OmegaMath.Matrix.LagrangeSchur.RationalComplexNormOrder

/-!
Omega original.

For an existing rational complex unit z,
norm(1-z^k) <= k^2*norm(1-z), where norm is squared modulus.
The proof uses the generic geometric factorization, finite complex Cauchy,
and a nonnegative rational gap. No real trigonometry, new carrier, inverse,
global kernel PSD assumption, or assumed power-distance bound is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalUnitPowerDistance

open Polynomial

private theorem cast_succ (k : Nat) :
    Eq (Int.ofNat k.succ) ((Int.ofNat k).add Int.one) :=
  (congrArg Int.ofNat (Nat.add_one k).symm).trans (Int.natCast_add_one k)

/-- The existing rational fold of k ones is the ordinary rational natural scalar. -/
theorem sum_ones (k : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add (fun _ => FiniteRatio.one) k).Equivalent
      (FiniteRatio.ofInt (Int.ofNat k)) :=
  Nat.rec (motive := fun k =>
    (sumRange FiniteRatio.zero FiniteRatio.add (fun _ => FiniteRatio.one) k).Equivalent
      (FiniteRatio.ofInt (Int.ofNat k)))
    (rationalRingLaws.refl FiniteRatio.zero)
    (fun k ih => Eq.subst (motive := fun value : Int =>
      (sumRange FiniteRatio.zero FiniteRatio.add (fun _ => FiniteRatio.one) k.succ).Equivalent
        (FiniteRatio.ofInt value)) (cast_succ k).symm
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr ih (rationalRingLaws.refl FiniteRatio.one))
        (IntRatio.value_add_same (Int.ofNat k) Int.one Nat.zero.succ))) k

/-- Every natural power of a unit has canonical norm equivalent to one. -/
theorem power_norm_one (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) (k : Nat) :
    (QuadPoly.norm rationalRing (QuadPoly.pow rationalRing z k)).Equivalent FiniteRatio.one :=
  Nat.rec (motive := fun k =>
    (QuadPoly.norm rationalRing (QuadPoly.pow rationalRing z k)).Equivalent FiniteRatio.one)
    (QuadPoly.norm_one rationalRingLaws)
    (fun k ih => rationalRingLaws.trans
      (QuadPoly.norm_mul rationalRingLaws z (QuadPoly.pow rationalRing z k))
      (rationalRingLaws.trans (rationalRingLaws.mul_congr hz ih)
        (rationalRingLaws.mul_one FiniteRatio.one))) k

/-- The sum of the k unit-power norms is exactly the natural count scalar. -/
theorem power_norm_sum (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) (k : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add
      (fun j => QuadPoly.norm rationalRing (QuadPoly.pow rationalRing z j)) k).Equivalent
        (FiniteRatio.ofInt (Int.ofNat k)) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ (fun _ => FiniteRatio.one)
      (fun j => power_norm_one z hz j) k)
    (sum_ones k)

/-- Finite squared-norm Cauchy applied to the geometric sum; k=0 is included. -/
theorem geometric_sum_norm_bound (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) (k : Nat) :
    (QuadPoly.norm rationalRing
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.pow rationalRing z j) k)).Le
      (FiniteRatio.ofInt (Int.ofNat k)).square :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let f := fun j => QuadPoly.pow rationalRing z j
  let ones : Nat → RatQuadPoly Int.zero Int.one.neg := fun _ => QuadPoly.one rationalRing
  let total := sumRange gr.zero gr.add f k
  let products := sumRange gr.zero gr.add (fun j => gr.mul (ones j) (f j)) k
  let inner := QuadPoly.norm rationalRing products
  let oneNorms := sumRange FiniteRatio.zero FiniteRatio.add
    (fun j => QuadPoly.norm rationalRing (ones j)) k
  let powerNorms := sumRange FiniteRatio.zero FiniteRatio.add
    (fun j => QuadPoly.norm rationalRing (f j)) k
  let count := FiniteRatio.ofInt (Int.ofNat k)
  have sumEq : gr.eqv products total :=
    RangeRing.sum_congr gr gl _ _ (fun j => gl.one_mul (f j)) k
  have normEq : inner.Equivalent (QuadPoly.norm rationalRing total) :=
    QuadPoly.norm_congr rationalRingLaws sumEq
  have onesEq : oneNorms.Equivalent count :=
    rationalRingLaws.trans
      (RangeRing.sum_congr rationalRing rationalRingLaws _ (fun _ => FiniteRatio.one)
        (fun _ => QuadPoly.norm_one rationalRingLaws) k)
      (sum_ones k)
  have productEq : (oneNorms.mul powerNorms).Equivalent count.square :=
    rationalRingLaws.mul_congr onesEq (power_norm_sum z hz k)
  have cauchy : inner.Le (oneNorms.mul powerNorms) :=
    RangeComplexCauchy.range_cauchy_schwarz ones f k
  ratio_le_of_gap (QuadPoly.norm rationalRing total) count.square
    ((oneNorms.mul powerNorms).sub inner)
    (rationalRingLaws.sub_congr (rationalRingLaws.symm productEq) (rationalRingLaws.symm normEq))
    ((ratio_le_iff_nonneg_sub inner (oneNorms.mul powerNorms)).mp cauchy)

/-- The exact geometric norm factorization before applying the scalar inequality. -/
theorem power_difference_norm_factor (z : RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    (QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing z k))).Equivalent
      ((QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z)).mul
        (QuadPoly.norm rationalRing
          (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
            (fun j => QuadPoly.pow rationalRing z j) k))) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  rationalRingLaws.trans
    (QuadPoly.norm_congr rationalRingLaws
      (PowerGapFactorization.one_sub_pow gr (QuadPoly.ringLaws rationalRingLaws) z k))
    (QuadPoly.norm_mul rationalRingLaws
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z)
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.pow rationalRing z j) k))

/-- Canonical squared distance of the kth power is at most k^2 times the original.
No hypothesis excludes k=0 or z equivalent to one. -/
theorem power_difference_norm_bound (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) (k : Nat) :
    (QuadPoly.norm rationalRing
      (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing z k))).Le
      ((FiniteRatio.ofInt (Int.ofNat k)).square.mul
        (QuadPoly.norm rationalRing (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z))) :=
  let base := QuadPoly.sub rationalRing (QuadPoly.one rationalRing) z
  let d := QuadPoly.norm rationalRing base
  let total := sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun j => QuadPoly.pow rationalRing z j) k
  let t := QuadPoly.norm rationalRing total
  let lhs := QuadPoly.norm rationalRing
    (QuadPoly.sub rationalRing (QuadPoly.one rationalRing) (QuadPoly.pow rationalRing z k))
  let c := (FiniteRatio.ofInt (Int.ofNat k)).square
  have factor : lhs.Equivalent (d.mul t) := power_difference_norm_factor z k
  have cauchy : t.Le c := geometric_sum_norm_bound z hz k
  have nonnegative : RatioNonneg (d.mul (c.sub t)) :=
    ratio_nonneg_mul _ _ (RationalComplexNormOrder.norm_nonnegative base)
      ((ratio_le_iff_nonneg_sub t c).mp cauchy)
  have gap : ((c.mul d).sub lhs).Equivalent (d.mul (c.sub t)) :=
    let vars := Variables.cons d (.cons c (.cons t (Variables.nil rationalRing)))
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr (rationalRingLaws.refl (c.mul d)) factor)
      (prove rationalRing rationalRingLaws vars
        (.sub (.mul e1 e0) (.mul e0 e2)) (.mul e0 (.sub e1 e2)) rfl)
  ratio_le_of_gap lhs (c.mul d) (d.mul (c.sub t)) gap nonnegative

end Omega.LagrangeSchur.RationalUnitPowerDistance
