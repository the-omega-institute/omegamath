/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentNormalizedKernel
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyConjugateMoments

/-!
Omega original.

Symmetry and unit diagonal of the existing normalized Laurent kernel.
Symmetry holds for arbitrary existing rational complex nodes. The diagonal
theorem assumes only that the node at the displayed index has norm one.
The actual band has n+1 terms and the actual denominator is 4(n+1).
No alternate kernel, unit carrier, positivity premise, or PSD premise is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentKernelGeometry

open Polynomial RationalLaurentGramEnergy

private theorem power_congr {a b : RatQuadPoly Int.zero Int.one.neg}
    (h : QuadPoly.Equivalent rationalRing a b) (k : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.pow rationalRing a k)
      (QuadPoly.pow rationalRing b k) :=
  Nat.rec (motive := fun k => QuadPoly.Equivalent rationalRing
    (QuadPoly.pow rationalRing a k) (QuadPoly.pow rationalRing b k))
    (QuadPoly.refl rationalRingLaws (QuadPoly.one rationalRing))
    (fun _ ih => QuadPoly.mul_congr rationalRingLaws h ih) k

private theorem power_one (k : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.pow rationalRing (QuadPoly.one rationalRing) k : RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.one rationalRing) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  Nat.rec (motive := fun k => gr.eqv (gr.powNat gr.one k) gr.one)
    (gl.refl gr.one)
    (fun _ ih => gl.trans (gl.mul_congr (gl.refl gr.one) ih) (gl.one_mul gr.one)) k

/-- Conjugation preserves the real coordinate up to the existing equivalence. -/
theorem conjugate_scalar (a : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.conj rationalRing a).scalar.Equivalent a.scalar :=
  rationalRingLaws.trans
    (rationalRingLaws.add_congr (rationalRingLaws.refl a.scalar)
      (rationalRingLaws.zero_mul a.linear))
    (rationalRingLaws.add_zero a.scalar)

/-- Existing public conjugate-power compatibility supplies the real-coordinate bridge. -/
theorem power_conjugate_scalar (a : RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing a) k).scalar.Equivalent
      (QuadPoly.pow rationalRing a k).scalar :=
  rationalRingLaws.trans
    (rationalRingLaws.symm (RationalCayleyConjugateMoments.conj_pow a k).left)
    (conjugate_scalar (QuadPoly.pow rationalRing a k))

/-- Reversing the pair conjugates its actual complex inner product. -/
theorem conjugate_inner_swap (a b : RatQuadPoly Int.zero Int.one.neg) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing a) b))
      (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing b) a) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  gl.trans (QuadPoly.conj_mul rationalRingLaws (QuadPoly.conj rationalRing a) b)
    (gl.trans
      (gl.mul_congr (QuadPoly.conj_conj rationalRingLaws a)
        (gl.refl (QuadPoly.conj rationalRing b)))
      (gl.mul_comm a (QuadPoly.conj rationalRing b)))

/-- The displayed negative kernel is equivalent to the positive real-coordinate kernel. -/
theorem negative_kernel_eq_positive (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (h i j : Nat) :
    (negativeKernel z h i j).Equivalent (positiveKernel z h i j) :=
  power_conjugate_scalar (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing (z i)) (z j)) h

theorem positive_kernel_symmetric (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (h i j : Nat) :
    (positiveKernel z h i j).Equivalent (positiveKernel z h j i) :=
  rationalRingLaws.trans (rationalRingLaws.symm (negative_kernel_eq_positive z h i j))
    (power_congr (conjugate_inner_swap (z i) (z j)) h).left

theorem negative_kernel_symmetric (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (h i j : Nat) :
    (negativeKernel z h i j).Equivalent (negativeKernel z h j i) :=
  rationalRingLaws.trans (negative_kernel_eq_positive z h i j)
    (rationalRingLaws.trans (positive_kernel_symmetric z h i j)
      (rationalRingLaws.symm (negative_kernel_eq_positive z h j i)))

theorem band_kernel_symmetric (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (m i j : Nat) :
    (bandKernel z m i j).Equivalent (bandKernel z m j i) :=
  RangeRing.sum_congr rationalRing rationalRingLaws _ _ (fun t =>
    rationalRingLaws.add_congr (positive_kernel_symmetric z t.succ i j)
      (negative_kernel_symmetric z t.succ i j)) m

theorem laurent_kernel_symmetric (A epsilon : FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i j : Nat) :
    (laurentKernel A epsilon z m i j).Equivalent (laurentKernel A epsilon z m j i) :=
  rationalRingLaws.sub_congr
    (rationalRingLaws.add_congr (rationalRingLaws.refl A) (band_kernel_symmetric z m i j))
    (rationalRingLaws.mul_congr (rationalRingLaws.refl epsilon)
      (rationalRingLaws.add_congr (positive_kernel_symmetric z m.succ i j)
        (negative_kernel_symmetric z m.succ i j)))

/-- Symmetry of the actual existing normalized kernel; no node is assumed unit. -/
theorem kernel_symmetric (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (i j : Nat) :
    (RationalLaurentNormalizedKernel.kernel n z i j).Equivalent
      (RationalLaurentNormalizedKernel.kernel n z j i) :=
  rationalRingLaws.mul_congr
    (rationalRingLaws.refl (RationalLaurentParameters.normalizationDenominator n).inv)
    (laurent_kernel_symmetric (RationalLaurentParameters.leadingCoefficient n)
      (RationalLaurentParameters.epsilon n) z n.succ i j)

private theorem unit_inner_one (a : RatQuadPoly Int.zero Int.one.neg)
    (ha : (QuadPoly.norm rationalRing a).Equivalent FiniteRatio.one) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (QuadPoly.conj rationalRing a) a) (QuadPoly.one rationalRing) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  gl.trans (gl.mul_comm (QuadPoly.conj rationalRing a) a)
    (gl.trans (QuadPoly.mul_conj rationalRingLaws a)
      (And.intro ha (rationalRingLaws.refl rationalRing.zero)))

theorem positive_kernel_diagonal (z : Nat → RatQuadPoly Int.zero Int.one.neg) (h i : Nat)
    (hz : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) :
    (positiveKernel z h i i).Equivalent FiniteRatio.one :=
  (QuadPoly.trans rationalRingLaws (power_congr (unit_inner_one (z i) hz) h) (power_one h)).left

theorem negative_kernel_diagonal (z : Nat → RatQuadPoly Int.zero Int.one.neg) (h i : Nat)
    (hz : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) :
    (negativeKernel z h i i).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans (negative_kernel_eq_positive z h i i)
    (positive_kernel_diagonal z h i hz)

private theorem count_succ (m : Nat) :
    (FiniteRatio.ofInt (Int.ofNat m.succ)).Equivalent
      ((FiniteRatio.ofInt (Int.ofNat m)).add FiniteRatio.one) :=
  have cast : Eq (Int.ofNat m.succ) ((Int.ofNat m).add Int.one) :=
    (congrArg Int.ofNat (Nat.add_one m).symm).trans (Int.natCast_add_one m)
  Eq.subst (motive := fun value : Int => (FiniteRatio.ofInt value).Equivalent
    ((FiniteRatio.ofInt (Int.ofNat m)).add FiniteRatio.one)) cast.symm
    (rationalRingLaws.symm (IntRatio.value_add_same (Int.ofNat m) Int.one Nat.zero.succ))

private theorem sum_two (m : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add (fun _ => rationalRing.two) m).Equivalent
      (rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat m))) :=
  Nat.rec (motive := fun m =>
    (sumRange FiniteRatio.zero FiniteRatio.add (fun _ => rationalRing.two) m).Equivalent
      (rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat m))))
    (rationalRingLaws.symm (rationalRingLaws.mul_zero rationalRing.two))
    (fun m ih =>
      let count := FiniteRatio.ofInt (Int.ofNat m)
      let vars := Variables.cons count (Variables.nil rationalRing)
      rationalRingLaws.trans
        (rationalRingLaws.add_congr ih (rationalRingLaws.refl rationalRing.two))
        (rationalRingLaws.trans
          (prove rationalRing rationalRingLaws vars
            (.add (.mul .two e0) .two) (.mul .two (.add e0 .one)) rfl)
          (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.two)
            (rationalRingLaws.symm (count_succ m))))) m

/-- An m-term diagonal band is exactly 2m, including the empty band. -/
theorem band_kernel_diagonal (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i : Nat)
    (hz : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) :
    (bandKernel z m i i).Equivalent (rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat m))) :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ (fun _ => rationalRing.two)
      (fun t => rationalRingLaws.add_congr (positive_kernel_diagonal z t.succ i hz)
        (negative_kernel_diagonal z t.succ i hz)) m)
    (sum_two m)

/-- The raw diagonal is A+2m-2epsilon, without dividing or requiring m positive. -/
theorem laurent_kernel_diagonal (A epsilon : FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (m i : Nat)
    (hz : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) :
    (laurentKernel A epsilon z m i i).Equivalent
      ((A.add (rationalRing.two.mul (FiniteRatio.ofInt (Int.ofNat m)))).sub
        (epsilon.mul rationalRing.two)) :=
  rationalRingLaws.sub_congr
    (rationalRingLaws.add_congr (rationalRingLaws.refl A) (band_kernel_diagonal z m i hz))
    (rationalRingLaws.mul_congr (rationalRingLaws.refl epsilon)
      (rationalRingLaws.add_congr (positive_kernel_diagonal z m.succ i hz)
        (negative_kernel_diagonal z m.succ i hz)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem four_eq_two_square :
    (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ)).Equivalent
      rationalRing.two.square := rfl

/-- The actual parameters at m=n+1 make the raw diagonal the actual 4(n+1). -/
theorem concrete_laurent_diagonal (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (i : Nat) (hz : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) :
    (laurentKernel (RationalLaurentParameters.leadingCoefficient n)
      (RationalLaurentParameters.epsilon n) z n.succ i i).Equivalent
      (RationalLaurentParameters.normalizationDenominator n) :=
  let count := FiniteRatio.ofInt (Int.ofNat n.succ)
  let e := RationalLaurentParameters.epsilon n
  let vars := Variables.cons count (.cons e (Variables.nil rationalRing))
  have arithmetic :
      ((((rationalRing.two.mul count).add (rationalRing.two.mul e)).add
        (rationalRing.two.mul count)).sub (e.mul rationalRing.two)).Equivalent
      (rationalRing.two.square.mul count) :=
    prove rationalRing rationalRingLaws vars
      (.sub (.add (.add (.mul .two e0) (.mul .two e1)) (.mul .two e0)) (.mul e1 .two))
      (.mul (Expr.mul .two .two) e0) rfl
  have denominator : (RationalLaurentParameters.normalizationDenominator n).Equivalent
      (rationalRing.two.square.mul count) :=
    rationalRingLaws.mul_congr four_eq_two_square (rationalRingLaws.refl count)
  rationalRingLaws.trans
    (laurent_kernel_diagonal (RationalLaurentParameters.leadingCoefficient n)
      (RationalLaurentParameters.epsilon n) z n.succ i hz)
    (rationalRingLaws.trans arithmetic (rationalRingLaws.symm denominator))

/-- Unit diagonal of the actual existing normalized kernel, at the displayed node only. -/
theorem kernel_diagonal (n : Nat) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (i : Nat) (hz : (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) :
    (RationalLaurentNormalizedKernel.kernel n z i i).Equivalent FiniteRatio.one :=
  let d := RationalLaurentParameters.normalizationDenominator n
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl d.inv)
      (concrete_laurent_diagonal n z i hz))
    (rationalRingLaws.trans (rationalRingLaws.mul_comm d.inv d)
      (FiniteRatio.mul_inv_cancel d (ratio_positive_num_ne_zero d
        (RationalLaurentParameters.normalization_denominator_positive n))))

end Omega.LagrangeSchur.RationalLaurentKernelGeometry
