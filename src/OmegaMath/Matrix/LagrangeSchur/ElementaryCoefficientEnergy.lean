/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.ElementaryCoefficientBound
public import OmegaMath.Algebra.BigOperators.BinomialSquareSum
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

The non-leading coefficient energy of finitely many unit roots is bounded by
choose(2m,m)-1. Finite inequalities are summed through the public nonnegative-gap
interface, and the central square sum is the proved telescoping identity.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryCoefficientEnergy

private theorem sum_le_sum (a b : Nat → FiniteRatio)
    (h : ∀ j, (a j).Le (b j)) (k : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add a k).Le
      (sumRange FiniteRatio.zero FiniteRatio.add b k) :=
  have nonnegative : RatioNonneg
      (sumRange FiniteRatio.zero FiniteRatio.add (fun j => (b j).sub (a j)) k) :=
    Nat.rec (motive := fun k => RatioNonneg
      (sumRange FiniteRatio.zero FiniteRatio.add (fun j => (b j).sub (a j)) k))
      (Int.NonNeg.mk Nat.zero)
      (fun j ih => ratio_nonneg_add _ _ ih ((ratio_le_iff_nonneg_sub (a j) (b j)).mp (h j))) k
  ratio_le_of_gap (sumRange FiniteRatio.zero FiniteRatio.add a k)
    (sumRange FiniteRatio.zero FiniteRatio.add b k)
    (sumRange FiniteRatio.zero FiniteRatio.add (fun j => (b j).sub (a j)) k)
    (rationalRingLaws.symm (RangeRing.sum_sub rationalRing rationalRingLaws b a k)) nonnegative

private theorem sum_ofInt (f : Nat → Int) (k : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add (fun j => FiniteRatio.ofInt (f j)) k).Equivalent
      (FiniteRatio.ofInt (sumRange Int.zero Int.add f k)) :=
  Nat.rec (motive := fun k =>
    (sumRange FiniteRatio.zero FiniteRatio.add (fun j => FiniteRatio.ofInt (f j)) k).Equivalent
      (FiniteRatio.ofInt (sumRange Int.zero Int.add f k)))
    (rationalRingLaws.refl FiniteRatio.zero)
    (fun k ih => rationalRingLaws.trans
      (rationalRingLaws.add_congr ih (rationalRingLaws.refl (FiniteRatio.ofInt (f k))))
      (IntRatio.value_add_same (sumRange Int.zero Int.add f k) (f k) Nat.zero.succ)) k

private theorem sum_choose_square (m : Nat) :
    (sumRange FiniteRatio.zero FiniteRatio.add
      (fun j => (FiniteRatio.ofInt (Int.ofNat (Nat.choose m j))).square) m).Equivalent
      (FiniteRatio.ofInt ((Int.ofNat (Nat.choose (m.add m) m)).sub Int.one)) :=
  let f := fun j => Int.square (Int.ofNat (Nat.choose m j))
  have castSum :
      (sumRange FiniteRatio.zero FiniteRatio.add
        (fun j => (FiniteRatio.ofInt (Int.ofNat (Nat.choose m j))).square) m).Equivalent
        (FiniteRatio.ofInt (sumRange Int.zero Int.add f m)) :=
    rationalRingLaws.trans
      (RangeRing.sum_congr rationalRing rationalRingLaws _ (fun j => FiniteRatio.ofInt (f j))
        (fun j => rationalRingLaws.refl (FiniteRatio.ofInt (f j))) m)
      (sum_ofInt f m)
  Eq.subst (motive := fun z : Int =>
    (sumRange FiniteRatio.zero FiniteRatio.add
      (fun j => (FiniteRatio.ofInt (Int.ofNat (Nat.choose m j))).square) m).Equivalent
      (FiniteRatio.ofInt z)) (BinomialSquareSum.sum_square_drop_last m) castSum

/-- No distinctness or positive root-count premise is needed; the leading coefficient is excluded. -/
theorem coefficient_energy (roots : Sequence (RatQuadPoly Int.zero Int.one.neg))
    (hroots : Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one) roots) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    let m := Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) roots
    (sumRange FiniteRatio.zero FiniteRatio.add
      (fun j => QuadPoly.norm rationalRing (ElementaryCoefficientTerms.coefficient gr roots j)) m).Le
      (FiniteRatio.ofInt ((Int.ofNat (Nat.choose (m.add m) m)).sub Int.one)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let m := Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) roots
  let a := fun j => QuadPoly.norm rationalRing (ElementaryCoefficientTerms.coefficient gr roots j)
  let b := fun j => (FiniteRatio.ofInt (Int.ofNat (Nat.choose m j))).square
  let lower := sumRange FiniteRatio.zero FiniteRatio.add a m
  let upper := sumRange FiniteRatio.zero FiniteRatio.add b m
  let result := FiniteRatio.ofInt ((Int.ofNat (Nat.choose (m.add m) m)).sub Int.one)
  have summed : lower.Le upper :=
    sum_le_sum a b (fun j => ElementaryCoefficientBound.coefficient_norm_le_choose_square roots hroots j) m
  have nonnegative : RatioNonneg (upper.sub lower) :=
    (ratio_le_iff_nonneg_sub lower upper).mp summed
  have boundEq : upper.Equivalent result := sum_choose_square m
  ratio_le_of_gap lower result (upper.sub lower)
    (rationalRingLaws.sub_congr (rationalRingLaws.symm boundEq) (rationalRingLaws.refl lower)) nonnegative

end Omega.LagrangeSchur.ElementaryCoefficientEnergy
