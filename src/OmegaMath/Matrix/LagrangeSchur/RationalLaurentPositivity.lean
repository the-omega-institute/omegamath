/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalRangeMomentBound

/-!
Omega original.

Coefficient-conditional finite Laurent Gram positivity. Real-weight Laurent Gram energy is nonnegative at
an exact padded cutoff. If k=m+1, C=choose(2k,k)-1, sufficient conditions are
epsilon >= 0, A-2 epsilon C >= 0, and 1-epsilon C >= 0.
There is no division, no discarded zeroth moment, and no complex-weight conjugacy
assumption. The result is a real quadratic-form statement, before a separate
real/imaginary extension to complex test weights.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalLaurentPositivity

open Polynomial RationalFiniteGramEnergy RationalLaurentGramEnergy RationalRangeMomentBound

def coefficientBound (k : Nat) : FiniteRatio :=
  FiniteRatio.ofInt ((Int.ofNat (Nat.choose (k.add k) k)).sub Int.one)

def normBand (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n m : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add (fun t =>
    (QuadPoly.norm rationalRing (positiveMoment w z n t.succ)).add
      (QuadPoly.norm rationalRing (negativeMoment w z n t.succ))) m

def squareBand (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg)
    (n m : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add (fun t =>
    (ComplexGram.normSq rationalRing (positiveMoment w z n t.succ)).add
      (ComplexGram.normSq rationalRing (negativeMoment w z n t.succ))) m

private theorem norm_square_nonnegative (z : RatQuadPoly Int.zero Int.one.neg) :
    RatioNonneg (ComplexGram.normSq rationalRing z) :=
  ratio_nonneg_add _ _ (ratio_nonneg_square z.scalar) (ratio_nonneg_square z.linear)

private theorem square_band_nonnegative (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n m : Nat) :
    RatioNonneg (squareBand w z n m) :=
  Nat.rec (motive := fun m => RatioNonneg (squareBand w z n m))
    (Int.NonNeg.mk Nat.zero)
    (fun t ih => ratio_nonneg_add _ _ ih
      (ratio_nonneg_add _ _ (norm_square_nonnegative (positiveMoment w z n t.succ))
        (norm_square_nonnegative (negativeMoment w z n t.succ)))) m

private theorem band_equivalent_squares (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n m : Nat) :
    (normBand w z n m).Equivalent (squareBand w z n m) :=
  RangeRing.sum_congr rationalRing rationalRingLaws _ _ (fun t =>
    rationalRingLaws.add_congr
      (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (positiveMoment w z n t.succ))
      (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (negativeMoment w z n t.succ))) m

private theorem moment_index_congr (f : Nat → RatQuadPoly Int.zero Int.one.neg)
    {i j : Nat} (h : Eq i j) :
    QuadPoly.Equivalent rationalRing (f i) (f j) :=
  Eq.subst (motive := fun index => QuadPoly.Equivalent rationalRing (f i) (f index)) h
    (QuadPoly.refl rationalRingLaws (f i))

private theorem positive_bound_zero_shift (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n)
    (extra k : Nat) (hcount : Eq (n.add extra) k) :
    (QuadPoly.norm rationalRing (positiveMoment w z n k)).Le
      ((coefficientBound k).mul (sumRange FiniteRatio.zero FiniteRatio.add
        (fun j => QuadPoly.norm rationalRing (positiveMoment w z n j)) k)) :=
  le_of_equivalent _ _ _ _
    (QuadPoly.norm_congr rationalRingLaws (moment_index_congr (positiveMoment w z n) (Nat.zero_add k)))
    (rationalRingLaws.mul_congr (rationalRingLaws.refl (coefficientBound k))
      (RangeRing.sum_congr rationalRing rationalRingLaws _ _ (fun j =>
        QuadPoly.norm_congr rationalRingLaws (moment_index_congr (positiveMoment w z n) (Nat.zero_add j))) k))
    (positive_bound_at_count w z n hunit extra k hcount Nat.zero)

private theorem negative_bound_zero_shift (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n)
    (extra k : Nat) (hcount : Eq (n.add extra) k) :
    (QuadPoly.norm rationalRing (negativeMoment w z n k)).Le
      ((coefficientBound k).mul (sumRange FiniteRatio.zero FiniteRatio.add
        (fun j => QuadPoly.norm rationalRing (negativeMoment w z n j)) k)) :=
  le_of_equivalent _ _ _ _
    (QuadPoly.norm_congr rationalRingLaws (moment_index_congr (negativeMoment w z n) (Nat.zero_add k)))
    (rationalRingLaws.mul_congr (rationalRingLaws.refl (coefficientBound k))
      (RangeRing.sum_congr rationalRing rationalRingLaws _ _ (fun j =>
        QuadPoly.norm_congr rationalRingLaws (moment_index_congr (negativeMoment w z n) (Nat.zero_add j))) k))
    (negative_bound_at_count w z n hunit extra k hcount Nat.zero)

private theorem low_sum_split (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n m : Nat) :
    ((sumRange FiniteRatio.zero FiniteRatio.add
      (fun j => QuadPoly.norm rationalRing (positiveMoment w z n j)) m.succ).add
      (sumRange FiniteRatio.zero FiniteRatio.add
        (fun j => QuadPoly.norm rationalRing (negativeMoment w z n j)) m.succ)).Equivalent
      ((rationalRing.two.mul (QuadPoly.norm rationalRing (positiveMoment w z n Nat.zero))).add
        (normBand w z n m)) :=
  let top := QuadPoly.norm rationalRing (positiveMoment w z n Nat.zero)
  let p := sumRange FiniteRatio.zero FiniteRatio.add
    (fun t => QuadPoly.norm rationalRing (positiveMoment w z n t.succ)) m
  let q := sumRange FiniteRatio.zero FiniteRatio.add
    (fun t => QuadPoly.norm rationalRing (negativeMoment w z n t.succ)) m
  let vars := Variables.cons top (.cons p (.cons q (Variables.nil rationalRing)))
  rationalRingLaws.trans
    (rationalRingLaws.add_congr
      (RangeRing.sum_succ_head rationalRing rationalRingLaws
        (fun j => QuadPoly.norm rationalRing (positiveMoment w z n j)) m)
      (RangeRing.sum_succ_head rationalRing rationalRingLaws
        (fun j => QuadPoly.norm rationalRing (negativeMoment w z n j)) m))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (.add e0 e1) (.add e0 e2)) (.add (.mul .two e0) (.add e1 e2)) rfl)
      (rationalRingLaws.add_congr (rationalRingLaws.refl (rationalRing.two.mul top))
        (rationalRingLaws.symm (RangeRing.sum_add rationalRing rationalRingLaws
          (fun t => QuadPoly.norm rationalRing (positiveMoment w z n t.succ))
          (fun t => QuadPoly.norm rationalRing (negativeMoment w z n t.succ)) m))))

private theorem add_gaps (c p q x y : FiniteRatio) :
    (((c.mul p).sub x).add ((c.mul q).sub y)).Equivalent
      ((c.mul (p.add q)).sub (x.add y)) :=
  let vars := Variables.cons c (.cons p (.cons q (.cons x (.cons y (Variables.nil rationalRing)))))
  prove rationalRing rationalRingLaws vars
    (.add (.sub (.mul e0 e1) e3) (.sub (.mul e0 e2) e4))
    (.sub (.mul e0 (.add e1 e2)) (.add e3 e4)) rfl

private theorem energy_as_gap (a e c x b t : FiniteRatio) :
    (((a.mul x).add b).sub (e.mul t)).Equivalent
      ((((a.sub ((rationalRing.two.mul e).mul c)).mul x).add
        ((FiniteRatio.one.sub (e.mul c)).mul b)).add
        (e.mul ((c.mul ((rationalRing.two.mul x).add b)).sub t))) :=
  let vars := Variables.cons a (.cons e (.cons c (.cons x (.cons b (.cons t (Variables.nil rationalRing))))))
  prove rationalRing rationalRingLaws vars
    (.sub (.add (.mul e0 e3) e4) (.mul e1 e5))
    (.add (.add (.mul (.sub e0 (.mul (.mul .two e1) e2)) e3)
      (.mul (.sub .one (.mul e1 e2)) e4))
      (.mul e1 (.sub (.mul e2 (.add (.mul .two e3) e4)) e5))) rfl

/-- Exact finite real quadratic-form positivity, including n=0 and m=0.
The equality n+extra=m+1 is the only node-count restriction. -/
theorem energy_nonnegative (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n m extra : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n)
    (hcount : Eq (n.add extra) m.succ) (a epsilon : FiniteRatio)
    (hepsilon : RatioNonneg epsilon)
    (ha : RatioNonneg (a.sub ((rationalRing.two.mul epsilon).mul (coefficientBound m.succ))))
    (hband : RatioNonneg (FiniteRatio.one.sub (epsilon.mul (coefficientBound m.succ)))) :
    FiniteRatio.zero.Le (energy w (laurentKernel a epsilon z m) n) :=
  let c := coefficientBound m.succ
  let x := QuadPoly.norm rationalRing (positiveMoment w z n Nat.zero)
  let b := normBand w z n m
  let p := sumRange FiniteRatio.zero FiniteRatio.add
    (fun j => QuadPoly.norm rationalRing (positiveMoment w z n j)) m.succ
  let q := sumRange FiniteRatio.zero FiniteRatio.add
    (fun j => QuadPoly.norm rationalRing (negativeMoment w z n j)) m.succ
  let u := QuadPoly.norm rationalRing (positiveMoment w z n m.succ)
  let v := QuadPoly.norm rationalRing (negativeMoment w z n m.succ)
  let gp := (c.mul p).sub u
  let gq := (c.mul q).sub v
  let c0 := a.sub ((rationalRing.two.mul epsilon).mul c)
  let c1 := FiniteRatio.one.sub (epsilon.mul c)
  let sx := ComplexGram.normSq rationalRing (positiveMoment w z n Nat.zero)
  let sb := squareBand w z n m
  let d := ((c0.mul sx).add (c1.mul sb)).add (epsilon.mul (gp.add gq))
  have hp : RatioNonneg gp := (ratio_le_iff_nonneg_sub u (c.mul p)).mp
    (positive_bound_zero_shift w z n hunit extra m.succ hcount)
  have hq : RatioNonneg gq := (ratio_le_iff_nonneg_sub v (c.mul q)).mp
    (negative_bound_zero_shift w z n hunit extra m.succ hcount)
  have gapEq : (gp.add gq).Equivalent ((c.mul ((rationalRing.two.mul x).add b)).sub (u.add v)) :=
    rationalRingLaws.trans (add_gaps c p q u v)
      (rationalRingLaws.sub_congr
        (rationalRingLaws.mul_congr (rationalRingLaws.refl c) (low_sum_split w z n m))
        (rationalRingLaws.refl (u.add v)))
  have decomposition : (energy w (laurentKernel a epsilon z m) n).Equivalent
      (((c0.mul x).add (c1.mul b)).add (epsilon.mul (gp.add gq))) :=
    rationalRingLaws.trans (laurent_energy w z n m a epsilon)
      (rationalRingLaws.trans (energy_as_gap a epsilon c x b (u.add v))
        (rationalRingLaws.add_congr (rationalRingLaws.refl ((c0.mul x).add (c1.mul b)))
          (rationalRingLaws.mul_congr (rationalRingLaws.refl epsilon) (rationalRingLaws.symm gapEq))))
  have energyEq : (energy w (laurentKernel a epsilon z m) n).Equivalent d :=
    rationalRingLaws.trans decomposition
      (rationalRingLaws.add_congr
        (rationalRingLaws.add_congr
          (rationalRingLaws.mul_congr (rationalRingLaws.refl c0)
            (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (positiveMoment w z n Nat.zero)))
          (rationalRingLaws.mul_congr (rationalRingLaws.refl c1) (band_equivalent_squares w z n m)))
        (rationalRingLaws.refl (epsilon.mul (gp.add gq))))
  have nonnegative : RatioNonneg d :=
    ratio_nonneg_add _ _
      (ratio_nonneg_add _ _
        (ratio_nonneg_mul _ _ ha (norm_square_nonnegative (positiveMoment w z n Nat.zero)))
        (ratio_nonneg_mul _ _ hband (square_band_nonnegative w z n m)))
      (ratio_nonneg_mul _ _ hepsilon (ratio_nonneg_add _ _ hp hq))
  ratio_le_of_gap FiniteRatio.zero (energy w (laurentKernel a epsilon z m) n) d
    (rationalRingLaws.trans
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr
          (rationalRingLaws.refl (energy w (laurentKernel a epsilon z m) n)) rationalRingLaws.neg_zero)
        (rationalRingLaws.add_zero (energy w (laurentKernel a epsilon z m) n))) energyEq) nonnegative

end Omega.LagrangeSchur.RationalLaurentPositivity
