/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.ElementaryMomentRecurrence
public import OmegaMath.Matrix.LagrangeSchur.RangeComplexCauchy
public import OmegaMath.Matrix.LagrangeSchur.ElementaryCoefficientEnergy
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

A one-sided shifted moment bound for finitely many unit nodes and arbitrary
rational-complex weights. The canonical norm is squared modulus.
The bound combines the actual moment recurrence, complex Cauchy, and the
non-leading coefficient energy. No negative-index moment or conjugacy premise
on the weights is introduced, and no comparison of different root counts is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryMomentBound

open Polynomial

private theorem norm_neg (z : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.neg rationalRing z)).Equivalent
      (QuadPoly.norm rationalRing z) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.neg rationalRing z))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.neg e0).square (Expr.neg e1).square)
        (.add e0.square e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)))

private theorem norm_eq_of_add_zero (a b : RatQuadPoly Int.zero Int.one.neg)
    (h : QuadPoly.Equivalent rationalRing (QuadPoly.add rationalRing a b)
      (QuadPoly.zero rationalRing)) :
    (QuadPoly.norm rationalRing a).Equivalent (QuadPoly.norm rationalRing b) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let vars := Variables.cons a (.cons b (Variables.nil gr))
  have isolate : gr.eqv a (gr.sub (gr.add a b) b) :=
    prove gr gl vars e0 (.sub (.add e0 e1) e1) rfl
  have zeroSub : gr.eqv (gr.sub gr.zero b) (gr.neg b) :=
    prove gr gl vars (.sub .zero e1) (.neg e1) rfl
  have opposite : gr.eqv a (gr.neg b) :=
    gl.trans isolate (gl.trans (gl.sub_congr h (gl.refl b)) zeroSub)
  rationalRingLaws.trans (QuadPoly.norm_congr rationalRingLaws opposite) (norm_neg b)

/-- Four variables: coefficient bound, coefficient energy, moment energy, and target norm. -/
private theorem gap_decomposition (c e s n : FiniteRatio) :
    ((c.mul s).sub n).Equivalent
      (((e.mul s).sub n).add ((c.sub e).mul s)) :=
  let vars := Variables.cons c (.cons e (.cons s (.cons n (Variables.nil rationalRing))))
  prove rationalRing rationalRingLaws vars (.sub (.mul e0 e2) e3)
    (.add (.sub (.mul e1 e2) e3) (.mul (.sub e0 e1) e2)) rfl

/-- Unit nodes give norm(M_(s+m)) <= (choose(2m,m)-1) sum_(j<m) norm(M_(s+j)).
The weights remain arbitrary complex values, including zero; nodes may repeat. -/
theorem moment_norm_bound
    (xs : Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg)))
    (hunit : Sequence.All
      (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one)
      (ElementaryMomentRecurrence.roots xs)) (s : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    let m := Sequence.sum Nat.zero Nat.add
      (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) (ElementaryMomentRecurrence.roots xs)
    (QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr xs (s.add m))).Le
      ((FiniteRatio.ofInt ((Int.ofNat (Nat.choose (m.add m) m)).sub Int.one)).mul
        (sumRange FiniteRatio.zero FiniteRatio.add
          (fun j => QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr xs (s.add j))) m)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let roots := ElementaryMomentRecurrence.roots xs
  let m := Sequence.sum Nat.zero Nat.add (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) roots
  let a := fun j => ElementaryCoefficientTerms.coefficient gr roots j
  let b := fun j => ElementaryMomentRecurrence.moment gr xs (s.add j)
  let top := ElementaryMomentRecurrence.moment gr xs (s.add m)
  let combination := sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun j => QuadPoly.mul rationalRing (a j) (b j)) m
  let e := sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (a j)) m
  let v := sumRange FiniteRatio.zero FiniteRatio.add (fun j => QuadPoly.norm rationalRing (b j)) m
  let c := FiniteRatio.ofInt ((Int.ofNat (Nat.choose (m.add m) m)).sub Int.one)
  let squares := fun j => ((b j).scalar.square).add ((b j).linear.square)
  let vSquares := sumRange FiniteRatio.zero FiniteRatio.add squares m
  have recurrence :
      QuadPoly.Equivalent rationalRing (QuadPoly.add rationalRing top combination)
        (QuadPoly.zero rationalRing) :=
    ElementaryMomentRecurrence.moment_recurrence_shift gr gl xs s
  have normEq : (QuadPoly.norm rationalRing top).Equivalent
      (QuadPoly.norm rationalRing combination) := norm_eq_of_add_zero top combination recurrence
  have cauchy : (QuadPoly.norm rationalRing combination).Le (e.mul v) :=
    RangeComplexCauchy.range_cauchy_schwarz a b m
  have energy : e.Le c := ElementaryCoefficientEnergy.coefficient_energy roots hunit
  have momentSquares : v.Equivalent vSquares :=
    RangeRing.sum_congr rationalRing rationalRingLaws _ squares
      (fun j => ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (b j)) m
  have squaresNonnegative : RatioNonneg vSquares :=
    Nat.rec (motive := fun bound => RatioNonneg
      (sumRange FiniteRatio.zero FiniteRatio.add squares bound))
      (Int.NonNeg.mk Nat.zero)
      (fun j ih => ratio_nonneg_add _ _ ih
        (ratio_nonneg_add _ _ (ratio_nonneg_square (b j).scalar)
          (ratio_nonneg_square (b j).linear))) m
  let gapOne := (e.mul v).sub (QuadPoly.norm rationalRing combination)
  let gapTwo := (c.sub e).mul vSquares
  have gapOneNonnegative : RatioNonneg gapOne :=
    (ratio_le_iff_nonneg_sub (QuadPoly.norm rationalRing combination) (e.mul v)).mp cauchy
  have gapTwoNonnegative : RatioNonneg gapTwo :=
    ratio_nonneg_mul _ _ ((ratio_le_iff_nonneg_sub e c).mp energy) squaresNonnegative
  have gapEq : ((c.mul v).sub (QuadPoly.norm rationalRing top)).Equivalent
      (gapOne.add gapTwo) :=
    rationalRingLaws.trans
      (rationalRingLaws.sub_congr (rationalRingLaws.refl (c.mul v)) normEq)
      (rationalRingLaws.trans (gap_decomposition c e v (QuadPoly.norm rationalRing combination))
        (rationalRingLaws.add_congr (rationalRingLaws.refl gapOne)
          (rationalRingLaws.mul_congr (rationalRingLaws.refl (c.sub e)) momentSquares)))
  ratio_le_of_gap (QuadPoly.norm rationalRing top) (c.mul v) (gapOne.add gapTwo) gapEq
    (ratio_nonneg_add _ _ gapOneNonnegative gapTwoNonnegative)

end Omega.LagrangeSchur.ElementaryMomentBound
