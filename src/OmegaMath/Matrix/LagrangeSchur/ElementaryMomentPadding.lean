/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ElementaryMomentBound
public import OmegaMath.Algebra.BigOperators.RangeRing

/-!
Omega original.

Pad weighted rows by the unit node with zero weight. Every moment is unchanged,
all root norms remain one, and the existing root-position count increases by
the supplied natural extra. Applying the moment bound at this exact count avoids
any comparison between central binomial coefficients of different orders.
No distinctness, nonzero-weight, negative-index, or new carrier assumption is used.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.ElementaryMomentPadding

/-- Each new row has node one and weight zero. -/
def pad (xs : Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg))) :
    Nat → Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg)) :=
  Nat.rec xs (fun _ previous => Sequence.cons
    (CoordinatePair.of (QuadPoly.one rationalRing) (QuadPoly.zero rationalRing)) previous)

private theorem one_add (n : Nat) : Eq (Nat.zero.succ.add n) n.succ :=
  (Nat.succ_add Nat.zero n).trans (congrArg Nat.succ (Nat.zero_add n))

/-- Padding increases the existing natural sum count by exactly extra. -/
theorem roots_count_pad
    (xs : Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg))) (extra : Nat) :
    Eq (Sequence.sum Nat.zero Nat.add
      (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
      (ElementaryMomentRecurrence.roots (pad xs extra)))
      ((Sequence.sum Nat.zero Nat.add
        (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
        (ElementaryMomentRecurrence.roots xs)).add extra) :=
  let m := Sequence.sum Nat.zero Nat.add
    (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ) (ElementaryMomentRecurrence.roots xs)
  Nat.rec (motive := fun extra => Eq (Sequence.sum Nat.zero Nat.add
    (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
    (ElementaryMomentRecurrence.roots (pad xs extra))) (m.add extra))
    (Nat.add_zero m).symm
    (fun n ih =>
      (congrArg (fun count : Nat => Nat.zero.succ.add count) ih).trans
        ((one_add (m.add n)).trans (Nat.add_succ m n).symm)) extra

/-- The dummy root is unit, and all original root positions are retained. -/
theorem roots_unit_pad
    (xs : Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg)))
    (hunit : Sequence.All
      (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one)
      (ElementaryMomentRecurrence.roots xs)) (extra : Nat) :
    Sequence.All (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one)
      (ElementaryMomentRecurrence.roots (pad xs extra)) :=
  Nat.rec (motive := fun extra => Sequence.All
    (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one)
    (ElementaryMomentRecurrence.roots (pad xs extra)))
    hunit
    (fun _ ih => And.intro (QuadPoly.norm_one rationalRingLaws) ih) extra

/-- Every natural-index moment is unchanged, including the zeroth moment. -/
theorem moment_pad
    (xs : Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg))) (extra j : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing (ElementaryMomentRecurrence.moment gr (pad xs extra) j)
      (ElementaryMomentRecurrence.moment gr xs j) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  Nat.rec (motive := fun extra =>
    gr.eqv (ElementaryMomentRecurrence.moment gr (pad xs extra) j)
      (ElementaryMomentRecurrence.moment gr xs j))
    (gl.refl (ElementaryMomentRecurrence.moment gr xs j))
    (fun _ ih =>
      gl.trans (gl.add_congr (gl.zero_mul (gr.powNat gr.one j)) ih)
        (gl.zero_add (ElementaryMomentRecurrence.moment gr xs j))) extra

/-- If the original root count plus extra is k, the bound at k concerns the original moments.
The equality premise is the only count comparison; the dummy weights are exactly zero. -/
theorem moment_norm_bound_at_count
    (xs : Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg)))
    (hunit : Sequence.All
      (fun z => (QuadPoly.norm rationalRing z).Equivalent FiniteRatio.one)
      (ElementaryMomentRecurrence.roots xs)) (extra k : Nat)
    (hcount : Eq ((Sequence.sum Nat.zero Nat.add
      (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
      (ElementaryMomentRecurrence.roots xs)).add extra) k) (s : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    (QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr xs (s.add k))).Le
      ((FiniteRatio.ofInt ((Int.ofNat (Nat.choose (k.add k) k)).sub Int.one)).mul
        (sumRange FiniteRatio.zero FiniteRatio.add
          (fun j => QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr xs (s.add j))) k)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let c := FiniteRatio.ofInt ((Int.ofNat (Nat.choose (k.add k) k)).sub Int.one)
  let paddedTop := QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr (pad xs extra) (s.add k))
  let top := QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr xs (s.add k))
  let paddedEnergy := sumRange FiniteRatio.zero FiniteRatio.add
    (fun j => QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr (pad xs extra) (s.add j))) k
  let energy := sumRange FiniteRatio.zero FiniteRatio.add
    (fun j => QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr xs (s.add j))) k
  have counted : paddedTop.Le (c.mul paddedEnergy) :=
    Eq.subst (motive := fun n =>
      (QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr (pad xs extra) (s.add n))).Le
        ((FiniteRatio.ofInt ((Int.ofNat (Nat.choose (n.add n) n)).sub Int.one)).mul
          (sumRange FiniteRatio.zero FiniteRatio.add
            (fun j => QuadPoly.norm rationalRing (ElementaryMomentRecurrence.moment gr (pad xs extra) (s.add j))) n)))
      ((roots_count_pad xs extra).trans hcount)
      (ElementaryMomentBound.moment_norm_bound (pad xs extra) (roots_unit_pad xs hunit extra) s)
  have topEq : paddedTop.Equivalent top :=
    QuadPoly.norm_congr rationalRingLaws (moment_pad xs extra (s.add k))
  have energyEq : paddedEnergy.Equivalent energy :=
    RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun j => QuadPoly.norm_congr rationalRingLaws (moment_pad xs extra (s.add j))) k
  have boundEq : (c.mul paddedEnergy).Equivalent (c.mul energy) :=
    rationalRingLaws.mul_congr (rationalRingLaws.refl c) energyEq
  let gap := (c.mul paddedEnergy).sub paddedTop
  ratio_le_of_gap top (c.mul energy) gap
    (rationalRingLaws.sub_congr (rationalRingLaws.symm boundEq) (rationalRingLaws.symm topEq))
    ((ratio_le_iff_nonneg_sub paddedTop (c.mul paddedEnergy)).mp counted)

end Omega.LagrangeSchur.ElementaryMomentPadding
