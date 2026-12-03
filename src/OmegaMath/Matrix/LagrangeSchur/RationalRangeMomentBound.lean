/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.ElementaryMomentPadding
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentGramEnergy

/-!
Omega original.

Finite real-weight range moment bounds. Connect an actual range of real rational weights and
complex nodes to the existing Sequence moment bound. Only the first n nodes must
be unit: the premise is the existing sumRange fold in Prop. The exact count
equation n + extra = k expresses the available padding without a new order carrier.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalRangeMomentBound

open Polynomial RationalLaurentGramEnergy

/-- Newest range position is stored at the head; commutativity reconciles the folds. -/
def rows (w : Nat → FiniteRatio) (z : Nat → RatQuadPoly Int.zero Int.one.neg) :
    Nat → Sequence (CoordinatePair (RatQuadPoly Int.zero Int.one.neg)) :=
  Nat.rec .nil (fun i previous => Sequence.cons
    (CoordinatePair.of (z i) (QuadPoly.ofScalar rationalRing (w i))) previous)

private theorem one_add (n : Nat) : Eq (Nat.zero.succ.add n) n.succ :=
  (Nat.succ_add Nat.zero n).trans (congrArg Nat.succ (Nat.zero_add n))

theorem roots_count_rows (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat) :
    Eq (Sequence.sum Nat.zero Nat.add
      (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
      (ElementaryMomentRecurrence.roots (rows w z n))) n :=
  Nat.rec (motive := fun n => Eq (Sequence.sum Nat.zero Nat.add
    (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
    (ElementaryMomentRecurrence.roots (rows w z n))) n)
    rfl (fun n ih =>
      (congrArg (fun count : Nat => Nat.zero.succ.add count) ih).trans (one_add n)) n

theorem roots_unit_rows (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n) :
    Sequence.All (fun a => (QuadPoly.norm rationalRing a).Equivalent FiniteRatio.one)
      (ElementaryMomentRecurrence.roots (rows w z n)) :=
  Nat.rec (motive := fun n =>
    sumRange True And (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n →
      Sequence.All (fun a => (QuadPoly.norm rationalRing a).Equivalent FiniteRatio.one)
        (ElementaryMomentRecurrence.roots (rows w z n)))
    (fun _ => True.intro)
    (fun _ ih h => And.intro h.right (ih h.left)) n hunit

theorem moment_rows (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n h : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
      QuadPoly.ring rationalRing
    QuadPoly.Equivalent rationalRing (ElementaryMomentRecurrence.moment gr (rows w z n) h)
      (positiveMoment w z n h) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  Nat.rec (motive := fun n =>
    gr.eqv (ElementaryMomentRecurrence.moment gr (rows w z n) h) (positiveMoment w z n h))
    (gl.refl gr.zero)
    (fun n ih => gl.trans
      (gl.add_congr (gl.refl (gr.mul (QuadPoly.ofScalar rationalRing (w n)) (gr.powNat (z n) h))) ih)
      (gl.add_comm (gr.mul (QuadPoly.ofScalar rationalRing (w n)) (gr.powNat (z n) h))
        (positiveMoment w z n h))) n

/-- Public nonnegative-gap transport suffices; no private order-congruence theorem is used. -/
theorem le_of_equivalent (a b c d : FiniteRatio) (ha : a.Equivalent c)
    (hb : b.Equivalent d) (h : a.Le b) : c.Le d :=
  ratio_le_of_gap c d (b.sub a)
    (rationalRingLaws.sub_congr (rationalRingLaws.symm hb) (rationalRingLaws.symm ha))
    ((ratio_le_iff_nonneg_sub a b).mp h)

theorem positive_bound_at_count (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n)
    (extra k : Nat) (hcount : Eq (n.add extra) k) (s : Nat) :
    (QuadPoly.norm rationalRing (positiveMoment w z n (s.add k))).Le
      ((FiniteRatio.ofInt ((Int.ofNat (Nat.choose (k.add k) k)).sub Int.one)).mul
        (sumRange FiniteRatio.zero FiniteRatio.add
          (fun j => QuadPoly.norm rationalRing (positiveMoment w z n (s.add j))) k)) :=
  let c := FiniteRatio.ofInt ((Int.ofNat (Nat.choose (k.add k) k)).sub Int.one)
  let xs := rows w z n
  have count : Eq ((Sequence.sum Nat.zero Nat.add
      (fun _ : RatQuadPoly Int.zero Int.one.neg => Nat.zero.succ)
      (ElementaryMomentRecurrence.roots xs)).add extra) k :=
    (congrArg (fun count : Nat => count.add extra) (roots_count_rows w z n)).trans hcount
  have bound := ElementaryMomentPadding.moment_norm_bound_at_count xs
    (roots_unit_rows w z n hunit) extra k count s
  le_of_equivalent _ _ _ _
    (QuadPoly.norm_congr rationalRingLaws (moment_rows w z n (s.add k)))
    (rationalRingLaws.mul_congr (rationalRingLaws.refl c)
      (RangeRing.sum_congr rationalRing rationalRingLaws _ _
        (fun j => QuadPoly.norm_congr rationalRingLaws (moment_rows w z n (s.add j))) k)) bound

private theorem norm_conj (z : RatQuadPoly Int.zero Int.one.neg) :
    (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing z)).Equivalent (QuadPoly.norm rationalRing z) :=
  let vars := Variables.cons z.scalar (.cons z.linear (Variables.nil rationalRing))
  rationalRingLaws.trans
    (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws (QuadPoly.conj rationalRing z))
    (rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.add (Expr.add e0 (.mul .zero e1)).square (Expr.neg e1).square)
        (.add e0.square e1.square) rfl)
      (rationalRingLaws.symm (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws z)))

theorem unit_conjugates (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n) :
    sumRange True And (fun i =>
      (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing (z i))).Equivalent FiniteRatio.one) n :=
  Nat.rec (motive := fun n =>
    sumRange True And (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n →
      sumRange True And (fun i =>
        (QuadPoly.norm rationalRing (QuadPoly.conj rationalRing (z i))).Equivalent FiniteRatio.one) n)
    (fun _ => True.intro)
    (fun i ih h => And.intro (ih h.left) (rationalRingLaws.trans (norm_conj (z i)) h.right)) n hunit

/-- Negative features are conj(z)^j, with the same real weights. -/
theorem negative_bound_at_count (w : Nat → FiniteRatio)
    (z : Nat → RatQuadPoly Int.zero Int.one.neg) (n : Nat)
    (hunit : sumRange True And
      (fun i => (QuadPoly.norm rationalRing (z i)).Equivalent FiniteRatio.one) n)
    (extra k : Nat) (hcount : Eq (n.add extra) k) (s : Nat) :
    (QuadPoly.norm rationalRing (negativeMoment w z n (s.add k))).Le
      ((FiniteRatio.ofInt ((Int.ofNat (Nat.choose (k.add k) k)).sub Int.one)).mul
        (sumRange FiniteRatio.zero FiniteRatio.add
          (fun j => QuadPoly.norm rationalRing (negativeMoment w z n (s.add j))) k)) :=
  positive_bound_at_count w (fun i => QuadPoly.conj rationalRing (z i)) n
    (unit_conjugates z n hunit) extra k hcount s

end Omega.LagrangeSchur.RationalRangeMomentBound
