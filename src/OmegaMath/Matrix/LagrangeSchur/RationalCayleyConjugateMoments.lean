/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIntegerMoments

/-!
Omega original.

Conjugation of moments on the existing RatQuadPoly (0,-1) carrier.
Negative frequency k is represented explicitly by conj(node)^k, with natural k.
The existing node norm supplies a right-inverse witness for this interpretation.
Integer weights are fixed by conjugation, including the explicit shifted weights.
No group, field, signed-power carrier, or new finite-sum implementation is added.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyConjugateMoments

open Omega.LagrangeSchur.RationalCayleyIdentifications
open Omega.LagrangeSchur.RationalCayleyIntegerMoments

/-- Conjugation respects the existing coordinatewise ring congruence. -/
theorem conj_congr {z w : RatQuadPoly Int.zero Int.one.neg}
    (h : QuadPoly.Equivalent rationalRing z w) :
    QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing z) (QuadPoly.conj rationalRing w) :=
  And.intro
    (rationalRingLaws.add_congr h.left
      (rationalRingLaws.mul_congr (rationalRingLaws.refl rationalRing.zero) h.right))
    (rationalRingLaws.neg_congr h.right)

/-- Every existing rational scalar, in particular every embedded integer weight, is real. -/
theorem conj_ofScalar (a : FiniteRatio) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.ofScalar rationalRing a) :
        RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.ofScalar rationalRing a) :=
  And.intro
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl a)
        (rationalRingLaws.zero_mul rationalRing.zero))
      (rationalRingLaws.add_zero a))
    rationalRingLaws.neg_zero

theorem conj_pow (z : RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing z k))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) k) :=
  Nat.rec (motive := fun k =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing (QuadPoly.pow rationalRing z k))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) k))
    (conj_ofScalar FiniteRatio.one)
    (fun k ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.conj_mul rationalRingLaws z (QuadPoly.pow rationalRing z k))
      (QuadPoly.mul_congr rationalRingLaws
        (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing z)) ih)) k

/-- Conjugation commutes with the existing ordered range sum, preserving its order. -/
theorem conj_sumRange (f : Nat → RatQuadPoly Int.zero Int.one.neg) (count : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing
        (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f count))
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.conj rationalRing (f j)) count) :=
  Nat.rec (motive := fun count =>
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing
        (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f count))
      (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
        (fun j => QuadPoly.conj rationalRing (f j)) count))
    (conj_ofScalar FiniteRatio.zero)
    (fun count ih => QuadPoly.trans rationalRingLaws
      (QuadPoly.conj_add rationalRingLaws
        (sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing) f count) (f count))
      (QuadPoly.add_congr rationalRingLaws ih
        (QuadPoly.refl rationalRingLaws (QuadPoly.conj rationalRing (f count))))) count

/-- The displayed conjugate is an actual inverse witness for the unit node. -/
theorem node_mul_conj_one (j : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (node j) (QuadPoly.conj rationalRing (node j)))
      (QuadPoly.one rationalRing) :=
  QuadPoly.trans rationalRingLaws (QuadPoly.mul_conj rationalRingLaws (node j))
    (And.intro (node_norm_one j) (rationalRingLaws.refl rationalRing.zero))

private theorem conj_weighted_power (a : FiniteRatio)
    (z : RatQuadPoly Int.zero Int.one.neg) (k : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.conj rationalRing
        (QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing a) (QuadPoly.pow rationalRing z k)))
      (QuadPoly.mul rationalRing (QuadPoly.ofScalar rationalRing a)
        (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing z) k)) :=
  QuadPoly.trans rationalRingLaws
    (QuadPoly.conj_mul rationalRingLaws (QuadPoly.ofScalar rationalRing a) (QuadPoly.pow rationalRing z k))
    (QuadPoly.mul_congr rationalRingLaws (conj_ofScalar a) (conj_pow z k))

/-- Negative frequency is explicitly the natural power of the conjugate node. -/
abbrev negativeMoment (n m k : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun j => QuadPoly.mul rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (weight n m j)))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing (node j)) k)) n.succ

abbrev shiftedNegativeMoment (n m k l : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  sumRange (QuadPoly.zero rationalRing) (QuadPoly.add rationalRing)
    (fun j => QuadPoly.mul rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (shiftedWeight n m l j)))
      (QuadPoly.pow rationalRing (QuadPoly.conj rationalRing (node (l.add j))) k)) n.succ

theorem conj_moment (n m k : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing (moment n m k))
      (negativeMoment n m k) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  QuadPoly.trans rationalRingLaws
    (conj_sumRange (fun j => QuadPoly.mul rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (weight n m j)))
      (QuadPoly.pow rationalRing (node j) k)) n.succ)
    (RangeRing.sum_congr gr gl _ _
      (fun j => conj_weighted_power (FiniteRatio.ofInt (weight n m j)) (node j) k) n.succ)

theorem conj_shifted_moment (n m k l : Nat) :
    QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing (shiftedMoment n m k l))
      (shiftedNegativeMoment n m k l) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  QuadPoly.trans rationalRingLaws
    (conj_sumRange (fun j => QuadPoly.mul rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (shiftedWeight n m l j)))
      (QuadPoly.pow rationalRing (node (l.add j)) k)) n.succ)
    (RangeRing.sum_congr gr gl _ _
      (fun j => conj_weighted_power (FiniteRatio.ofInt (shiftedWeight n m l j))
        (node (l.add j)) k) n.succ)

private theorem conjugate_ne_zero (z : RatQuadPoly Int.zero Int.one.neg)
    (hz : Not (QuadPoly.Equivalent rationalRing z (QuadPoly.zero rationalRing))) :
    Not (QuadPoly.Equivalent rationalRing (QuadPoly.conj rationalRing z) (QuadPoly.zero rationalRing)) :=
  fun hc => hz (QuadPoly.trans rationalRingLaws
    (QuadPoly.symm rationalRingLaws (QuadPoly.conj_conj rationalRingLaws z))
    (QuadPoly.trans rationalRingLaws (conj_congr hc) (conj_ofScalar FiniteRatio.zero)))

theorem negative_low_zero (k s : Nat) :
    QuadPoly.Equivalent rationalRing
      (negativeMoment ((k.add s).add (k.add s)).succ (k.add s) k)
      (QuadPoly.zero rationalRing) :=
  QuadPoly.trans rationalRingLaws
    (QuadPoly.symm rationalRingLaws
      (conj_moment ((k.add s).add (k.add s)).succ (k.add s) k))
    (QuadPoly.trans rationalRingLaws (conj_congr (low_zero k s)) (conj_ofScalar FiniteRatio.zero))

theorem shifted_negative_low_zero (k s l : Nat) :
    QuadPoly.Equivalent rationalRing
      (shiftedNegativeMoment ((k.add s).add (k.add s)).succ (k.add s) k l)
      (QuadPoly.zero rationalRing) :=
  QuadPoly.trans rationalRingLaws
    (QuadPoly.symm rationalRingLaws
      (conj_shifted_moment ((k.add s).add (k.add s)).succ (k.add s) k l))
    (QuadPoly.trans rationalRingLaws (conj_congr (shifted_low_zero k s l))
      (conj_ofScalar FiniteRatio.zero))

theorem negative_highest_ne_zero (m : Nat) :
    Not (QuadPoly.Equivalent rationalRing
      (negativeMoment (m.add m).succ m m.succ) (QuadPoly.zero rationalRing)) :=
  fun hn => conjugate_ne_zero (moment (m.add m).succ m m.succ) (highest_ne_zero m)
    (QuadPoly.trans rationalRingLaws (conj_moment (m.add m).succ m m.succ) hn)

theorem shifted_negative_highest_ne_zero (m l : Nat) :
    Not (QuadPoly.Equivalent rationalRing
      (shiftedNegativeMoment (m.add m).succ m m.succ l) (QuadPoly.zero rationalRing)) :=
  fun hn => conjugate_ne_zero (shiftedMoment (m.add m).succ m m.succ l) (shifted_highest_ne_zero m l)
    (QuadPoly.trans rationalRingLaws (conj_shifted_moment (m.add m).succ m m.succ l) hn)

end Omega.LagrangeSchur.RationalCayleyConjugateMoments
