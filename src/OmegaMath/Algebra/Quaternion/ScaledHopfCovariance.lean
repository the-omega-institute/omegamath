/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Quaternion

/-!
Omega original.

Integer-cleared covariance and fixed-axis certificates on the existing
integer Quaternion carrier. These are scaled suppliers for a rational or
real normalization consumer, not a new quaternion carrier or a completed
formalization of all half-integer Hurwitz gates.
-/

noncomputable section
@[expose] public section

namespace Omega.QuaternionScaledHopfCovariance

abbrev gateNumerator (a b q : Quaternion) : Quaternion := (a.mul q).mul b.conj
abbrev axisNumerator (b n : Quaternion) : Quaternion := (b.mul n).mul b.conj
abbrev hopfNumerator (q n : Quaternion) : Quaternion := (q.mul n).mul q.conj

private theorem middle_cancel (x b y : Quaternion) :
    Eq ((x.mul b.conj).mul (b.mul y))
      (Quaternion.scale (Int.ofNat b.normSq) (x.mul y)) :=
  (Quaternion.mul_assoc x b.conj (b.mul y)).trans
    ((congrArg x.mul (Quaternion.mul_assoc b.conj b y).symm).trans
      ((congrArg (fun z : Quaternion => x.mul (z.mul y))
        (Quaternion.conj_mul_eq_normSq b)).trans
        ((congrArg x.mul (Quaternion.scalar_mul (Int.ofNat b.normSq) y)).trans
          (Quaternion.scale_mul_right (Int.ofNat b.normSq) x y))))

/-- Exact integer-cleared moving-axis covariance, with no unit/purity premise. -/
theorem scaled_covariance (a b q n : Quaternion) :
    Eq (hopfNumerator (gateNumerator a b q) (axisNumerator b n))
      (Quaternion.scale
        ((Int.ofNat b.normSq).mul (Int.ofNat b.normSq))
        ((a.mul (hopfNumerator q n)).mul a.conj)) :=
  let k := Int.ofNat b.normSq
  let x := (a.mul q).mul n
  let B := gateNumerator a b q
  let N := axisNumerator b n
  have conjugateB : Eq B.conj (b.mul (q.conj.mul a.conj)) :=
    (Quaternion.conj_mul (a.mul q) b.conj).trans
      (Eq.map₂ Quaternion.mul (Quaternion.conj_conj b) (Quaternion.conj_mul a q))
  have first : Eq (B.mul N) (Quaternion.scale k (x.mul b.conj)) :=
    (Quaternion.mul_assoc B (b.mul n) b.conj).symm.trans
      ((congrArg (fun z : Quaternion => z.mul b.conj)
        (middle_cancel (a.mul q) b n)).trans
        (Quaternion.scale_mul_left k x b.conj))
  have regroup : Eq (x.mul (q.conj.mul a.conj))
      ((a.mul (hopfNumerator q n)).mul a.conj) :=
    (Quaternion.mul_assoc x q.conj a.conj).symm.trans
      (congrArg (fun z : Quaternion => z.mul a.conj)
        ((congrArg (fun z : Quaternion => z.mul q.conj)
          (Quaternion.mul_assoc a q n)).trans
          (Quaternion.mul_assoc a (q.mul n) q.conj)))
  (Eq.map₂ Quaternion.mul first conjugateB).trans
    ((Quaternion.scale_mul_left k (x.mul b.conj) (b.mul (q.conj.mul a.conj))).trans
      ((congrArg (Quaternion.scale k) (middle_cancel x b (q.conj.mul a.conj))).trans
        ((Quaternion.scale_mul (x.mul (q.conj.mul a.conj)) k k).trans
          (congrArg (Quaternion.scale (k.mul k)) regroup))))

/-- Unit-right-factor covariance on the existing integer carrier only. -/
theorem covariance_of_normSq_one (a b q n : Quaternion) (hb : Eq b.normSq Nat.zero.succ) :
    Eq (hopfNumerator (gateNumerator a b q) (axisNumerator b n))
      ((a.mul (hopfNumerator q n)).mul a.conj) :=
  let out := (a.mul (hopfNumerator q n)).mul a.conj
  have scalarOne : Eq (Int.ofNat b.normSq) Int.one := congrArg Int.ofNat hb
  have coefficient : Eq ((Int.ofNat b.normSq).mul (Int.ofNat b.normSq)) Int.one :=
    (Eq.map₂ Int.mul scalarOne scalarOne).trans (Int.mul_one Int.one)
  (scaled_covariance a b q n).trans
    ((congrArg (fun k : Int => Quaternion.scale k out) coefficient).trans
      (Quaternion.scale_one out))

/-- Four written as an integer-ring expression, not a rational quaternion. -/
def four : Int := Int.one.add (Int.one.add (Int.one.add Int.one))
def doubledPlus : Quaternion := ⟨Int.one, Int.one, Int.one, Int.one⟩
def axisI : Quaternion := ⟨Int.zero, Int.one, Int.zero, Int.zero⟩
def axisJ : Quaternion := ⟨Int.zero, Int.zero, Int.one, Int.zero⟩

private def cV : Quaternion.Polynomial.Coordinates := ⟨.one, .one, .one, .one⟩
private def cI : Quaternion.Polynomial.Coordinates := ⟨.zero, .one, .zero, .zero⟩
private def cJ : Quaternion.Polynomial.Coordinates := ⟨.zero, .zero, .one, .zero⟩
private def cOne : Quaternion.Polynomial.Coordinates := ⟨.one, .zero, .zero, .zero⟩
private def cFour : Quaternion.Polynomial.Expr := .add .one (.add .one (.add .one .one))

/-- The actual doubled+++ numerator has squared norm four. -/
theorem doubledPlus_mul_conj :
    Eq (doubledPlus.mul doubledPlus.conj) (Quaternion.scalar four) :=
  let lhs := cV.mul cV.conj
  let rhs := Quaternion.Polynomial.Coordinates.scalar cFour
  Quaternion.ext (lhs.w.sound rhs.w .nil rfl) (lhs.x.sound rhs.x .nil rfl)
    (lhs.y.sound rhs.y .nil rfl) (lhs.z.sound rhs.z .nil rfl)

theorem doubledPlus_normSq_cast : Eq (Int.ofNat doubledPlus.normSq) four :=
  (congrArg Quaternion.w (Quaternion.mul_conj_eq_normSq doubledPlus)).symm.trans
    (congrArg Quaternion.w doubledPlus_mul_conj)

/-- Norm-four right factors give the exact coefficient sixteen=four*four. -/
theorem scaled_covariance_of_norm_four (a b q n : Quaternion)
    (hb : Eq (Int.ofNat b.normSq) four) :
    Eq (hopfNumerator (gateNumerator a b q) (axisNumerator b n))
      (Quaternion.scale (four.mul four) ((a.mul (hopfNumerator q n)).mul a.conj)) :=
  (scaled_covariance a b q n).trans
    (congrArg (fun k : Int => Quaternion.scale k ((a.mul (hopfNumerator q n)).mul a.conj))
      (Eq.map₂ Int.mul hb hb))

/-- The doubled+++,+ + + gate sends one to four times one. -/
theorem gate_one_cleared :
    Eq (gateNumerator doubledPlus doubledPlus Quaternion.one)
      (Quaternion.scale four Quaternion.one) :=
  let lhs := (cV.mul cOne).mul cV.conj
  let rhs := cOne.scale cFour
  Quaternion.ext (lhs.w.sound rhs.w .nil rfl) (lhs.x.sound rhs.x .nil rfl)
    (lhs.y.sound rhs.y .nil rfl) (lhs.z.sound rhs.z .nil rfl)

/-- The same actual doubled gate sends i to four times j. -/
theorem gate_i_cleared :
    Eq (gateNumerator doubledPlus doubledPlus axisI) (Quaternion.scale four axisJ) :=
  let lhs := (cV.mul cI).mul cV.conj
  let rhs := cJ.scale cFour
  Quaternion.ext (lhs.w.sound rhs.w .nil rfl) (lhs.x.sound rhs.x .nil rfl)
    (lhs.y.sound rhs.y .nil rfl) (lhs.z.sound rhs.z .nil rfl)

theorem input_one_hopf : Eq (hopfNumerator Quaternion.one axisI) axisI :=
  let lhs := (cOne.mul cI).mul cOne.conj
  Quaternion.ext (lhs.w.sound cI.w .nil rfl) (lhs.x.sound cI.x .nil rfl)
    (lhs.y.sound cI.y .nil rfl) (lhs.z.sound cI.z .nil rfl)

theorem input_i_hopf : Eq (hopfNumerator axisI axisI) axisI :=
  let lhs := (cI.mul cI).mul cI.conj
  Quaternion.ext (lhs.w.sound cI.w .nil rfl) (lhs.x.sound cI.x .nil rfl)
    (lhs.y.sound cI.y .nil rfl) (lhs.z.sound cI.z .nil rfl)

theorem output_j_hopf : Eq (hopfNumerator axisJ axisI) axisI.neg :=
  let lhs := (cJ.mul cI).mul cJ.conj
  let rhs : Quaternion.Polynomial.Coordinates := ⟨.zero, .neg .one, .zero, .zero⟩
  Quaternion.ext (lhs.w.sound rhs.w .nil rfl) (lhs.x.sound rhs.x .nil rfl)
    (lhs.y.sound rhs.y .nil rfl) (lhs.z.sound rhs.z .nil rfl)

theorem same_input_hopf :
    Eq (hopfNumerator Quaternion.one axisI) (hopfNumerator axisI axisI) :=
  input_one_hopf.trans input_i_hopf.symm

/-- Integer scaling acts quadratically on the unnormalized Hopf numerator. -/
theorem hopf_scale (k : Int) (q n : Quaternion) :
    Eq (hopfNumerator (Quaternion.scale k q) n)
      (Quaternion.scale (k.mul k) (hopfNumerator q n)) :=
  (Eq.map₂ Quaternion.mul (Quaternion.scale_mul_left k q n) (Quaternion.conj_scale k q)).trans
    ((Quaternion.scale_mul_left k (q.mul n) (Quaternion.scale k q.conj)).trans
      ((congrArg (Quaternion.scale k) (Quaternion.scale_mul_right k (q.mul n) q.conj)).trans
        (Quaternion.scale_mul (hopfNumerator q n) k k)))

theorem raw_output_one :
    Eq (hopfNumerator (gateNumerator doubledPlus doubledPlus Quaternion.one) axisI)
      (Quaternion.scale (four.mul four) axisI) :=
  (congrArg (fun q : Quaternion => hopfNumerator q axisI) gate_one_cleared).trans
    ((hopf_scale four Quaternion.one axisI).trans
      (congrArg (Quaternion.scale (four.mul four)) input_one_hopf))

theorem raw_output_i :
    Eq (hopfNumerator (gateNumerator doubledPlus doubledPlus axisI) axisI)
      (Quaternion.scale (four.mul four) axisI.neg) :=
  (congrArg (fun q : Quaternion => hopfNumerator q axisI) gate_i_cleared).trans
    ((hopf_scale four axisJ axisI).trans
      (congrArg (Quaternion.scale (four.mul four)) output_j_hopf))

end Omega.QuaternionScaledHopfCovariance
