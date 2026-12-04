/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Ternion.Heap.Spinor
public import OmegaMath.Matrix.LagrangeSchur.RationalFiniteGramEnergy
public import OmegaMath.Matrix.LagrangeSchur.Order

/-!
Omega original.

Finite signed rational Gram energies for the existing signed spinor reading.
All ordered pairs and repeated states are included. No normalization or sign
restriction is imposed on the finite rational weights.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalSpinorGram

open Polynomial

def coordinate (p : PythSpinor) (a : Int) : FiniteRatio := ⟨a, p.radiusPred⟩

def half : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩

def dot (p q : PythSpinor) : FiniteRatio :=
  (((coordinate p p.num.w).mul (coordinate q q.num.w)).add
    ((coordinate p p.num.x).mul (coordinate q q.num.x))).add
  (((coordinate p p.num.y).mul (coordinate q q.num.y)).add
    ((coordinate p p.num.z).mul (coordinate q q.num.z)))

/-- A finite representative of the existing signed affine spinor reading. -/
def kernel (p q : PythSpinor) : FiniteRatio := half.mul (FiniteRatio.one.add (dot p q))

private theorem equivalent_of_eq {a b : IntRatio} (h : Eq a b) : IntRatio.Equivalent a b :=
  Eq.subst (motive := fun x => IntRatio.Equivalent x b) h.symm (IntRatio.equivalent_refl b)

private theorem coordinate_product (p q : PythSpinor) (a b : Int) :
    Eq (((coordinate p a).mul (coordinate q b)).toRatio)
      (IntRatio.value (a.mul b) (p.radius.mul q.radius)) :=
  IntRatio.value_mul a b p.radius q.radius

private theorem dot_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (dot p q).toRatio
      (IntRatio.value (p.num.dot q.num) (p.radius.mul q.radius)) :=
  let r := p.radius.mul q.radius
  have first := (IntRatio.add_congr
    (equivalent_of_eq (coordinate_product p q p.num.w q.num.w))
    (equivalent_of_eq (coordinate_product p q p.num.x q.num.x))).trans
    (IntRatio.value_add_same (p.num.w.mul q.num.w) (p.num.x.mul q.num.x) r)
  have second := (IntRatio.add_congr
    (equivalent_of_eq (coordinate_product p q p.num.y q.num.y))
    (equivalent_of_eq (coordinate_product p q p.num.z q.num.z))).trans
    (IntRatio.value_add_same (p.num.y.mul q.num.y) (p.num.z.mul q.num.z) r)
  (IntRatio.add_congr first second).trans
    (IntRatio.value_add_same
      ((p.num.w.mul q.num.w).add (p.num.x.mul q.num.x))
      ((p.num.y.mul q.num.y).add (p.num.z.mul q.num.z)) r)

/-- The finite representative has exactly the pre-existing IntRatio reading. -/
theorem kernel_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (kernel p q).toRatio (PythSpinor.kappa_spin p q) :=
  let r := p.radius.mul q.radius
  let d := p.num.dot q.num
  let numerator := (Int.ofNat r).add d
  let two := Nat.zero.succ.succ
  have hr : Not (Eq r Nat.zero) :=
    Ternion.nat_mul_ne_zero (Nat.succ_ne_zero p.radiusPred) (Nat.succ_ne_zero q.radiusPred)
  have affine : IntRatio.Equivalent (FiniteRatio.one.add (dot p q)).toRatio
      (IntRatio.value numerator r) :=
    (IntRatio.add_congr (IntRatio.value_self r hr).symm (dot_toRatio p q)).trans
      (IntRatio.value_add_same (Int.ofNat r) d r)
  (IntRatio.mul_congr (IntRatio.equivalent_refl half.toRatio) affine).trans
    (equivalent_of_eq ((IntRatio.value_mul Int.one numerator two r).trans
      (Eq.map₂ IntRatio.value (Int.one_mul numerator) (Nat.mul_comm two r))))

def moment (w x : Nat → FiniteRatio) (n : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add (fun i => (w i).mul (x i)) n

private theorem weighted_product (a b x y : FiniteRatio) :
    ((a.mul b).mul (x.mul y)).Equivalent ((a.mul x).mul (b.mul y)) :=
  let vars := Variables.cons a (.cons b (.cons x (.cons y (Variables.nil rationalRing))))
  prove rationalRing rationalRingLaws vars
    (.mul (.mul e0 e1) (.mul e2 e3)) (.mul (.mul e0 e2) (.mul e1 e3)) rfl

private theorem real_rank_one (w x : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w (fun i j => (x i).mul (x j)) n).Equivalent
      (moment w x n).square :=
  rationalRingLaws.trans
    (RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => RangeRing.sum_congr rationalRing rationalRingLaws _ _
        (fun j => weighted_product (w i) (w j) (x i) (x j)) n) n)
    (RangeBilinear.sum_mul_sum rationalRing rationalRingLaws
      (fun i => (w i).mul (x i)) (fun i => (w i).mul (x i)) n n)

private theorem constant_energy (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w (fun _ _ => FiniteRatio.one) n).Equivalent
      (moment w (fun _ => FiniteRatio.one) n).square :=
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w _ _
      (fun _ _ => rationalRingLaws.symm (rationalRingLaws.mul_one FiniteRatio.one)) n)
    (real_rank_one w (fun _ => FiniteRatio.one) n)

/-- Half of five rational moment squares, in the existing finite carrier. -/
def squareCertificate (p : Nat → PythSpinor) (w : Nat → FiniteRatio) (n : Nat) : FiniteRatio :=
  half.mul
    ((moment w (fun _ => FiniteRatio.one) n).square.add
      (((moment w (fun i => coordinate (p i) (p i).num.w) n).square.add
        (moment w (fun i => coordinate (p i) (p i).num.x) n).square).add
       ((moment w (fun i => coordinate (p i) (p i).num.y) n).square.add
        (moment w (fun i => coordinate (p i) (p i).num.z) n).square)))

/-- Exact finite Gram factorization for arbitrary signed finite rational weights. -/
theorem energy_squares (p : Nat → PythSpinor) (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w (fun i j => kernel (p i) (p j)) n).Equivalent
      (squareCertificate p w n) :=
  let fw := fun i => coordinate (p i) (p i).num.w
  let fx := fun i => coordinate (p i) (p i).num.x
  let fy := fun i => coordinate (p i) (p i).num.y
  let fz := fun i => coordinate (p i) (p i).num.z
  let kw := fun i j => (fw i).mul (fw j)
  let kx := fun i j => (fx i).mul (fx j)
  let ky := fun i j => (fy i).mul (fy j)
  let kz := fun i j => (fz i).mul (fz j)
  have wx := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kw kx n)
    (rationalRingLaws.add_congr (real_rank_one w fw n) (real_rank_one w fx n))
  have yz := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w ky kz n)
    (rationalRingLaws.add_congr (real_rank_one w fy n) (real_rank_one w fz n))
  have four := rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_add w
      (fun i j => (kw i j).add (kx i j)) (fun i j => (ky i j).add (kz i j)) n)
    (rationalRingLaws.add_congr wx yz)
  have five := rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_add w (fun _ _ => FiniteRatio.one)
      (fun i j => dot (p i) (p j)) n)
    (rationalRingLaws.add_congr (constant_energy w n) four)
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_scale w half
      (fun i j => FiniteRatio.one.add (dot (p i) (p j))) n)
    (rationalRingLaws.mul_congr (rationalRingLaws.refl half) five)

private theorem certificate_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) : RatioNonneg (squareCertificate p w n) :=
  ratio_nonneg_mul _ _ (Int.NonNeg.mk Nat.zero.succ)
    (ratio_nonneg_add _ _ (ratio_nonneg_square _)
      (ratio_nonneg_add _ _
        (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_square _))
        (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_square _))))

/-- All finite Gram energies are nonnegative, including zero and repeated samples. -/
theorem energy_nonnegative (p : Nat → PythSpinor) (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le
      (RationalFiniteGramEnergy.energy w (fun i j => kernel (p i) (p j)) n) :=
  let e := RationalFiniteGramEnergy.energy w (fun i j => kernel (p i) (p j)) n
  have remove_zero : (e.sub FiniteRatio.zero).Equivalent e :=
    rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl e) (rationalRingLaws.neg_zero))
      (rationalRingLaws.add_zero e)
  ratio_le_of_gap FiniteRatio.zero e (squareCertificate p w n)
    (rationalRingLaws.trans remove_zero (energy_squares p w n))
    (certificate_nonnegative p w n)

private theorem toRatio_sum (f : Nat → FiniteRatio) (n : Nat) :
    Eq (sumRange FiniteRatio.zero FiniteRatio.add f n).toRatio
      (sumRange (IntRatio.ofInt Int.zero) IntRatio.add (fun i => (f i).toRatio) n) :=
  Nat.rec (motive := fun n =>
    Eq (sumRange FiniteRatio.zero FiniteRatio.add f n).toRatio
      (sumRange (IntRatio.ofInt Int.zero) IntRatio.add (fun i => (f i).toRatio) n))
    rfl (fun i ih => congrArg (fun rest => IntRatio.add rest (f i).toRatio) ih) n

private theorem ratio_sum_congr (f g : Nat → IntRatio)
    (h : ∀ i, IntRatio.Equivalent (f i) (g i)) (n : Nat) :
    IntRatio.Equivalent (sumRange (IntRatio.ofInt Int.zero) IntRatio.add f n)
      (sumRange (IntRatio.ofInt Int.zero) IntRatio.add g n) :=
  Nat.rec (motive := fun n =>
    IntRatio.Equivalent (sumRange (IntRatio.ofInt Int.zero) IntRatio.add f n)
      (sumRange (IntRatio.ofInt Int.zero) IntRatio.add g n))
    (IntRatio.equivalent_refl (IntRatio.ofInt Int.zero))
    (fun i ih => IntRatio.add_congr ih (h i)) n

/-- Nonnegativity stated directly for the existing signed IntRatio reading.
Weights remain finite; undefined IntRatio weights are deliberately not included. -/
theorem kappa_spin_gram_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    IntRatio.Le (IntRatio.ofInt Int.zero)
      (sumRange (IntRatio.ofInt Int.zero) IntRatio.add (fun i =>
        sumRange (IntRatio.ofInt Int.zero) IntRatio.add (fun j =>
          (((w i).toRatio.mul (w j).toRatio).mul
            (PythSpinor.kappa_spin (p i) (p j)))) n) n) :=
  let term := fun i j => ((w i).mul (w j)).mul (kernel (p i) (p j))
  have rows : ∀ i, IntRatio.Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add (term i) n).toRatio
      (sumRange (IntRatio.ofInt Int.zero) IntRatio.add (fun j =>
        (((w i).toRatio.mul (w j).toRatio).mul (PythSpinor.kappa_spin (p i) (p j)))) n) :=
    fun i => (equivalent_of_eq (toRatio_sum (term i) n)).trans
      (ratio_sum_congr _ _ (fun j => IntRatio.mul_congr
        (IntRatio.equivalent_refl ((w i).mul (w j)).toRatio)
        (kernel_toRatio (p i) (p j))) n)
  have total := (equivalent_of_eq
    (toRatio_sum (fun i => sumRange FiniteRatio.zero FiniteRatio.add (term i) n) n)).trans
    (ratio_sum_congr _ _ rows n)
  (IntRatio.le_congr (IntRatio.equivalent_refl (IntRatio.ofInt Int.zero)) total).mp
    (energy_nonnegative p w n)

end Omega.LagrangeSchur.RationalSpinorGram
