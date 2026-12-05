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

/-- Products of normalized coordinates use the product of the positive spinor radii. -/
theorem coordinate_product (p q : PythSpinor) (a b : Int) :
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


/-! The first signed quaternion Laurent cutoff after its character repair.
The finite formula is J₂(c) = (43 + 40c)/83 = (3 + 80κ_spin)/83. -/

/-- The original first Laurent reading, in its finite normalized-dot extension. -/
def cutoffTwoOriginal (p q : PythSpinor) : FiniteRatio :=
  let c := dot p q
  (⟨Int.one, 19⟩ : FiniteRatio).mul
    (((FiniteRatio.ofInt (Int.ofNat 11)).add
      ((FiniteRatio.ofInt (Int.ofNat 10)).mul c)).sub c.square)

/-- The degree-two character correction (4c² - 1)/80. -/
def cutoffTwoCorrection (p q : PythSpinor) : FiniteRatio :=
  (⟨Int.one, 79⟩ : FiniteRatio).mul
    (((FiniteRatio.ofInt (Int.ofNat 4)).mul (dot p q).square).sub FiniteRatio.one)

/-- The repaired signed reading, normalized by its diagonal 83/80. -/
def cutoffTwoKernel (p q : PythSpinor) : FiniteRatio :=
  (⟨Int.one, 82⟩ : FiniteRatio).mul
    ((FiniteRatio.ofInt (Int.ofNat 3)).add
      ((FiniteRatio.ofInt (Int.ofNat 80)).mul (kernel p q)))

private abbrev cutoffInv83 : FiniteRatio := ⟨Int.one, 82⟩
private abbrev cutoffInv20 : FiniteRatio := ⟨Int.one, 19⟩
private abbrev cutoffInv80 : FiniteRatio := ⟨Int.one, 79⟩
private abbrev cutoffThree : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 3)
private abbrev cutoffFour : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 4)
private abbrev cutoffTen : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 10)
private abbrev cutoffEleven : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 11)
private abbrev cutoffForty : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 40)
private abbrev cutoffFortyThree : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 43)
private abbrev cutoffEighty : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 80)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_eighty_half : (cutoffEighty.mul half).Equivalent cutoffForty := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_three_forty :
    (cutoffThree.add cutoffForty).Equivalent cutoffFortyThree := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_eighty_twentieth :
    (cutoffEighty.mul cutoffInv20).Equivalent cutoffFour := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_eighty_eightieth :
    (cutoffEighty.mul cutoffInv80).Equivalent FiniteRatio.one := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_integer_constants :
    ((cutoffFour.mul cutoffEleven).sub FiniteRatio.one).Equivalent cutoffFortyThree := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_four_ten : (cutoffFour.mul cutoffTen).Equivalent cutoffForty := rfl

private theorem cutoff_affine_expansion (c : FiniteRatio) :
    (cutoffThree.add (cutoffEighty.mul (half.mul (FiniteRatio.one.add c)))).Equivalent
      (cutoffFortyThree.add (cutoffForty.mul c)) :=
  let vars := Variables.cons cutoffThree
    (.cons cutoffEighty (.cons half (.cons c (Variables.nil rationalRing))))
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.add e0 (.mul e1 (.mul e2 (.add .one e3))))
      (.add (.add e0 (.mul e1 e2)) (.mul (.mul e1 e2) e3)) rfl)
    (rationalRingLaws.add_congr
      (rationalRingLaws.trans
        (rationalRingLaws.add_congr (rationalRingLaws.refl cutoffThree) cutoff_eighty_half)
        cutoff_three_forty)
      (rationalRingLaws.mul_congr cutoff_eighty_half (rationalRingLaws.refl c)))

/-- The affine formula is (43 + 40c)/83, with the existing normalized dot c. -/
theorem cutoffTwoKernel_affine (p q : PythSpinor) :
    (cutoffTwoKernel p q).Equivalent
      ((⟨Int.one, 82⟩ : FiniteRatio).mul
        ((FiniteRatio.ofInt (Int.ofNat 43)).add
          ((FiniteRatio.ofInt (Int.ofNat 40)).mul (dot p q)))) :=
  rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83)
    (cutoff_affine_expansion (dot p q))

private theorem cutoff_numerator_repair (c : FiniteRatio) :
    ((cutoffFour.mul ((cutoffEleven.add (cutoffTen.mul c)).sub c.square)).add
      ((cutoffFour.mul c.square).sub FiniteRatio.one)).Equivalent
      (cutoffFortyThree.add (cutoffForty.mul c)) :=
  let vars := Variables.cons cutoffFour
    (.cons cutoffTen (.cons cutoffEleven (.cons c (Variables.nil rationalRing))))
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.add (.mul e0 (.sub (.add e2 (.mul e1 e3)) (.mul e3 e3)))
        (.sub (.mul e0 (.mul e3 e3)) .one))
      (.add (.sub (.mul e0 e2) .one) (.mul (.mul e0 e1) e3)) rfl)
    (rationalRingLaws.add_congr cutoff_integer_constants
      (rationalRingLaws.mul_congr cutoff_four_ten (rationalRingLaws.refl c)))

/-- Exactly 80/83 times the sum of the original F₂ and the U₂/80 correction. -/
theorem cutoffTwoKernel_repair_identity (p q : PythSpinor) :
    (cutoffTwoKernel p q).Equivalent
      ((((⟨Int.one, 82⟩ : FiniteRatio).mul (FiniteRatio.ofInt (Int.ofNat 80))).mul
        ((cutoffTwoOriginal p q).add (cutoffTwoCorrection p q)))) :=
  let c := dot p q
  let first := (cutoffEleven.add (cutoffTen.mul c)).sub c.square
  let correction := (cutoffFour.mul c.square).sub FiniteRatio.one
  let vars := Variables.cons cutoffInv83 (.cons cutoffEighty
    (.cons cutoffInv20 (.cons first (.cons cutoffInv80
      (.cons correction (Variables.nil rationalRing))))))
  have expanded :
      ((cutoffInv83.mul cutoffEighty).mul
        ((cutoffInv20.mul first).add (cutoffInv80.mul correction))).Equivalent
      (cutoffInv83.mul
        (((cutoffEighty.mul cutoffInv20).mul first).add
          ((cutoffEighty.mul cutoffInv80).mul correction))) :=
    prove rationalRing rationalRingLaws vars
      (.mul (.mul e0 e1) (.add (.mul e2 e3) (.mul e4 e5)))
      (.mul e0 (.add (.mul (.mul e1 e2) e3) (.mul (.mul e1 e4) e5))) rfl
  have reduced := rationalRingLaws.trans expanded
    (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83)
      (rationalRingLaws.add_congr
        (rationalRingLaws.mul_congr cutoff_eighty_twentieth (rationalRingLaws.refl first))
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr cutoff_eighty_eightieth
            (rationalRingLaws.refl correction))
          (rationalRingLaws.one_mul correction))))
  rationalRingLaws.trans (cutoffTwoKernel_affine p q)
    (rationalRingLaws.symm (rationalRingLaws.trans reduced
      (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83)
        (cutoff_numerator_repair c))))

/-- Reuse the existing five-moment certificate; no new coordinate fold is needed. -/
def cutoffTwoCertificate (p : Nat → PythSpinor) (w : Nat → FiniteRatio)
    (n : Nat) : FiniteRatio :=
  (⟨Int.one, 82⟩ : FiniteRatio).mul
    (((FiniteRatio.ofInt (Int.ofNat 3)).mul
        (moment w (fun _ => FiniteRatio.one) n).square).add
      ((FiniteRatio.ofInt (Int.ofNat 80)).mul (squareCertificate p w n)))

/-- The explicit [43s² + 40Σcoordinate M²]/83 certificate. -/
def cutoffTwoMomentCertificate (p : Nat → PythSpinor) (w : Nat → FiniteRatio)
    (n : Nat) : FiniteRatio :=
  (⟨Int.one, 82⟩ : FiniteRatio).mul
    (((FiniteRatio.ofInt (Int.ofNat 43)).mul
        (sumRange FiniteRatio.zero FiniteRatio.add w n).square).add
      ((FiniteRatio.ofInt (Int.ofNat 40)).mul
        (((moment w (fun i => coordinate (p i) (p i).num.w) n).square.add
          (moment w (fun i => coordinate (p i) (p i).num.x) n).square).add
         ((moment w (fun i => coordinate (p i) (p i).num.y) n).square.add
          (moment w (fun i => coordinate (p i) (p i).num.z) n).square))))

/-- Exact all-ordered-pairs energy, for arbitrary signed finite-ratio weights. -/
theorem cutoffTwo_energy_squares (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w (fun i j => cutoffTwoKernel (p i) (p j)) n).Equivalent
      (cutoffTwoCertificate p w n) :=
  let base := fun i j => kernel (p i) (p j)
  have constant :
      (RationalFiniteGramEnergy.energy w (fun _ _ => cutoffThree) n).Equivalent
        (cutoffThree.mul (moment w (fun _ => FiniteRatio.one) n).square) :=
    rationalRingLaws.trans
      (RationalFiniteGramEnergy.energy_congr w _ _
        (fun _ _ => rationalRingLaws.symm (rationalRingLaws.mul_one cutoffThree)) n)
      (rationalRingLaws.trans
        (RationalFiniteGramEnergy.energy_scale w cutoffThree (fun _ _ => FiniteRatio.one) n)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffThree) (constant_energy w n)))
  have combined := rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_add w (fun _ _ => cutoffThree)
      (fun i j => cutoffEighty.mul (base i j)) n)
    (rationalRingLaws.add_congr constant
      (rationalRingLaws.trans (RationalFiniteGramEnergy.energy_scale w cutoffEighty base n)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffEighty) (energy_squares p w n))))
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_scale w cutoffInv83
      (fun i j => cutoffThree.add (cutoffEighty.mul (base i j))) n)
    (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83) combined)

private theorem cutoff_certificate_moments (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (cutoffTwoCertificate p w n).Equivalent (cutoffTwoMomentCertificate p w n) :=
  let s := (moment w (fun _ => FiniteRatio.one) n).square
  let four :=
    (((moment w (fun i => coordinate (p i) (p i).num.w) n).square.add
      (moment w (fun i => coordinate (p i) (p i).num.x) n).square).add
     ((moment w (fun i => coordinate (p i) (p i).num.y) n).square.add
      (moment w (fun i => coordinate (p i) (p i).num.z) n).square))
  let vars := Variables.cons cutoffThree (.cons cutoffEighty
    (.cons half (.cons s (.cons four (Variables.nil rationalRing)))))
  have scalarMoment : (moment w (fun _ => FiniteRatio.one) n).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add w n) :=
    RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => rationalRingLaws.mul_one (w i)) n
  have scalarSquare := rationalRingLaws.mul_congr scalarMoment scalarMoment
  have expanded :
      ((cutoffThree.mul s).add (cutoffEighty.mul (half.mul (s.add four)))).Equivalent
        (((cutoffThree.add (cutoffEighty.mul half)).mul s).add
          ((cutoffEighty.mul half).mul four)) :=
    prove rationalRing rationalRingLaws vars
      (.add (.mul e0 e3) (.mul e1 (.mul e2 (.add e3 e4))))
      (.add (.mul (.add e0 (.mul e1 e2)) e3) (.mul (.mul e1 e2) e4)) rfl
  have coefficients := rationalRingLaws.trans expanded
    (rationalRingLaws.add_congr
      (rationalRingLaws.mul_congr
        (rationalRingLaws.trans
          (rationalRingLaws.add_congr (rationalRingLaws.refl cutoffThree) cutoff_eighty_half)
          cutoff_three_forty)
        (rationalRingLaws.refl s))
      (rationalRingLaws.mul_congr cutoff_eighty_half (rationalRingLaws.refl four)))
  rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83)
    (rationalRingLaws.trans coefficients
      (rationalRingLaws.add_congr
        (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffFortyThree) scalarSquare)
        (rationalRingLaws.refl (cutoffForty.mul four))))

/-- The reused certificate has exactly the 43/40 real-coordinate moment form. -/
theorem cutoffTwo_energy_moments (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w (fun i j => cutoffTwoKernel (p i) (p j)) n).Equivalent
      (cutoffTwoMomentCertificate p w n) :=
  rationalRingLaws.trans (cutoffTwo_energy_squares p w n) (cutoff_certificate_moments p w n)

private theorem cutoff_certificate_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) : RatioNonneg (cutoffTwoCertificate p w n) :=
  ratio_nonneg_mul _ _ (Int.NonNeg.mk 1)
    (ratio_nonneg_add _ _
      (ratio_nonneg_mul _ _ (Int.NonNeg.mk 3) (ratio_nonneg_square _))
      (ratio_nonneg_mul _ _ (Int.NonNeg.mk 80) (certificate_nonnegative p w n)))

/-- No sample-size or weight-sign restriction; includes n=0 and repeated states. -/
theorem cutoffTwo_energy_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le
      (RationalFiniteGramEnergy.energy w (fun i j => cutoffTwoKernel (p i) (p j)) n) :=
  let e := RationalFiniteGramEnergy.energy w (fun i j => cutoffTwoKernel (p i) (p j)) n
  have remove_zero : (e.sub FiniteRatio.zero).Equivalent e :=
    rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl e) rationalRingLaws.neg_zero)
      (rationalRingLaws.add_zero e)
  ratio_le_of_gap FiniteRatio.zero e (cutoffTwoCertificate p w n)
    (rationalRingLaws.trans remove_zero (cutoffTwo_energy_squares p w n))
    (cutoff_certificate_nonnegative p w n)

private theorem cutoff_add_toRatio (a b : FiniteRatio) :
    Eq (a.add b).toRatio (a.toRatio.add b.toRatio) := rfl

private theorem cutoff_mul_toRatio (a b : FiniteRatio) :
    Eq (a.mul b).toRatio (a.toRatio.mul b.toRatio) := rfl

private theorem cutoff_value_succ (a : Int) (d : Nat) :
    Eq (IntRatio.value a d.succ) (IntRatio.fraction a d) := rfl

/-- Direct correspondence to the pre-existing signed IntRatio reading. -/
theorem cutoffTwoKernel_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (cutoffTwoKernel p q).toRatio
      ((IntRatio.value Int.one 83).mul
        ((IntRatio.ofInt (Int.ofNat 3)).add
          ((IntRatio.ofInt (Int.ofNat 80)).mul (PythSpinor.kappa_spin p q)))) :=
  let base := kernel p q
  have product : Eq (cutoffEighty.mul base).toRatio
      (cutoffEighty.toRatio.mul base.toRatio) := cutoff_mul_toRatio cutoffEighty base
  have shifted : Eq (cutoffThree.add (cutoffEighty.mul base)).toRatio
      (cutoffThree.toRatio.add (cutoffEighty.toRatio.mul base.toRatio)) :=
    (cutoff_add_toRatio cutoffThree (cutoffEighty.mul base)).trans
      (congrArg (IntRatio.add cutoffThree.toRatio) product)
  have projected : Eq (cutoffTwoKernel p q).toRatio
      (cutoffInv83.toRatio.mul
        (cutoffThree.toRatio.add (cutoffEighty.toRatio.mul base.toRatio))) :=
    (cutoff_mul_toRatio cutoffInv83 (cutoffThree.add (cutoffEighty.mul base))).trans
      (congrArg (IntRatio.mul cutoffInv83.toRatio) shifted)
  have reciprocal : IntRatio.Equivalent cutoffInv83.toRatio (IntRatio.value Int.one 83) :=
    equivalent_of_eq (cutoff_value_succ Int.one 82).symm
  (equivalent_of_eq projected).trans
    (IntRatio.mul_congr reciprocal
      (IntRatio.add_congr (IntRatio.equivalent_refl cutoffThree.toRatio)
        (IntRatio.mul_congr (IntRatio.equivalent_refl cutoffEighty.toRatio) (kernel_toRatio p q))))

/-- The existing multiplication constructor multiplies the positive radii. -/
theorem radius_mul (p q : PythSpinor) :
    Eq (p.mul q).radius (p.radius.mul q.radius) :=
  Int.ofNat_inj.mp (IntRatio.denominator_mul p.radiusPred q.radiusPred)

private theorem cutoff_dot_numerator_self (p : PythSpinor) :
    Eq (p.num.dot p.num) (Int.ofNat (p.radius.mul p.radius)) :=
  p.num.normSq_cast.symm.trans (congrArg Int.ofNat p.normSq_eq)

/-- The four normalized signed coordinates have squared norm one. -/
theorem dot_refl (p : PythSpinor) : (dot p p).Equivalent FiniteRatio.one :=
  (dot_toRatio p p).trans
    ((equivalent_of_eq (congrArg (fun d => IntRatio.value d (p.radius.mul p.radius))
      (cutoff_dot_numerator_self p))).trans
      (IntRatio.value_self (p.radius.mul p.radius)
        (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero p.radiusPred) (Nat.succ_ne_zero p.radiusPred))))

private theorem cutoff_dot_symm (p q : PythSpinor) : (dot p q).Equivalent (dot q p) :=
  (dot_toRatio p q).trans
    ((equivalent_of_eq (Eq.map₂ IntRatio.value
      (Quaternion.dot_comm p.num q.num) (Nat.mul_comm p.radius q.radius))).trans
      (dot_toRatio q p).symm)

private theorem cutoff_common_radius (r a b : Nat) :
    Eq ((r.mul a).mul (r.mul b)) ((a.mul b).mul (r.mul r)) :=
  (Nat.mul_assoc (r.mul a) r b).symm.trans
    ((congrArg (fun n => n.mul b) (Nat.mul_right_comm r a r)).trans
      ((Nat.mul_assoc (r.mul r) a b).trans (Nat.mul_comm (r.mul r) (a.mul b))))

private theorem cutoff_scaled_dot (x y a b : PythSpinor) (k : Nat)
    (hk : Not (Eq k Nat.zero))
    (hn : Eq (x.num.dot y.num) ((a.num.dot b.num).mul (Int.ofNat k)))
    (hd : Eq (x.radius.mul y.radius) ((a.radius.mul b.radius).mul k)) :
    (dot x y).Equivalent (dot a b) :=
  (dot_toRatio x y).trans
    ((equivalent_of_eq (Eq.map₂ IntRatio.value hn hd)).trans
      ((IntRatio.value_scale_of_ne_zero (a.num.dot b.num) (a.radius.mul b.radius) k hk).trans
        (dot_toRatio a b).symm))

private theorem cutoff_dot_mul_left (p a b : PythSpinor) :
    (dot (p.mul a) (p.mul b)).Equivalent (dot a b) :=
  let k := p.radius.mul p.radius
  have hn : Eq ((p.mul a).num.dot (p.mul b).num) ((a.num.dot b.num).mul (Int.ofNat k)) :=
    (Quaternion.dot_mul_left p.num a.num b.num).trans
      ((congrArg (fun d => d.mul (a.num.dot b.num)) (cutoff_dot_numerator_self p)).trans
        (Int.mul_comm (Int.ofNat k) (a.num.dot b.num)))
  have hd : Eq ((p.mul a).radius.mul (p.mul b).radius) ((a.radius.mul b.radius).mul k) :=
    (Eq.map₂ Nat.mul (radius_mul p a) (radius_mul p b)).trans
      (cutoff_common_radius p.radius a.radius b.radius)
  cutoff_scaled_dot (p.mul a) (p.mul b) a b k
    (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero p.radiusPred) (Nat.succ_ne_zero p.radiusPred)) hn hd

private theorem cutoff_dot_mul_right (p a b : PythSpinor) :
    (dot (a.mul p) (b.mul p)).Equivalent (dot a b) :=
  let k := p.radius.mul p.radius
  have hn : Eq ((a.mul p).num.dot (b.mul p).num) ((a.num.dot b.num).mul (Int.ofNat k)) :=
    (Quaternion.dot_mul_right p.num a.num b.num).trans
      ((congrArg (fun d => d.mul (a.num.dot b.num)) (cutoff_dot_numerator_self p)).trans
        (Int.mul_comm (Int.ofNat k) (a.num.dot b.num)))
  have hd : Eq ((a.mul p).radius.mul (b.mul p).radius) ((a.radius.mul b.radius).mul k) :=
    (Eq.map₂ Nat.mul (radius_mul a p) (radius_mul b p)).trans
      ((Eq.map₂ Nat.mul (Nat.mul_comm a.radius p.radius) (Nat.mul_comm b.radius p.radius)).trans
        (cutoff_common_radius p.radius a.radius b.radius))
  cutoff_scaled_dot (a.mul p) (b.mul p) a b k
    (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero p.radiusPred) (Nat.succ_ne_zero p.radiusPred)) hn hd

private theorem cutoff_kernel_congr_dot {p q a b : PythSpinor}
    (h : (dot p q).Equivalent (dot a b)) : (kernel p q).Equivalent (kernel a b) :=
  rationalRingLaws.mul_congr (rationalRingLaws.refl half)
    (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) h)

private theorem cutoff_congr_kernel {p q a b : PythSpinor}
    (h : (kernel p q).Equivalent (kernel a b)) :
    (cutoffTwoKernel p q).Equivalent (cutoffTwoKernel a b) :=
  rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83)
    (rationalRingLaws.add_congr (rationalRingLaws.refl cutoffThree)
      (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffEighty) h))

private theorem cutoff_half_twice :
    (half.mul (FiniteRatio.one.add FiniteRatio.one)).Equivalent FiniteRatio.one := rfl

private theorem cutoff_base_refl (p : PythSpinor) : (kernel p p).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl half)
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) (dot_refl p)))
    cutoff_half_twice

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem cutoff_diagonal_value :
    Eq (cutoffInv83.mul (cutoffThree.add cutoffEighty)).toRatio
      (IntRatio.value (Int.ofNat 83) 83) := rfl

private theorem cutoff_diagonal_one :
    (cutoffInv83.mul (cutoffThree.add cutoffEighty)).Equivalent FiniteRatio.one :=
  (equivalent_of_eq cutoff_diagonal_value).trans
    (IntRatio.value_self 83 (Nat.succ_ne_zero 82))

/-- The repaired rational-spinor reading has unit diagonal. -/
theorem cutoffTwo_kernel_refl (p : PythSpinor) :
    (cutoffTwoKernel p p).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffInv83)
      (rationalRingLaws.add_congr (rationalRingLaws.refl cutoffThree)
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr (rationalRingLaws.refl cutoffEighty) (cutoff_base_refl p))
          (rationalRingLaws.mul_one cutoffEighty))))
    cutoff_diagonal_one

theorem cutoffTwo_kernel_symm (p q : PythSpinor) :
    (cutoffTwoKernel p q).Equivalent (cutoffTwoKernel q p) :=
  cutoff_congr_kernel (cutoff_kernel_congr_dot (cutoff_dot_symm p q))

/-- A common left unit-quaternion multiplication preserves the repaired reading. -/
theorem cutoffTwo_kernel_mul_left (p a b : PythSpinor) :
    (cutoffTwoKernel (p.mul a) (p.mul b)).Equivalent (cutoffTwoKernel a b) :=
  cutoff_congr_kernel (cutoff_kernel_congr_dot (cutoff_dot_mul_left p a b))

/-- A common right unit-quaternion multiplication preserves the repaired reading. -/
theorem cutoffTwo_kernel_mul_right (p a b : PythSpinor) :
    (cutoffTwoKernel (a.mul p) (b.mul p)).Equivalent (cutoffTwoKernel a b) :=
  cutoff_congr_kernel (cutoff_kernel_congr_dot (cutoff_dot_mul_right p a b))

end Omega.LagrangeSchur.RationalSpinorGram

/-! The projective cutoff-two repair uses twice the character correction before
evenization. Its diagonal is 23/40, and its normalized reading is (21+2c²)/23.
The certificate below is weighted; it is not an ordinary eleven-coordinate map. -/

namespace Omega.LagrangeSchur.RationalSpinorGram

open Polynomial

/-- The projective cutoff-two reading on the existing finite spinor carrier. -/
def projectiveCutoffTwoKernel (p q : PythSpinor) : FiniteRatio :=
  (⟨Int.one, 22⟩ : FiniteRatio).mul
    ((FiniteRatio.ofInt (Int.ofNat 21)).add
      ((FiniteRatio.ofInt Int.two).mul (dot p q).square))

/-- The even part of F₂ + 2R₂, before normalization. -/
def projectiveCutoffTwoEvenRepair (p q : PythSpinor) : FiniteRatio :=
  half.mul
    (((cutoffTwoOriginal p q).add
      ((FiniteRatio.ofInt Int.two).mul (cutoffTwoCorrection p q))).add
     ((cutoffTwoOriginal p (PythSpinor.antipode.mul q)).add
      ((FiniteRatio.ofInt Int.two).mul
        (cutoffTwoCorrection p (PythSpinor.antipode.mul q)))))

private abbrev projectiveInv23 : FiniteRatio := ⟨Int.one, 22⟩
private abbrev projectiveTwo : FiniteRatio := FiniteRatio.ofInt Int.two
private abbrev projectiveTwenty : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 20)
private abbrev projectiveTwentyOne : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 21)

private theorem projective_square_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (dot p q).square.toRatio (PythSpinor.kappa_proj p q) :=
  (IntRatio.mul_congr (dot_toRatio p q) (dot_toRatio p q)).trans
    ((PythSpinor.quadratic_kernel p q).trans
      (IntRatio.mul_congr (PythSpinor.spin_affine p q)
        (PythSpinor.spin_affine p q))).symm

/-- The reading is the affine transform (21 + 2κ_proj)/23 of the existing kernel. -/
theorem projectiveCutoffTwoKernel_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (projectiveCutoffTwoKernel p q).toRatio
      ((IntRatio.fraction Int.one 22).mul
        ((IntRatio.ofInt (Int.ofNat 21)).add
          ((IntRatio.ofInt Int.two).mul (PythSpinor.kappa_proj p q)))) :=
  IntRatio.mul_congr (IntRatio.equivalent_refl projectiveInv23.toRatio)
    (IntRatio.add_congr (IntRatio.equivalent_refl projectiveTwentyOne.toRatio)
      (IntRatio.mul_congr (IntRatio.equivalent_refl projectiveTwo.toRatio)
        (projective_square_toRatio p q)))

private theorem projective_congr_proj {p q a b : PythSpinor}
    (h : IntRatio.Equivalent (PythSpinor.kappa_proj p q) (PythSpinor.kappa_proj a b)) :
    (projectiveCutoffTwoKernel p q).Equivalent (projectiveCutoffTwoKernel a b) :=
  (projectiveCutoffTwoKernel_toRatio p q).trans
    ((IntRatio.mul_congr (IntRatio.equivalent_refl projectiveInv23.toRatio)
      (IntRatio.add_congr (IntRatio.equivalent_refl projectiveTwentyOne.toRatio)
        (IntRatio.mul_congr (IntRatio.equivalent_refl projectiveTwo.toRatio) h))).trans
      (projectiveCutoffTwoKernel_toRatio a b).symm)

private theorem projective_congr_dot {p q a b : PythSpinor}
    (h : (dot p q).Equivalent (dot a b)) :
    (projectiveCutoffTwoKernel p q).Equivalent (projectiveCutoffTwoKernel a b) :=
  rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveInv23)
    (rationalRingLaws.add_congr (rationalRingLaws.refl projectiveTwentyOne)
      (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo)
        (rationalRingLaws.mul_congr h h)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_diagonal_value :
    Eq (projectiveInv23.mul (projectiveTwentyOne.add projectiveTwo)).toRatio
      (IntRatio.value (Int.ofNat 23) 23) := rfl

private theorem projective_diagonal_one :
    (projectiveInv23.mul (projectiveTwentyOne.add projectiveTwo)).Equivalent FiniteRatio.one :=
  (equivalent_of_eq projective_diagonal_value).trans
    (IntRatio.value_self 23 (Nat.succ_ne_zero 22))

/-- Unit diagonal follows from the existing Pythagorean spinor invariant. -/
theorem projectiveCutoffTwo_kernel_refl (p : PythSpinor) :
    (projectiveCutoffTwoKernel p p).Equivalent FiniteRatio.one :=
  have squareOne : (dot p p).square.Equivalent FiniteRatio.one :=
    (projective_square_toRatio p p).trans (Ternion.kappa_refl p.num p.nonzero)
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveInv23)
      (rationalRingLaws.add_congr (rationalRingLaws.refl projectiveTwentyOne)
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo)
            squareOne)
          (rationalRingLaws.mul_one projectiveTwo))))
    projective_diagonal_one

theorem projectiveCutoffTwo_kernel_symm (p q : PythSpinor) :
    (projectiveCutoffTwoKernel p q).Equivalent (projectiveCutoffTwoKernel q p) :=
  projective_congr_proj (Ternion.kappa_symm p.num q.num)

/-- Existing signed homogeneous equality preserves this reading. -/
theorem projectiveCutoffTwo_kernel_equivalent {p q a b : PythSpinor}
    (h : PythSpinor.Equivalent p a) (g : PythSpinor.Equivalent q b) :
    (projectiveCutoffTwoKernel p q).Equivalent (projectiveCutoffTwoKernel a b) :=
  projective_congr_proj (Ternion.kappa_congr
    (Ternion.RayEquiv.intro p.nonzero a.nonzero (Int.ofNat a.radius) (Int.ofNat p.radius)
      (Int.ofNat_succ_ne_zero a.radiusPred) (Int.ofNat_succ_ne_zero p.radiusPred) h)
    (Ternion.RayEquiv.intro q.nonzero b.nonzero (Int.ofNat b.radius) (Int.ofNat q.radius)
      (Int.ofNat_succ_ne_zero b.radiusPred) (Int.ofNat_succ_ne_zero q.radiusPred) g))

/-- The existing projective ray relation is sufficient; no converse is asserted. -/
theorem projectiveCutoffTwo_kernel_ray {p q a b : PythSpinor}
    (h : Ternion.RayEquiv p.num a.num) (g : Ternion.RayEquiv q.num b.num) :
    (projectiveCutoffTwoKernel p q).Equivalent (projectiveCutoffTwoKernel a b) :=
  projective_congr_proj (Ternion.kappa_congr h g)

private theorem projective_neg_one_ne_zero : Not (Eq Int.one.neg Int.zero) :=
  Int.negSucc_ne_zero Nat.zero

/-- The actual antipodal spinor action leaves the first projective reading unchanged. -/
theorem projectiveCutoffTwo_kernel_antipode_left (p q : PythSpinor) :
    (projectiveCutoffTwoKernel (PythSpinor.antipode.mul p) q).Equivalent
      (projectiveCutoffTwoKernel p q) :=
  projective_congr_proj
    ((equivalent_of_eq (congrArg (fun a => Ternion.kappa a q.num)
      (Quaternion.scalar_mul Int.one.neg p.num))).trans
      (Ternion.kappa_scale_left Int.one.neg p.num q.num projective_neg_one_ne_zero))

theorem projectiveCutoffTwo_kernel_antipode_right (p q : PythSpinor) :
    (projectiveCutoffTwoKernel p (PythSpinor.antipode.mul q)).Equivalent
      (projectiveCutoffTwoKernel p q) :=
  (projectiveCutoffTwo_kernel_symm p (PythSpinor.antipode.mul q)).trans
    ((projectiveCutoffTwo_kernel_antipode_left q p).trans
      (projectiveCutoffTwo_kernel_symm q p))

theorem projectiveCutoffTwo_kernel_mul_left (p a b : PythSpinor) :
    (projectiveCutoffTwoKernel (p.mul a) (p.mul b)).Equivalent
      (projectiveCutoffTwoKernel a b) :=
  projective_congr_dot (cutoff_dot_mul_left p a b)

theorem projectiveCutoffTwo_kernel_mul_right (p a b : PythSpinor) :
    (projectiveCutoffTwoKernel (a.mul p) (b.mul p)).Equivalent
      (projectiveCutoffTwoKernel a b) :=
  projective_congr_dot (cutoff_dot_mul_right p a b)

private theorem projective_value_neg (a : Int) (d : Nat) :
    Eq (IntRatio.value a d).neg (IntRatio.value a.neg d) :=
  Nat.rec (motive := fun d => Eq (IntRatio.value a d).neg (IntRatio.value a.neg d))
    rfl (fun _ _ => rfl) d

private theorem projective_dot_antipode (p q : PythSpinor) :
    (dot p (PythSpinor.antipode.mul q)).Equivalent (dot p q).neg :=
  have hn : Eq (p.num.dot (PythSpinor.antipode.mul q).num) (p.num.dot q.num).neg :=
    (congrArg (p.num.dot) (Quaternion.scalar_mul Int.one.neg q.num)).trans
      ((Quaternion.dot_comm p.num (Quaternion.scale Int.one.neg q.num)).trans
        ((Quaternion.dot_scale Int.one.neg q.num p.num).trans
          ((Int.neg_mul Int.one (q.num.dot p.num)).trans
            (congrArg Int.neg ((Int.one_mul (q.num.dot p.num)).trans
              (Quaternion.dot_comm q.num p.num))))))
  have hd : Eq (p.radius.mul (PythSpinor.antipode.mul q).radius) (p.radius.mul q.radius) :=
    congrArg p.radius.mul ((radius_mul PythSpinor.antipode q).trans (Nat.one_mul q.radius))
  (dot_toRatio p (PythSpinor.antipode.mul q)).trans
    ((equivalent_of_eq (Eq.map₂ IntRatio.value hn hd)).trans
      ((equivalent_of_eq (projective_value_neg (p.num.dot q.num) (p.radius.mul q.radius)).symm).trans
        (IntRatio.neg_congr (dot_toRatio p q).symm)))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_forty_twentieth :
    (cutoffForty.mul cutoffInv20).Equivalent projectiveTwo := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_forty_twice_eightieth :
    (cutoffForty.mul (projectiveTwo.mul cutoffInv80)).Equivalent FiniteRatio.one := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_repair_constants :
    And (((projectiveTwo.mul cutoffEleven).sub FiniteRatio.one).Equivalent projectiveTwentyOne)
      (And ((projectiveTwo.mul cutoffTen).Equivalent projectiveTwenty)
        ((cutoffFour.sub projectiveTwo).Equivalent projectiveTwo)) :=
  And.intro rfl (And.intro rfl rfl)

private theorem projective_repair_polynomial (c : FiniteRatio) :
    ((projectiveTwo.mul ((cutoffEleven.add (cutoffTen.mul c)).sub c.square)).add
      ((cutoffFour.mul c.square).sub FiniteRatio.one)).Equivalent
      ((projectiveTwentyOne.add (projectiveTwenty.mul c)).add (projectiveTwo.mul c.square)) :=
  let vars := Variables.cons projectiveTwo (.cons cutoffEleven (.cons cutoffTen
    (.cons cutoffFour (.cons c (Variables.nil rationalRing)))))
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.add (.mul e0 (.sub (.add e1 (.mul e2 e4)) (.square e4)))
        (.sub (.mul e3 (.square e4)) .one))
      (.add (.add (.sub (.mul e0 e1) .one) (.mul (.mul e0 e2) e4))
        (.mul (.sub e3 e0) (.square e4))) rfl)
    (rationalRingLaws.add_congr
      (rationalRingLaws.add_congr projective_repair_constants.left
        (rationalRingLaws.mul_congr projective_repair_constants.right.left (rationalRingLaws.refl c)))
      (rationalRingLaws.mul_congr projective_repair_constants.right.right
        (rationalRingLaws.refl c.square)))

private theorem projective_scaled_repair (p q : PythSpinor) :
    (cutoffForty.mul ((cutoffTwoOriginal p q).add
      (projectiveTwo.mul (cutoffTwoCorrection p q)))).Equivalent
      ((projectiveTwentyOne.add (projectiveTwenty.mul (dot p q))).add
        (projectiveTwo.mul (dot p q).square)) :=
  let c := dot p q
  let f := (cutoffEleven.add (cutoffTen.mul c)).sub c.square
  let r := (cutoffFour.mul c.square).sub FiniteRatio.one
  let vars := Variables.cons cutoffForty (.cons cutoffInv20 (.cons f
    (.cons projectiveTwo (.cons cutoffInv80 (.cons r (Variables.nil rationalRing))))))
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.mul e0 (.add (.mul e1 e2) (.mul e3 (.mul e4 e5))))
      (.add (.mul (.mul e0 e1) e2) (.mul (.mul e0 (.mul e3 e4)) e5)) rfl)
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr
        (rationalRingLaws.mul_congr projective_forty_twentieth (rationalRingLaws.refl f))
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr projective_forty_twice_eightieth (rationalRingLaws.refl r))
          (rationalRingLaws.one_mul r)))
      (projective_repair_polynomial c))

private theorem projective_even_polynomial (c : FiniteRatio) :
    (half.mul
      (((projectiveTwentyOne.add (projectiveTwenty.mul c)).add (projectiveTwo.mul c.square)).add
       ((projectiveTwentyOne.add (projectiveTwenty.mul c.neg)).add (projectiveTwo.mul c.neg.square)))).Equivalent
      (projectiveTwentyOne.add (projectiveTwo.mul c.square)) :=
  let vars := Variables.cons half (.cons projectiveTwentyOne (.cons projectiveTwenty
    (.cons projectiveTwo (.cons c (Variables.nil rationalRing)))))
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.mul e0 (.add (.add (.add e1 (.mul e2 e4)) (.mul e3 (.square e4)))
        (.add (.add e1 (.mul e2 (.neg e4))) (.mul e3 (.square (.neg e4))))))
      (.mul (.mul e0 (.add .one .one)) (.add e1 (.mul e3 (.square e4)))) rfl)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr cutoff_half_twice
        (rationalRingLaws.refl (projectiveTwentyOne.add (projectiveTwo.mul c.square))))
      (rationalRingLaws.one_mul _))

/-- The normalization is applied to the even part of F₂ + 2R₂. -/
theorem projectiveCutoffTwoKernel_repair_identity (p q : PythSpinor) :
    (projectiveCutoffTwoKernel p q).Equivalent
      (((⟨Int.one, 22⟩ : FiniteRatio).mul (FiniteRatio.ofInt (Int.ofNat 40))).mul
        (projectiveCutoffTwoEvenRepair p q)) :=
  let f := (cutoffTwoOriginal p q).add (projectiveTwo.mul (cutoffTwoCorrection p q))
  let g := (cutoffTwoOriginal p (PythSpinor.antipode.mul q)).add
    (projectiveTwo.mul (cutoffTwoCorrection p (PythSpinor.antipode.mul q)))
  let vars := Variables.cons projectiveInv23 (.cons cutoffForty
    (.cons half (.cons f (.cons g (Variables.nil rationalRing)))))
  have expanded := prove rationalRing rationalRingLaws vars
    (.mul (.mul e0 e1) (.mul e2 (.add e3 e4)))
    (.mul e0 (.mul e2 (.add (.mul e1 e3) (.mul e1 e4)))) rfl
  have negative := projective_dot_antipode p q
  have odd := rationalRingLaws.add_congr
    (rationalRingLaws.add_congr (rationalRingLaws.refl projectiveTwentyOne)
      (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwenty) negative))
    (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo)
      (rationalRingLaws.mul_congr negative negative))
  rationalRingLaws.symm (rationalRingLaws.trans expanded
    (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveInv23)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.refl half)
          (rationalRingLaws.add_congr (projective_scaled_repair p q)
            (rationalRingLaws.trans (projective_scaled_repair p (PythSpinor.antipode.mul q)) odd)))
        (projective_even_polynomial (dot p q)))))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_twenty_three_fortieth :
    ((⟨Int.one, 39⟩ : FiniteRatio).mul
      (projectiveTwentyOne.add projectiveTwo)).Equivalent
      (⟨Int.ofNat 23, 39⟩ : FiniteRatio) := rfl

/-- The unnormalized even repair has diagonal 23/40. -/
theorem projectiveCutoffTwoEvenRepair_refl (p : PythSpinor) :
    (projectiveCutoffTwoEvenRepair p p).Equivalent (⟨Int.ofNat 23, 39⟩ : FiniteRatio) :=
  let f := (cutoffTwoOriginal p p).add (projectiveTwo.mul (cutoffTwoCorrection p p))
  let g := (cutoffTwoOriginal p (PythSpinor.antipode.mul p)).add
    (projectiveTwo.mul (cutoffTwoCorrection p (PythSpinor.antipode.mul p)))
  have scaled := rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl half)
      (rationalRingLaws.add_congr (projective_scaled_repair p p)
        (rationalRingLaws.trans (projective_scaled_repair p (PythSpinor.antipode.mul p))
          (rationalRingLaws.add_congr
            (rationalRingLaws.add_congr (rationalRingLaws.refl projectiveTwentyOne)
              (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwenty)
                (projective_dot_antipode p p)))
            (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo)
              (rationalRingLaws.mul_congr (projective_dot_antipode p p)
                (projective_dot_antipode p p)))))))
    (rationalRingLaws.trans (projective_even_polynomial (dot p p))
      (rationalRingLaws.add_congr (rationalRingLaws.refl projectiveTwentyOne)
        (rationalRingLaws.trans
          (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo)
            (rationalRingLaws.trans
              (rationalRingLaws.mul_congr (dot_refl p) (dot_refl p))
              (rationalRingLaws.mul_one FiniteRatio.one)))
          (rationalRingLaws.mul_one projectiveTwo))))
  let inv : FiniteRatio := ⟨Int.one, 39⟩
  have cancel : (inv.mul cutoffForty).Equivalent FiniteRatio.one :=
    (equivalent_of_eq ((IntRatio.value_mul Int.one (Int.ofNat 40) 40 Nat.zero.succ).trans
      (Eq.map₂ IntRatio.value (Int.one_mul (Int.ofNat 40)) (Nat.mul_one 40)))).trans
        (IntRatio.value_self 40 (Nat.succ_ne_zero 39))
  let vars := Variables.cons inv (.cons cutoffForty (.cons half
    (.cons f (.cons g (Variables.nil rationalRing)))))
  have rearrange := prove rationalRing rationalRingLaws vars
    (.mul e0 (.mul e2 (.add (.mul e1 e3) (.mul e1 e4))))
    (.mul (.mul e0 e1) (.mul e2 (.add e3 e4))) rfl
  have undo := rationalRingLaws.trans rearrange
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr cancel (rationalRingLaws.refl (half.mul (f.add g))))
      (rationalRingLaws.one_mul (half.mul (f.add g))))
  rationalRingLaws.trans (rationalRingLaws.symm undo)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl inv) scaled)
      projective_twenty_three_fortieth)

/-- The constant, four diagonal and six mixed signed-weight moments.
Their coefficients are 21, 2 and 4; this is a weighted certificate. -/
def projectiveCutoffTwoMomentCertificate (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) : FiniteRatio :=
  (⟨Int.one, 22⟩ : FiniteRatio).mul
    (((FiniteRatio.ofInt (Int.ofNat 21)).mul
        (sumRange FiniteRatio.zero FiniteRatio.add w n).square).add
      (((FiniteRatio.ofInt Int.two).mul
        ((((moment w (fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.w)) n).square).add
          ((moment w (fun i => (coordinate (p i) (p i).num.x).mul (coordinate (p i) (p i).num.x)) n).square)).add
          (((moment w (fun i => (coordinate (p i) (p i).num.y).mul (coordinate (p i) (p i).num.y)) n).square).add
          ((moment w (fun i => (coordinate (p i) (p i).num.z).mul (coordinate (p i) (p i).num.z)) n).square)))).add
       ((FiniteRatio.ofInt (Int.ofNat 4)).mul
        ((((moment w (fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.x)) n).square).add
          (((moment w (fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.y)) n).square).add
          ((moment w (fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.z)) n).square))).add
          (((moment w (fun i => (coordinate (p i) (p i).num.x).mul (coordinate (p i) (p i).num.y)) n).square).add
          (((moment w (fun i => (coordinate (p i) (p i).num.x).mul (coordinate (p i) (p i).num.z)) n).square).add
          ((moment w (fun i => (coordinate (p i) (p i).num.y).mul (coordinate (p i) (p i).num.z)) n).square)))))))

private theorem projective_square_product (a b : FiniteRatio) :
    (a.mul b).square.Equivalent (a.square.mul b.square) :=
  let vars := Variables.cons a (.cons b (Variables.nil rationalRing))
  prove rationalRing rationalRingLaws vars
    (.square (.mul e0 e1)) (.mul (.square e0) (.square e1)) rfl

private theorem projective_four_square (a b c d : FiniteRatio) :
    ((a.add b).add (c.add d)).square.Equivalent
      (((a.square.add b.square).add (c.square.add d.square)).add
        ((FiniteRatio.one.add FiniteRatio.one).mul
          (((a.mul b).add ((a.mul c).add (a.mul d))).add
            ((b.mul c).add ((b.mul d).add (c.mul d)))))) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing))))
  prove rationalRing rationalRingLaws vars
    (.square (.add (.add e0 e1) (.add e2 e3)))
    (.add (.add (.add (.square e0) (.square e1)) (.add (.square e2) (.square e3)))
      (.mul (.add .one .one)
        (.add (.add (.mul e0 e1) (.add (.mul e0 e2) (.mul e0 e3)))
          (.add (.mul e1 e2) (.add (.mul e1 e3) (.mul e2 e3)))))) rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_two_ones :
    (FiniteRatio.one.add FiniteRatio.one).Equivalent projectiveTwo := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem projective_two_twice : (projectiveTwo.mul projectiveTwo).Equivalent cutoffFour := rfl

private theorem projective_dot_square (p q : PythSpinor) :
    (dot p q).square.Equivalent
      ((((((coordinate p p.num.w).mul (coordinate p p.num.w)).mul ((coordinate q q.num.w).mul (coordinate q q.num.w))).add
          (((coordinate p p.num.x).mul (coordinate p p.num.x)).mul ((coordinate q q.num.x).mul (coordinate q q.num.x)))).add
          ((((coordinate p p.num.y).mul (coordinate p p.num.y)).mul ((coordinate q q.num.y).mul (coordinate q q.num.y))).add
          (((coordinate p p.num.z).mul (coordinate p p.num.z)).mul ((coordinate q q.num.z).mul (coordinate q q.num.z))))).add (projectiveTwo.mul (((((coordinate p p.num.w).mul (coordinate p p.num.x)).mul ((coordinate q q.num.w).mul (coordinate q q.num.x))).add
          ((((coordinate p p.num.w).mul (coordinate p p.num.y)).mul ((coordinate q q.num.w).mul (coordinate q q.num.y))).add
          (((coordinate p p.num.w).mul (coordinate p p.num.z)).mul ((coordinate q q.num.w).mul (coordinate q q.num.z))))).add
          ((((coordinate p p.num.x).mul (coordinate p p.num.y)).mul ((coordinate q q.num.x).mul (coordinate q q.num.y))).add
          ((((coordinate p p.num.x).mul (coordinate p p.num.z)).mul ((coordinate q q.num.x).mul (coordinate q q.num.z))).add
          (((coordinate p p.num.y).mul (coordinate p p.num.z)).mul ((coordinate q q.num.y).mul (coordinate q q.num.z)))))))) :=
  let aw := coordinate p p.num.w
  let ax := coordinate p p.num.x
  let ay := coordinate p p.num.y
  let az := coordinate p p.num.z
  let bw := coordinate q q.num.w
  let bx := coordinate q q.num.x
  let bY := coordinate q q.num.y
  let bz := coordinate q q.num.z
  rationalRingLaws.trans
    (projective_four_square (aw.mul bw) (ax.mul bx) (ay.mul bY) (az.mul bz))
    (rationalRingLaws.add_congr
      (rationalRingLaws.add_congr (rationalRingLaws.add_congr (projective_square_product aw bw) (projective_square_product ax bx)) (rationalRingLaws.add_congr (projective_square_product ay bY) (projective_square_product az bz)))
      (rationalRingLaws.mul_congr projective_two_ones
        (rationalRingLaws.add_congr (rationalRingLaws.add_congr (weighted_product aw bw ax bx) (rationalRingLaws.add_congr (weighted_product aw bw ay bY) (weighted_product aw bw az bz))) (rationalRingLaws.add_congr (weighted_product ax bx ay bY) (rationalRingLaws.add_congr (weighted_product ax bx az bz) (weighted_product ay bY az bz))))))

/-- All finite ordered-pair energies, without sign, normalization or distinctness assumptions. -/
theorem projectiveCutoffTwo_energy_moments (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => projectiveCutoffTwoKernel (p i) (p j)) n).Equivalent
      (projectiveCutoffTwoMomentCertificate p w n) :=
  let fww := fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.w)
  let kww := fun i j => (fww i).mul (fww j)
  let fxx := fun i => (coordinate (p i) (p i).num.x).mul (coordinate (p i) (p i).num.x)
  let kxx := fun i j => (fxx i).mul (fxx j)
  let fyy := fun i => (coordinate (p i) (p i).num.y).mul (coordinate (p i) (p i).num.y)
  let kyy := fun i j => (fyy i).mul (fyy j)
  let fzz := fun i => (coordinate (p i) (p i).num.z).mul (coordinate (p i) (p i).num.z)
  let kzz := fun i j => (fzz i).mul (fzz j)
  let fwx := fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.x)
  let kwx := fun i j => (fwx i).mul (fwx j)
  let fwy := fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.y)
  let kwy := fun i j => (fwy i).mul (fwy j)
  let fwz := fun i => (coordinate (p i) (p i).num.w).mul (coordinate (p i) (p i).num.z)
  let kwz := fun i j => (fwz i).mul (fwz j)
  let fxy := fun i => (coordinate (p i) (p i).num.x).mul (coordinate (p i) (p i).num.y)
  let kxy := fun i j => (fxy i).mul (fxy j)
  let fxz := fun i => (coordinate (p i) (p i).num.x).mul (coordinate (p i) (p i).num.z)
  let kxz := fun i j => (fxz i).mul (fxz j)
  let fyz := fun i => (coordinate (p i) (p i).num.y).mul (coordinate (p i) (p i).num.z)
  let kyz := fun i j => (fyz i).mul (fyz j)
  let block1 := fun i j => (kww i j).add (kxx i j)
  have hblock1 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kww kxx n)
    (rationalRingLaws.add_congr (real_rank_one w fww n) (real_rank_one w fxx n))
  let block2 := fun i j => (kyy i j).add (kzz i j)
  have hblock2 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kyy kzz n)
    (rationalRingLaws.add_congr (real_rank_one w fyy n) (real_rank_one w fzz n))
  let block3 := fun i j => (block1 i j).add (block2 i j)
  have hblock3 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w block1 block2 n)
    (rationalRingLaws.add_congr hblock1 hblock2)
  let block4 := fun i j => (kwy i j).add (kwz i j)
  have hblock4 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kwy kwz n)
    (rationalRingLaws.add_congr (real_rank_one w fwy n) (real_rank_one w fwz n))
  let block5 := fun i j => (kwx i j).add (block4 i j)
  have hblock5 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kwx block4 n)
    (rationalRingLaws.add_congr (real_rank_one w fwx n) hblock4)
  let block6 := fun i j => (kxz i j).add (kyz i j)
  have hblock6 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kxz kyz n)
    (rationalRingLaws.add_congr (real_rank_one w fxz n) (real_rank_one w fyz n))
  let block7 := fun i j => (kxy i j).add (block6 i j)
  have hblock7 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w kxy block6 n)
    (rationalRingLaws.add_congr (real_rank_one w fxy n) hblock6)
  let block8 := fun i j => (block5 i j).add (block7 i j)
  have hblock8 := rationalRingLaws.trans (RationalFiniteGramEnergy.energy_add w block5 block7 n)
    (rationalRingLaws.add_congr hblock5 hblock7)
  have ten := rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w (fun i j => (dot (p i) (p j)).square)
      (fun i j => (block3 i j).add (projectiveTwo.mul (block8 i j)))
      (fun i j => projective_dot_square (p i) (p j)) n)
    (rationalRingLaws.trans
      (RationalFiniteGramEnergy.energy_add w block3 (fun i j => projectiveTwo.mul (block8 i j)) n)
      (rationalRingLaws.add_congr hblock3
        (rationalRingLaws.trans (RationalFiniteGramEnergy.energy_scale w projectiveTwo block8 n)
          (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo) hblock8))))
  have scalarMoment : (moment w (fun _ => FiniteRatio.one) n).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add w n) :=
    RangeRing.sum_congr rationalRing rationalRingLaws _ _
      (fun i => rationalRingLaws.mul_one (w i)) n
  have scalar := rationalRingLaws.trans (constant_energy w n)
    (rationalRingLaws.mul_congr scalarMoment scalarMoment)
  have numerator := rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_add w (fun _ _ => projectiveTwentyOne)
      (fun i j => projectiveTwo.mul (dot (p i) (p j)).square) n)
    (rationalRingLaws.add_congr
      (rationalRingLaws.trans
        (RationalFiniteGramEnergy.energy_congr w (fun _ _ => projectiveTwentyOne)
          (fun _ _ => projectiveTwentyOne.mul FiniteRatio.one)
          (fun _ _ => rationalRingLaws.symm (rationalRingLaws.mul_one projectiveTwentyOne)) n)
        (rationalRingLaws.trans
          (RationalFiniteGramEnergy.energy_scale w projectiveTwentyOne (fun _ _ => FiniteRatio.one) n)
          (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwentyOne) scalar)))
      (rationalRingLaws.trans
        (RationalFiniteGramEnergy.energy_scale w projectiveTwo (fun i j => (dot (p i) (p j)).square) n)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveTwo) ten)))
  let d := (((moment w fww n).square).add ((moment w fxx n).square)).add (((moment w fyy n).square).add ((moment w fzz n).square))
  let m := (((moment w fwx n).square).add (((moment w fwy n).square).add ((moment w fwz n).square))).add (((moment w fxy n).square).add (((moment w fxz n).square).add ((moment w fyz n).square)))
  let vars := Variables.cons projectiveTwo (.cons d (.cons m (Variables.nil rationalRing)))
  have regroup := rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.mul e0 (.add e1 (.mul e0 e2)))
      (.add (.mul e0 e1) (.mul (.mul e0 e0) e2)) rfl)
    (rationalRingLaws.add_congr (rationalRingLaws.refl (projectiveTwo.mul d))
      (rationalRingLaws.mul_congr projective_two_twice (rationalRingLaws.refl m)))
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_scale w projectiveInv23
      (fun i j => projectiveTwentyOne.add (projectiveTwo.mul (dot (p i) (p j)).square)) n)
    (rationalRingLaws.mul_congr (rationalRingLaws.refl projectiveInv23)
      (rationalRingLaws.trans numerator
        (rationalRingLaws.add_congr
          (rationalRingLaws.refl (projectiveTwentyOne.mul
            (sumRange FiniteRatio.zero FiniteRatio.add w n).square)) regroup)))

private theorem projective_certificate_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    RatioNonneg (projectiveCutoffTwoMomentCertificate p w n) :=
  ratio_nonneg_mul _ _ (Int.NonNeg.mk 1)
    (ratio_nonneg_add _ _
      (ratio_nonneg_mul _ _ (Int.NonNeg.mk 21) (ratio_nonneg_square _))
      (ratio_nonneg_add _ _
        (ratio_nonneg_mul _ _ (Int.NonNeg.mk 2) (ratio_nonneg_add _ _ (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_square _)) (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_square _))))
        (ratio_nonneg_mul _ _ (Int.NonNeg.mk 4) (ratio_nonneg_add _ _ (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_square _))) (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_add _ _ (ratio_nonneg_square _) (ratio_nonneg_square _)))))))

/-- Universal finite Gram nonnegativity, including n=0, repeated states and signed weights. -/
theorem projectiveCutoffTwo_energy_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le (RationalFiniteGramEnergy.energy w
      (fun i j => projectiveCutoffTwoKernel (p i) (p j)) n) :=
  let e := RationalFiniteGramEnergy.energy w (fun i j => projectiveCutoffTwoKernel (p i) (p j)) n
  have remove_zero : (e.sub FiniteRatio.zero).Equivalent e :=
    rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl e) rationalRingLaws.neg_zero)
      (rationalRingLaws.add_zero e)
  ratio_le_of_gap FiniteRatio.zero e (projectiveCutoffTwoMomentCertificate p w n)
    (rationalRingLaws.trans remove_zero (projectiveCutoffTwo_energy_moments p w n))
    (projective_certificate_nonnegative p w n)

end Omega.LagrangeSchur.RationalSpinorGram
