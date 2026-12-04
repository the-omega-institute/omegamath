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

private theorem cutoff_radius_mul (p q : PythSpinor) :
    Eq (p.mul q).radius (p.radius.mul q.radius) :=
  Int.ofNat_inj.mp (IntRatio.denominator_mul p.radiusPred q.radiusPred)

private theorem cutoff_dot_numerator_self (p : PythSpinor) :
    Eq (p.num.dot p.num) (Int.ofNat (p.radius.mul p.radius)) :=
  p.num.normSq_cast.symm.trans (congrArg Int.ofNat p.normSq_eq)

private theorem cutoff_dot_refl (p : PythSpinor) : (dot p p).Equivalent FiniteRatio.one :=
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
    (Eq.map₂ Nat.mul (cutoff_radius_mul p a) (cutoff_radius_mul p b)).trans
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
    (Eq.map₂ Nat.mul (cutoff_radius_mul a p) (cutoff_radius_mul b p)).trans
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
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one) (cutoff_dot_refl p)))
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
