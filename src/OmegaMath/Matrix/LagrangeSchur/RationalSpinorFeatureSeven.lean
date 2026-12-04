/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorGram

/-!
Omega original.

Seven standard rational coordinates for the repaired cutoff-two signed reading.
Finite Gram consequences reuse the existing weighted-five-moment certificate.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalSpinorFeatureSeven

open Polynomial

/-- Seven scalar coordinates, stored as a head and three coordinate pairs. -/
structure Feature7 where
  head : FiniteRatio
  pair12 : CoordinatePair FiniteRatio
  pair34 : CoordinatePair FiniteRatio
  pair56 : CoordinatePair FiniteRatio

/-- The ordinary rational feature map for the repaired signed reading. -/
def feature7 (p : PythSpinor) : Feature7 :=
  let a : Quaternion := ⟨Int.ofNat 50, Int.ofNat 28, Int.ofNat 6, Int.zero⟩
  let u := a.mul p.num
  let h : FiniteRatio := ⟨Int.one, 82⟩
  ⟨⟨Int.ofNat 58, 82⟩,
   CoordinatePair.of ⟨Int.ofNat 14, 82⟩ ⟨Int.ofNat 3, 82⟩,
   CoordinatePair.of
     (h.mul (RationalSpinorGram.coordinate p u.w))
     (h.mul (RationalSpinorGram.coordinate p u.x)),
   CoordinatePair.of
     (h.mul (RationalSpinorGram.coordinate p u.y))
     (h.mul (RationalSpinorGram.coordinate p u.z))⟩

/-- The unweighted standard dot of precisely the seven stored coordinates. -/
def dot7 (u v : Feature7) : FiniteRatio :=
  (Sequence.cons (CoordinatePair.of u.head v.head)
    (Sequence.cons (CoordinatePair.of u.pair12.u v.pair12.u)
      (Sequence.cons (CoordinatePair.of u.pair12.v v.pair12.v)
        (Sequence.cons (CoordinatePair.of u.pair34.u v.pair34.u)
          (Sequence.cons (CoordinatePair.of u.pair34.v v.pair34.v)
            (Sequence.cons (CoordinatePair.of u.pair56.u v.pair56.u)
              (Sequence.cons (CoordinatePair.of u.pair56.v v.pair56.v)
                Sequence.nil))))))).sum
    FiniteRatio.zero FiniteRatio.add (fun pair => pair.u.mul pair.v)

/-- Coordinatewise equality of represented rational feature values. -/
def Feature7.Equivalent (u v : Feature7) : Prop :=
  And (u.head.Equivalent v.head)
    (And (u.pair12.u.Equivalent v.pair12.u)
      (And (u.pair12.v.Equivalent v.pair12.v)
        (And (u.pair34.u.Equivalent v.pair34.u)
          (And (u.pair34.v.Equivalent v.pair34.v)
            (And (u.pair56.u.Equivalent v.pair56.u)
              (u.pair56.v.Equivalent v.pair56.v))))))

private abbrev multiplier : Quaternion :=
  ⟨Int.ofNat 50, Int.ofNat 28, Int.ofNat 6, Int.zero⟩

private abbrev inv83 : FiniteRatio := ⟨Int.one, 82⟩
private abbrev c58 : FiniteRatio := ⟨Int.ofNat 58, 82⟩
private abbrev c14 : FiniteRatio := ⟨Int.ofNat 14, 82⟩
private abbrev c3 : FiniteRatio := ⟨Int.ofNat 3, 82⟩
private abbrev n43 : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 43)
private abbrev n40 : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 40)
private abbrev n3320 : FiniteRatio := FiniteRatio.ofInt (Int.ofNat 3320)

private theorem coordinate_of_scaled (p q : PythSpinor) (a b : Int)
    (h : Eq ((Int.ofNat q.radius).mul a) ((Int.ofNat p.radius).mul b)) :
    (RationalSpinorGram.coordinate p a).Equivalent
      (RationalSpinorGram.coordinate q b) :=
  (Int.mul_comm a (Int.ofNat q.radius)).trans
    (h.trans (Int.mul_comm (Int.ofNat p.radius) b))

/-- Equivalent signed homogeneous representatives give equivalent coordinates. -/
theorem feature7_respects_equivalent {p q : PythSpinor} (h : p.Equivalent q) :
    (feature7 p).Equivalent (feature7 q) :=
  have scaled : Eq
      (Quaternion.scale (Int.ofNat q.radius) (multiplier.mul p.num))
      (Quaternion.scale (Int.ofNat p.radius) (multiplier.mul q.num)) :=
    (Quaternion.scale_mul_right (Int.ofNat q.radius) multiplier p.num).symm.trans
      ((congrArg multiplier.mul h).trans
        (Quaternion.scale_mul_right (Int.ofNat p.radius) multiplier q.num))
  have hw := coordinate_of_scaled p q _ _ (congrArg Quaternion.w scaled)
  have hx := coordinate_of_scaled p q _ _ (congrArg Quaternion.x scaled)
  have hy := coordinate_of_scaled p q _ _ (congrArg Quaternion.y scaled)
  have hz := coordinate_of_scaled p q _ _ (congrArg Quaternion.z scaled)
  And.intro (rationalRingLaws.refl c58)
    (And.intro (rationalRingLaws.refl c14)
      (And.intro (rationalRingLaws.refl c3)
        (And.intro (rationalRingLaws.mul_congr (rationalRingLaws.refl inv83) hw)
          (And.intro (rationalRingLaws.mul_congr (rationalRingLaws.refl inv83) hx)
            (And.intro (rationalRingLaws.mul_congr (rationalRingLaws.refl inv83) hy)
              (rationalRingLaws.mul_congr (rationalRingLaws.refl inv83) hz))))))

private theorem equivalent_of_eq {a b : IntRatio} (h : Eq a b) :
    IntRatio.Equivalent a b :=
  Eq.subst (motive := fun x => IntRatio.Equivalent x b) h.symm
    (IntRatio.equivalent_refl b)

private theorem mul_toRatio (a b : FiniteRatio) :
    Eq (a.mul b).toRatio (a.toRatio.mul b.toRatio) := rfl

private theorem add_toRatio (a b : FiniteRatio) :
    Eq (a.add b).toRatio (a.toRatio.add b.toRatio) := rfl

private theorem int_to_value (a : Int) :
    Eq (FiniteRatio.ofInt a).toRatio (IntRatio.value a 1) := rfl

private theorem fraction_product (a b : Int) (d e : Nat) :
    Eq (((⟨a, d⟩ : FiniteRatio).mul ⟨b, e⟩).toRatio)
      (IntRatio.value (a.mul b) (d.succ.mul e.succ)) :=
  IntRatio.value_mul a b d.succ e.succ

private theorem inv83_mul_integer (a : Int) :
    Eq (inv83.mul (FiniteRatio.ofInt a)).toRatio (IntRatio.value a 83) :=
  (fraction_product Int.one a 82 Nat.zero).trans
    (Eq.map₂ IntRatio.value (Int.one_mul a) (Nat.mul_one 83))

private def raw_dot (p q : PythSpinor) (u v : Quaternion) : FiniteRatio :=
  (((RationalSpinorGram.coordinate p u.w).mul
      (RationalSpinorGram.coordinate q v.w)).add
    ((RationalSpinorGram.coordinate p u.x).mul
      (RationalSpinorGram.coordinate q v.x))).add
  (((RationalSpinorGram.coordinate p u.y).mul
      (RationalSpinorGram.coordinate q v.y)).add
    ((RationalSpinorGram.coordinate p u.z).mul
      (RationalSpinorGram.coordinate q v.z)))

private theorem raw_dot_toRatio (p q : PythSpinor) (u v : Quaternion) :
    IntRatio.Equivalent (raw_dot p q u v).toRatio
      (IntRatio.value (u.dot v) (p.radius.mul q.radius)) :=
  let r := p.radius.mul q.radius
  have first := (IntRatio.add_congr
    (equivalent_of_eq (fraction_product u.w v.w p.radiusPred q.radiusPred))
    (equivalent_of_eq (fraction_product u.x v.x p.radiusPred q.radiusPred))).trans
    (IntRatio.value_add_same (u.w.mul v.w) (u.x.mul v.x) r)
  have second := (IntRatio.add_congr
    (equivalent_of_eq (fraction_product u.y v.y p.radiusPred q.radiusPred))
    (equivalent_of_eq (fraction_product u.z v.z p.radiusPred q.radiusPred))).trans
    (IntRatio.value_add_same (u.y.mul v.y) (u.z.mul v.z) r)
  (IntRatio.add_congr first second).trans
    (IntRatio.value_add_same
      ((u.w.mul v.w).add (u.x.mul v.x))
      ((u.y.mul v.y).add (u.z.mul v.z)) r)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem multiplier_dot : Eq (multiplier.dot multiplier) (Int.ofNat 3320) := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem constant_numerator :
    Eq ((((Int.ofNat 58).mul (Int.ofNat 58)).add
      ((Int.ofNat 14).mul (Int.ofNat 14))).add
        ((Int.ofNat 3).mul (Int.ofNat 3)))
      ((Int.ofNat 43).mul (Int.ofNat 83)) := rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem variable_numerator :
    Eq (Int.ofNat 3320) ((Int.ofNat 40).mul (Int.ofNat 83)) := rfl

private theorem three_squares_toRatio (a b c : Int) (e : Nat) :
    IntRatio.Equivalent
      (((((⟨a, e⟩ : FiniteRatio).mul ⟨a, e⟩).add
        ((⟨b, e⟩ : FiniteRatio).mul ⟨b, e⟩)).add
          ((⟨c, e⟩ : FiniteRatio).mul ⟨c, e⟩)).toRatio)
      (IntRatio.value (((a.mul a).add (b.mul b)).add (c.mul c))
        (e.succ.mul e.succ)) :=
  let x : FiniteRatio := ⟨a, e⟩
  let y : FiniteRatio := ⟨b, e⟩
  let z : FiniteRatio := ⟨c, e⟩
  let d := e.succ.mul e.succ
  have first : IntRatio.Equivalent ((x.mul x).add (y.mul y)).toRatio
      (IntRatio.value ((a.mul a).add (b.mul b)) d) :=
    (equivalent_of_eq (add_toRatio (x.mul x) (y.mul y))).trans
      ((IntRatio.add_congr
        (equivalent_of_eq (fraction_product a a e e))
        (equivalent_of_eq (fraction_product b b e e))).trans
        (IntRatio.value_add_same (a.mul a) (b.mul b) d))
  (equivalent_of_eq (add_toRatio ((x.mul x).add (y.mul y)) (z.mul z))).trans
    ((IntRatio.add_congr first (equivalent_of_eq (fraction_product c c e e))).trans
      (IntRatio.value_add_same ((a.mul a).add (b.mul b)) (c.mul c) d))

private theorem constant_block :
    (((c58.mul c58).add (c14.mul c14)).add (c3.mul c3)).Equivalent
      (inv83.mul n43) :=
  let d := (83 : Nat).mul 83
  (three_squares_toRatio (Int.ofNat 58) (Int.ofNat 14) (Int.ofNat 3) 82).trans
    ((equivalent_of_eq (congrArg (fun t : Int => IntRatio.value t d)
      constant_numerator)).trans
      ((IntRatio.value_scale_of_ne_zero (Int.ofNat 43) 83 83
        (Nat.succ_ne_zero 82)).trans
        (equivalent_of_eq (inv83_mul_integer (Int.ofNat 43))).symm))

private theorem variable_coefficient :
    ((inv83.mul inv83).mul n3320).Equivalent (inv83.mul n40) :=
  let d := (83 : Nat).mul 83
  have pair : Eq (inv83.mul inv83).toRatio (IntRatio.value Int.one d) :=
    (fraction_product Int.one Int.one 82 82).trans
      (congrArg (fun a : Int => IntRatio.value a d) (Int.one_mul Int.one))
  have product : Eq ((inv83.mul inv83).mul n3320).toRatio
      (IntRatio.value (Int.ofNat 3320) d) :=
    (mul_toRatio (inv83.mul inv83) n3320).trans
      ((Eq.map₂ IntRatio.mul pair (int_to_value (Int.ofNat 3320))).trans
        ((IntRatio.value_mul Int.one (Int.ofNat 3320) d 1).trans
          (Eq.map₂ IntRatio.value (Int.one_mul (Int.ofNat 3320)) (Nat.mul_one d))))
  (equivalent_of_eq product).trans
    ((equivalent_of_eq (congrArg (fun a : Int => IntRatio.value a d)
      variable_numerator)).trans
      ((IntRatio.value_scale_of_ne_zero (Int.ofNat 40) 83 83
        (Nat.succ_ne_zero 82)).trans
        (equivalent_of_eq (inv83_mul_integer (Int.ofNat 40))).symm))

private theorem multiplied_raw_dot (p q : PythSpinor) :
    (raw_dot p q (multiplier.mul p.num) (multiplier.mul q.num)).Equivalent
      (n3320.mul (RationalSpinorGram.dot p q)) :=
  let r := p.radius.mul q.radius
  let d := p.num.dot q.num
  have numerator : Eq ((multiplier.mul p.num).dot (multiplier.mul q.num))
      ((Int.ofNat 3320).mul d) :=
    (Quaternion.dot_mul_left multiplier p.num q.num).trans
      (congrArg (fun a : Int => a.mul d) multiplier_dot)
  have product : IntRatio.Equivalent (n3320.mul (RationalSpinorGram.dot p q)).toRatio
      (IntRatio.value ((Int.ofNat 3320).mul d) r) :=
    (equivalent_of_eq (mul_toRatio n3320 (RationalSpinorGram.dot p q))).trans
      ((IntRatio.mul_congr (equivalent_of_eq (int_to_value (Int.ofNat 3320)))
        (raw_dot_toRatio p q p.num q.num)).trans
        (equivalent_of_eq ((IntRatio.value_mul (Int.ofNat 3320) d 1 r).trans
          (congrArg (IntRatio.value ((Int.ofNat 3320).mul d)) (Nat.one_mul r)))))
  (raw_dot_toRatio p q (multiplier.mul p.num) (multiplier.mul q.num)).trans
    ((equivalent_of_eq (congrArg (fun a : Int => IntRatio.value a r) numerator)).trans
      product.symm)

private theorem scaled_pair (h a b c d : FiniteRatio) :
    (((h.mul a).mul (h.mul c)).add ((h.mul b).mul (h.mul d))).Equivalent
      ((h.mul h).mul ((a.mul c).add (b.mul d))) :=
  let vars := Variables.cons h (.cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing)))))
  prove rationalRing rationalRingLaws vars
    (.add (.mul (.mul e0 e1) (.mul e0 e3)) (.mul (.mul e0 e2) (.mul e0 e4)))
    (.mul (.mul e0 e0) (.add (.mul e1 e3) (.mul e2 e4))) rfl

private theorem variable_block (p q : PythSpinor) :
    ((((inv83.mul (RationalSpinorGram.coordinate p (multiplier.mul p.num).w)).mul
        (inv83.mul (RationalSpinorGram.coordinate q (multiplier.mul q.num).w))).add
      ((inv83.mul (RationalSpinorGram.coordinate p (multiplier.mul p.num).x)).mul
        (inv83.mul (RationalSpinorGram.coordinate q (multiplier.mul q.num).x)))).add
     (((inv83.mul (RationalSpinorGram.coordinate p (multiplier.mul p.num).y)).mul
        (inv83.mul (RationalSpinorGram.coordinate q (multiplier.mul q.num).y))).add
      ((inv83.mul (RationalSpinorGram.coordinate p (multiplier.mul p.num).z)).mul
        (inv83.mul (RationalSpinorGram.coordinate q (multiplier.mul q.num).z))))).Equivalent
      ((inv83.mul n40).mul (RationalSpinorGram.dot p q)) :=
  let u := multiplier.mul p.num
  let v := multiplier.mul q.num
  let uw := RationalSpinorGram.coordinate p u.w
  let ux := RationalSpinorGram.coordinate p u.x
  let uy := RationalSpinorGram.coordinate p u.y
  let uz := RationalSpinorGram.coordinate p u.z
  let vw := RationalSpinorGram.coordinate q v.w
  let vx := RationalSpinorGram.coordinate q v.x
  let vy := RationalSpinorGram.coordinate q v.y
  let vz := RationalSpinorGram.coordinate q v.z
  rationalRingLaws.trans
    (rationalRingLaws.add_congr
      (scaled_pair inv83 uw ux vw vx) (scaled_pair inv83 uy uz vy vz))
    (rationalRingLaws.trans
      (rationalRingLaws.symm
        (rationalRingLaws.mul_add (inv83.mul inv83)
          ((uw.mul vw).add (ux.mul vx)) ((uy.mul vy).add (uz.mul vz))))
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.refl (inv83.mul inv83))
          (multiplied_raw_dot p q))
        (rationalRingLaws.trans
          (rationalRingLaws.symm
            (rationalRingLaws.mul_assoc (inv83.mul inv83) n3320
              (RationalSpinorGram.dot p q)))
          (rationalRingLaws.mul_congr variable_coefficient
            (rationalRingLaws.refl (RationalSpinorGram.dot p q))))))

private theorem fold_seven (a b c d e f g : FiniteRatio) :
    (a.add (b.add (c.add (d.add (e.add (f.add (g.add FiniteRatio.zero))))))).Equivalent
      (((a.add b).add c).add ((d.add e).add (f.add g))) :=
  let vars := Variables.cons a
    (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g (Variables.nil rationalRing)))))))
  prove rationalRing rationalRingLaws vars
    (.add e0 (.add e1 (.add e2 (.add e3 (.add e4 (.add e5 (.add e6 .zero)))))))
    (.add (.add (.add e0 e1) e2) (.add (.add e3 e4) (.add e5 e6))) rfl

private theorem affine_assemble (h a b c : FiniteRatio) :
    ((h.mul a).add ((h.mul b).mul c)).Equivalent (h.mul (a.add (b.mul c))) :=
  let vars := Variables.cons h (.cons a (.cons b (.cons c (Variables.nil rationalRing))))
  prove rationalRing rationalRingLaws vars
    (.add (.mul e0 e1) (.mul (.mul e0 e2) e3))
    (.mul e0 (.add e1 (.mul e2 e3))) rfl

/-- The seven-coordinate standard dot realizes the repaired cutoff-two kernel. -/
theorem dot7_feature_cutoffTwoKernel (p q : PythSpinor) :
    (dot7 (feature7 p) (feature7 q)).Equivalent
      (RationalSpinorGram.cutoffTwoKernel p q) :=
  let u := multiplier.mul p.num
  let v := multiplier.mul q.num
  let uw := inv83.mul (RationalSpinorGram.coordinate p u.w)
  let ux := inv83.mul (RationalSpinorGram.coordinate p u.x)
  let uy := inv83.mul (RationalSpinorGram.coordinate p u.y)
  let uz := inv83.mul (RationalSpinorGram.coordinate p u.z)
  let vw := inv83.mul (RationalSpinorGram.coordinate q v.w)
  let vx := inv83.mul (RationalSpinorGram.coordinate q v.x)
  let vy := inv83.mul (RationalSpinorGram.coordinate q v.y)
  let vz := inv83.mul (RationalSpinorGram.coordinate q v.z)
  rationalRingLaws.trans
    (fold_seven (c58.mul c58) (c14.mul c14) (c3.mul c3)
      (uw.mul vw) (ux.mul vx) (uy.mul vy) (uz.mul vz))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr constant_block (variable_block p q))
      (rationalRingLaws.trans
        (affine_assemble inv83 n43 n40 (RationalSpinorGram.dot p q))
        (rationalRingLaws.symm (RationalSpinorGram.cutoffTwoKernel_affine p q))))

/-- Direct correspondence with the existing signed spinor reading. -/
theorem dot7_feature_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (dot7 (feature7 p) (feature7 q)).toRatio
      ((IntRatio.value Int.one 83).mul
        ((IntRatio.ofInt (Int.ofNat 3)).add
          ((IntRatio.ofInt (Int.ofNat 80)).mul (PythSpinor.kappa_spin p q)))) :=
  IntRatio.Equivalent.trans (dot7_feature_cutoffTwoKernel p q)
    (RationalSpinorGram.cutoffTwoKernel_toRatio p q)

/-- Each represented signed unit quaternion has standard self-dot one. -/
theorem feature7_self (p : PythSpinor) :
    (dot7 (feature7 p) (feature7 p)).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans (dot7_feature_cutoffTwoKernel p p)
    (RationalSpinorGram.cutoffTwo_kernel_refl p)

/-- The feature energy consumes the established weighted-five-square certificate. -/
theorem feature_energy_squares (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => dot7 (feature7 (p i)) (feature7 (p j))) n).Equivalent
        (RationalSpinorGram.cutoffTwoCertificate p w n) :=
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w _ _
      (fun i j => dot7_feature_cutoffTwoKernel (p i) (p j)) n)
    (RationalSpinorGram.cutoffTwo_energy_squares p w n)

/-- The same all-pairs energy has the existing explicit 43/40 moment formula. -/
theorem feature_energy_moments (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => dot7 (feature7 (p i)) (feature7 (p j))) n).Equivalent
        (RationalSpinorGram.cutoffTwoMomentCertificate p w n) :=
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w _ _
      (fun i j => dot7_feature_cutoffTwoKernel (p i) (p j)) n)
    (RationalSpinorGram.cutoffTwo_energy_moments p w n)

/-- Arbitrary finite signed weights, repeated samples and the empty family. -/
theorem feature_energy_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le
      (RationalFiniteGramEnergy.energy w
        (fun i j => dot7 (feature7 (p i)) (feature7 (p j))) n) :=
  have total := RationalFiniteGramEnergy.energy_congr w _ _
    (fun i j => dot7_feature_cutoffTwoKernel (p i) (p j)) n
  (IntRatio.le_congr (IntRatio.equivalent_refl FiniteRatio.zero.toRatio) total).mpr
    (RationalSpinorGram.cutoffTwo_energy_nonnegative p w n)

end Omega.LagrangeSchur.RationalSpinorFeatureSeven
