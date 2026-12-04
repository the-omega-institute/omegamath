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

Six standard rational coordinates for the existing signed spinor reading.
The finite Gram consequences reuse the established five-moment certificate.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalSpinorFeatureSix

open Polynomial

/-- Six scalar coordinates, stored in three existing coordinate pairs. -/
structure Feature6 where
  pair01 : CoordinatePair FiniteRatio
  pair23 : CoordinatePair FiniteRatio
  pair45 : CoordinatePair FiniteRatio

/-- A rational standard-dot realization of the signed affine reading. -/
def feature6 (p : PythSpinor) : Feature6 :=
  let h := RationalSpinorGram.half
  let w := RationalSpinorGram.coordinate p p.num.w
  let x := RationalSpinorGram.coordinate p p.num.x
  let y := RationalSpinorGram.coordinate p p.num.y
  let z := RationalSpinorGram.coordinate p p.num.z
  ⟨CoordinatePair.of h h,
   CoordinatePair.of (h.mul (w.add x)) (h.mul (w.sub x)),
   CoordinatePair.of (h.mul (y.add z)) (h.mul (y.sub z))⟩

private def pairedCoordinates (u v : Feature6) : Sequence (CoordinatePair FiniteRatio) :=
  Sequence.cons (CoordinatePair.of u.pair01.u v.pair01.u)
    (Sequence.cons (CoordinatePair.of u.pair01.v v.pair01.v)
      (Sequence.cons (CoordinatePair.of u.pair23.u v.pair23.u)
        (Sequence.cons (CoordinatePair.of u.pair23.v v.pair23.v)
          (Sequence.cons (CoordinatePair.of u.pair45.u v.pair45.u)
            (Sequence.cons (CoordinatePair.of u.pair45.v v.pair45.v) Sequence.nil)))))

/-- The standard dot product of precisely the six stored scalar coordinates. -/
def dot6 (u v : Feature6) : FiniteRatio :=
  (pairedCoordinates u v).sum FiniteRatio.zero FiniteRatio.add
    (fun pair => pair.u.mul pair.v)

private theorem half_add_half :
    (RationalSpinorGram.half.add RationalSpinorGram.half).Equivalent FiniteRatio.one :=
  rfl

private theorem polarized_pair (h a b c d : FiniteRatio) :
    (((h.mul (a.add b)).mul (h.mul (c.add d))).add
      ((h.mul (a.sub b)).mul (h.mul (c.sub d)))).Equivalent
      ((h.add h).mul (h.mul ((a.mul c).add (b.mul d)))) :=
  let vars := Variables.cons h (.cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing)))))
  prove rationalRing rationalRingLaws vars
    (.add
      (.mul (.mul e0 (.add e1 e2)) (.mul e0 (.add e3 e4)))
      (.mul (.mul e0 (.sub e1 e2)) (.mul e0 (.sub e3 e4))))
    (.mul (.add e0 e0) (.mul e0 (.add (.mul e1 e3) (.mul e2 e4)))) rfl

private theorem half_pair (a b c d : FiniteRatio) :
    (((RationalSpinorGram.half.mul (a.add b)).mul
        (RationalSpinorGram.half.mul (c.add d))).add
      ((RationalSpinorGram.half.mul (a.sub b)).mul
        (RationalSpinorGram.half.mul (c.sub d)))).Equivalent
      (RationalSpinorGram.half.mul ((a.mul c).add (b.mul d))) :=
  rationalRingLaws.trans (polarized_pair RationalSpinorGram.half a b c d)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr half_add_half
        (rationalRingLaws.refl (RationalSpinorGram.half.mul ((a.mul c).add (b.mul d)))))
      (rationalRingLaws.one_mul (RationalSpinorGram.half.mul ((a.mul c).add (b.mul d)))))

private theorem half_squares :
    ((RationalSpinorGram.half.mul RationalSpinorGram.half).add
      (RationalSpinorGram.half.mul RationalSpinorGram.half)).Equivalent
      RationalSpinorGram.half :=
  let h := RationalSpinorGram.half
  let vars := Variables.cons h (Variables.nil rationalRing)
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.add (.mul e0 e0) (.mul e0 e0)) (.mul e0 (.add e0 e0)) rfl)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl h) half_add_half)
      (rationalRingLaws.mul_one h))

private theorem fold_six (a b c d e f : FiniteRatio) :
    (a.add (b.add (c.add (d.add (e.add (f.add FiniteRatio.zero)))))).Equivalent
      ((a.add b).add ((c.add d).add (e.add f))) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (Variables.nil rationalRing))))))
  prove rationalRing rationalRingLaws vars
    (.add e0 (.add e1 (.add e2 (.add e3 (.add e4 (.add e5 .zero))))))
    (.add (.add e0 e1) (.add (.add e2 e3) (.add e4 e5))) rfl

private theorem affine (h a b : FiniteRatio) :
    (h.add ((h.mul a).add (h.mul b))).Equivalent
      (h.mul (FiniteRatio.one.add (a.add b))) :=
  let vars := Variables.cons h (.cons a (.cons b (Variables.nil rationalRing)))
  prove rationalRing rationalRingLaws vars
    (.add e0 (.add (.mul e0 e1) (.mul e0 e2)))
    (.mul e0 (.add .one (.add e1 e2))) rfl

/-- The six-coordinate standard dot is the unchanged finite signed kernel. -/
theorem dot6_feature_kernel (p q : PythSpinor) :
    (dot6 (feature6 p) (feature6 q)).Equivalent
      (RationalSpinorGram.kernel p q) :=
  let h := RationalSpinorGram.half
  let wp := RationalSpinorGram.coordinate p p.num.w
  let xp := RationalSpinorGram.coordinate p p.num.x
  let yp := RationalSpinorGram.coordinate p p.num.y
  let zp := RationalSpinorGram.coordinate p p.num.z
  let wq := RationalSpinorGram.coordinate q q.num.w
  let xq := RationalSpinorGram.coordinate q q.num.x
  let yq := RationalSpinorGram.coordinate q q.num.y
  let zq := RationalSpinorGram.coordinate q q.num.z
  rationalRingLaws.trans
    (fold_six (h.mul h) (h.mul h)
      ((h.mul (wp.add xp)).mul (h.mul (wq.add xq)))
      ((h.mul (wp.sub xp)).mul (h.mul (wq.sub xq)))
      ((h.mul (yp.add zp)).mul (h.mul (yq.add zq)))
      ((h.mul (yp.sub zp)).mul (h.mul (yq.sub zq))))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr half_squares
        (rationalRingLaws.add_congr (half_pair wp xp wq xq) (half_pair yp zp yq zq)))
      (affine h ((wp.mul wq).add (xp.mul xq)) ((yp.mul yq).add (zp.mul zq))))

/-- Direct correspondence with the pre-existing signed spinor reading. -/
theorem dot6_feature_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (dot6 (feature6 p) (feature6 q)).toRatio
      (PythSpinor.kappa_spin p q) :=
  IntRatio.Equivalent.trans (dot6_feature_kernel p q)
    (RationalSpinorGram.kernel_toRatio p q)

/-- The new dot kernel consumes the existing five-moment certificate. -/
theorem feature_energy_squares (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => dot6 (feature6 (p i)) (feature6 (p j))) n).Equivalent
        (RationalSpinorGram.squareCertificate p w n) :=
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w _ _
      (fun i j => dot6_feature_kernel (p i) (p j)) n)
    (RationalSpinorGram.energy_squares p w n)

/-- Arbitrary finite signed weights, repeated samples and the empty family. -/
theorem feature_energy_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le
      (RationalFiniteGramEnergy.energy w
        (fun i j => dot6 (feature6 (p i)) (feature6 (p j))) n) :=
  have total := RationalFiniteGramEnergy.energy_congr w _ _
    (fun i j => dot6_feature_kernel (p i) (p j)) n
  (IntRatio.le_congr (IntRatio.equivalent_refl FiniteRatio.zero.toRatio) total).mpr
    (RationalSpinorGram.energy_nonnegative p w n)

end Omega.LagrangeSchur.RationalSpinorFeatureSix
