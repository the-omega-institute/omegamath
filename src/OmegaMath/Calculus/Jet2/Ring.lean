/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.Jet2.Instances
public import OmegaMath.Calculus.Jet2.Operations

/-!
Omega original.

The jets with extended ratio coefficients contain the ring of jets over the finite ratios: the
latter are exactly the jets with three finite coefficients, with the same operations and the same
equality. The general inverse formula agrees with the inverse of the extended jets, and the unit
criterion carries over to them.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace IntRatio

/-- A product of extended ratios is finite only when both factors are. -/
theorem finite_of_mul {x y : IntRatio} (h : (x.mul y).Finite) : And x.Finite y.Finite :=
  (IntRatio.rec (motive := fun x => (x.mul y).Finite → And x.Finite y.Finite)
    (fun h => False.elim h)
    (fun a b => IntRatio.rec
      (motive := fun y => ((fraction a b).mul y).Finite → And (fraction a b).Finite y.Finite)
      (fun h => False.elim h) (fun _ _ _ => And.intro True.intro True.intro) y) x) h

/-- A sum of extended ratios is finite only when both terms are. -/
theorem finite_of_add {x y : IntRatio} (h : (x.add y).Finite) : And x.Finite y.Finite :=
  (IntRatio.rec (motive := fun x => (x.add y).Finite → And x.Finite y.Finite)
    (fun h => False.elim h)
    (fun a b => IntRatio.rec
      (motive := fun y => ((fraction a b).add y).Finite → And (fraction a b).Finite y.Finite)
      (fun h => False.elim h) (fun _ _ _ => And.intro True.intro True.intro) y) x) h

/-- Equivalent extended ratios are finite together. -/
theorem finite_congr {x y : IntRatio} (h : Equivalent x y) (hy : y.Finite) : x.Finite :=
  (IntRatio.rec (motive := fun x => Equivalent x y → x.Finite)
    (IntRatio.rec (motive := fun y => y.Finite → Equivalent undefined y → undefined.Finite)
      (fun h _ => h) (fun _ _ _ h => h) y hy) (fun _ _ _ => True.intro) x) h

/-- A factor of one among the extended ratios is finite and nonzero. -/
theorem unit_of_mul_one {x y : IntRatio} (h : Equivalent (x.mul y) one) : x.Unit :=
  (IntRatio.rec (motive := fun x => Equivalent (x.mul y) one → x.Unit)
    (fun h => h)
    (fun a b => IntRatio.rec
      (motive := fun y => Equivalent ((fraction a b).mul y) one → (fraction a b).Unit)
      (fun h => False.elim h)
      (fun c d h e =>
        have zero : Eq ((a.mul c).mul Int.one) Int.zero :=
          (Int.mul_one (a.mul c)).trans
            ((congrArg (fun t : Int => t.mul c) e).trans (Int.zero_mul c))
        have cross : Eq ((a.mul c).mul Int.one) (Int.one.mul (denominator (mulDenPred b d))) := h
        Int.ofNat_succ_ne_zero (mulDenPred b d)
          ((Int.one_mul (denominator (mulDenPred b d))).symm.trans (cross.symm.trans zero))) y) x) h

/-- Every finite extended ratio is the image of a finite ratio. -/
theorem exists_toRatio_eq {x : IntRatio} (h : x.Finite) :
    Exists fun y : FiniteRatio => Eq y.toRatio x :=
  (IntRatio.rec (motive := fun x => x.Finite → Exists fun y : FiniteRatio => Eq y.toRatio x)
    (fun h => False.elim h) (fun a b _ => Exists.intro ⟨a, b⟩ rfl) x) h

end IntRatio

namespace RingJet2

/-- A jet over the finite ratios, read as a jet with extended ratio coefficients. -/
def toJet2 (a : RingJet2 FiniteRatio) : Jet2 := ⟨a.j0.toRatio, a.j1.toRatio, a.j2.toRatio⟩

/-- Reading a jet in the extended ratios preserves and reflects equality. -/
theorem toJet2_equivalent_iff (a b : RingJet2 FiniteRatio) :
    Iff (Jet2.Equivalent a.toJet2 b.toJet2) (Equivalent rationalRing a b) :=
  Iff.intro (fun h => h) (fun h => h)

/-- Reading jets in the extended ratios preserves sums. -/
theorem toJet2_add (a b : RingJet2 FiniteRatio) :
    Eq (add rationalRing a b).toJet2 (a.toJet2.add b.toJet2) := rfl

/-- Reading jets in the extended ratios preserves negatives. -/
theorem toJet2_neg (a : RingJet2 FiniteRatio) :
    Eq (neg rationalRing a).toJet2 a.toJet2.neg := rfl

/-- Reading jets in the extended ratios preserves products. -/
theorem toJet2_mul (a b : RingJet2 FiniteRatio) :
    Eq (mul rationalRing a b).toJet2 (a.toJet2.mul b.toJet2) := rfl

/-- Reading jets in the extended ratios preserves constants. -/
theorem toJet2_const (c : FiniteRatio) :
    Eq (const rationalRing c).toJet2 (Jet2.const c.toRatio) := rfl

/-- The increment over the finite ratios is the increment of the extended jets. -/
theorem toJet2_eta : Eq (eta rationalRing).toJet2 Jet2.var := rfl

/-- The jets over the finite ratios are exactly the extended jets with finite coefficients. -/
theorem finite_iff_exists_toJet2 (a : Jet2) :
    Iff a.Finite (Exists fun b : RingJet2 FiniteRatio => Eq b.toJet2 a) :=
  Iff.intro
    (fun h => (IntRatio.exists_toRatio_eq h.left).elim fun x hx =>
      (IntRatio.exists_toRatio_eq h.right.left).elim fun y hy =>
        (IntRatio.exists_toRatio_eq h.right.right).elim fun z hz =>
          Exists.intro ⟨x, y, z⟩
            (Eq.subst (motive := fun t => Eq (Jet2.mk x.toRatio y.toRatio z.toRatio)
                (Jet2.mk t a.j1 a.j2)) hx
              (Eq.subst (motive := fun t => Eq (Jet2.mk x.toRatio y.toRatio z.toRatio)
                  (Jet2.mk x.toRatio t a.j2)) hy
                (congrArg (Jet2.mk x.toRatio y.toRatio) hz))))
    (fun h => h.elim fun _ hb => Eq.subst (motive := Jet2.Finite) hb
      (And.intro True.intro (And.intro True.intro True.intro)))

end RingJet2

namespace Jet2

/-- The inverse of an extended jet has the coefficients of the general inverse formula at the
reciprocal `u` of its constant coefficient, `u`, `-(u²b₁)` and `u³b₁² - u²b₂`, for every jet and
with no finiteness assumption. -/
theorem inv_equivalent (b : Jet2) :
    let u := b.j0.inv
    let s := u.mul u
    Equivalent b.inv
      ⟨u, (s.mul b.j1).neg, ((s.mul u).mul (b.j1.mul b.j1)).sub (s.mul b.j2)⟩ :=
  let u := b.j0.inv
  let s := u.mul u
  have pull (x : IntRatio) : IntRatio.Equivalent (u.mul (x.mul u)) (s.mul x) :=
    (IntRatio.mul_congr (IntRatio.equivalent_refl u) (IntRatio.mul_comm x u)).trans
      (IntRatio.mul_assoc u u x).symm
  have square : IntRatio.Equivalent (u.mul ((b.j1.mul u).mul (b.j1.mul u)))
      ((s.mul u).mul (b.j1.mul b.j1)) :=
    (IntRatio.mul_congr (IntRatio.equivalent_refl u)
        ((IntRatio.mul_mul_mul_comm b.j1 u b.j1 u).trans
          (IntRatio.mul_comm (b.j1.mul b.j1) s))).trans
      ((IntRatio.mul_assoc u s (b.j1.mul b.j1)).symm.trans
        (IntRatio.mul_congr (IntRatio.mul_comm u s) (IntRatio.equivalent_refl _)))
  And.intro (IntRatio.equivalent_refl u)
    (And.intro
      ((IntRatio.mul_neg u (b.j1.mul u)).trans (IntRatio.neg_congr (pull b.j1)))
      ((IntRatio.mul_sub u ((b.j1.mul u).mul (b.j1.mul u)) (b.j2.mul u)).trans
        (IntRatio.sub_congr square (pull b.j2))))

end Jet2

namespace RingJet2

/-- Where the constant coefficient is a nonzero finite ratio, the general inverse formula and the
inverse of extended jets give the same jet. -/
theorem toJet2_inv {b : RingJet2 FiniteRatio}
    (h : Not (FiniteRatio.Equivalent b.j0 FiniteRatio.zero)) :
    Jet2.Equivalent (inv rationalRing b.j0.inv b).toJet2 b.toJet2.inv :=
  Eq.subst (motive := fun u : IntRatio =>
      let s := u.mul u
      Jet2.Equivalent ⟨u, (s.mul b.j1.toRatio).neg,
        ((s.mul u).mul (b.j1.toRatio.mul b.j1.toRatio)).sub (s.mul b.j2.toRatio)⟩ b.toJet2.inv)
    (b.j0.inv_toRatio (fun e => h (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr e))).symm
    (Jet2.inv_equivalent b.toJet2).symm

end RingJet2

namespace Jet2

/-- The coefficients of the factors of an extended jet product that equals one are finite. -/
private theorem finite_of_mul_one {b c : Jet2} (h : Equivalent (b.mul c) one) :
    And b.Finite c.Finite :=
  have h0 := IntRatio.finite_of_mul (IntRatio.finite_congr h.left True.intro)
  have h1 := IntRatio.finite_of_add (IntRatio.finite_congr h.right.left True.intro)
  have h2 := IntRatio.finite_of_add (IntRatio.finite_congr h.right.right True.intro)
  And.intro
    (And.intro h0.left (And.intro (IntRatio.finite_of_mul h1.right).left
      (IntRatio.finite_of_mul h2.right).left))
    (And.intro h0.right (And.intro (IntRatio.finite_of_mul h1.left).right
      (IntRatio.finite_of_mul (IntRatio.finite_of_add h2.left).left).right))

/-- An extended jet is invertible exactly when its constant coefficient is finite and nonzero and
its other two coefficients are finite. -/
theorem exists_inverse_iff (b : Jet2) :
    Iff (Exists fun c => Equivalent (b.mul c) one)
      (And b.j0.Unit (And b.j1.Finite b.j2.Finite)) :=
  Iff.intro
    (fun h => h.elim fun _ hc =>
      have finite := (finite_of_mul_one hc).left
      And.intro (IntRatio.unit_of_mul_one hc.left) finite.right)
    (fun h => Exists.intro b.inv (mul_inv h.left h.right.left h.right.right))

/-- Every inverse of an extended jet is equal to the one given by the formula. -/
theorem equivalent_inv_of_mul_one {b c : Jet2} (h : Equivalent (b.mul c) one) :
    Equivalent c b.inv :=
  have unit := (exists_inverse_iff b).mp (Exists.intro c h)
  have hc := (finite_of_mul_one h).right
  have hi : b.inv.Finite :=
    (finite_of_mul_one (mul_inv unit.left unit.right.left unit.right.right)).right
  (mul_one hc).symm.trans
    ((mul_congr (equivalent_refl c)
        (mul_inv unit.left unit.right.left unit.right.right).symm).trans
      ((mul_assoc c b b.inv).symm.trans
        ((mul_congr ((mul_comm c b).trans h) (equivalent_refl b.inv)).trans
          ((mul_comm one b.inv).trans (mul_one hi)))))

end Jet2
end Omega
