/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

import OmegaInit.Data.Int.DivMod.Bootstrap
public import OmegaMath.Algebra.ClosedWord.Clock
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Data.Int

/-!
Omega original.

The three differences of a clock have the same kernel and image over the integers.
Their kernel consists of invariant functions, and their values sum to zero on each
orbit. A function splits into invariant and zero-sum parts exactly when its sums are
multiples of three. The sum at the fixed point counts its value three times.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.Word

open Polynomial

/-- Pull a function forward along a word. -/
def U (P : Word) (f : Point → Int) : Point → Int := fun x => f (P.act x)

/-- Pull a function backward along the formal inverse word. -/
def Uinv (P : Word) (f : Point → Int) : Point → Int := fun x => f (P.inv.act x)

/-- The three-term sum, counting the fixed point with multiplicity three. -/
def sumOrbit (P : Word) (f : Point → Int) (x : Point) : Int :=
  ((f x).add (P.U f x)).add (P.Uinv f x)

/-- Forward difference. -/
def Dplus (P : Word) (f : Point → Int) : Point → Int :=
  fun x => (U P f x).sub (f x)

/-- Backward difference. -/
def Dminus (P : Word) (f : Point → Int) : Point → Int :=
  fun x => (Uinv P f x).sub (f x)

/-- The skew difference `U - U⁻¹`. -/
def contrast (P : Word) (f : Point → Int) : Point → Int :=
  fun x => (U P f x).sub (Uinv P f x)

/-- A function is invariant under a word. -/
def Invariant (P : Word) (f : Point → Int) : Prop := ∀ x, Eq (f (P.act x)) (f x)

/-- A function has zero sum on every oriented three-point orbit. -/
def ZeroOrbitSum (P : Word) (f : Point → Int) : Prop :=
  ∀ x, Eq (sumOrbit P f x) Int.zero

/-- A function belongs to the image of an operator. -/
def InImage (D : (Point → Int) → Point → Int) (f : Point → Int) : Prop :=
  Exists fun g : Point → Int => ∀ x, Eq (D g x) (f x)

variable {P : Word} {f : Point → Int}

/-- Invariance is exactly vanishing of the forward difference. -/
theorem Dplus_eq_zero_iff (P : Word) (f : Point → Int) :
    Iff (∀ x, Eq (P.Dplus f x) Int.zero) (P.Invariant f) :=
  ⟨fun h x => Int.sub_eq_zero.mp (h x), fun h x => Int.sub_eq_zero.mpr (h x)⟩

/-- Invariant functions also agree in the reverse direction. -/
theorem Invariant.inv_act (h : P.Invariant f) (hP : P.IsClock) (x : Point) :
    Eq (f (P.inv.act x)) (f x) :=
  (h (P.inv.act x)).symm.trans (congrArg f (Word.inv_act hP.reversible x))

/-- Invariance is also the kernel of the backward difference. -/
theorem Dminus_eq_zero_iff (hP : P.IsClock) (f : Point → Int) :
    Iff (∀ x, Eq (P.Dminus f x) Int.zero) (P.Invariant f) :=
  ⟨fun h x => (Int.sub_eq_zero.mp (h (P.act x))).symm.trans
    (congrArg f (act_inv hP.reversible x)), fun h x => Int.sub_eq_zero.mpr (h.inv_act hP x)⟩

/-- A vanishing skew difference forces equality at consecutive points of a triple. -/
theorem contrast_eq_zero_iff (hP : P.IsClock) (f : Point → Int) :
    Iff (∀ x, Eq (P.contrast f x) Int.zero) (P.Invariant f) :=
  ⟨fun h x => (congrArg f (inv_act_sq hP x)).symm.trans
    ((Int.sub_eq_zero.mp (h (P.inv.act x))).symm.trans (congrArg f (inv_act hP.reversible x))),
   fun h x => Int.sub_eq_zero.mpr ((h x).trans (h.inv_act hP x).symm)⟩

private theorem three_mul (a : Int) : Eq ((Int.ofNat 3).mul a) ((a.add a).add a) :=
  prove intRing intRingLaws (.cons a (.nil intRing))
    (.mul (.add .two .one) e0) (.add (.add e0 e0) e0) rfl

/-- Composing the two differences gives three times the value minus the orbit sum. -/
theorem Dplus_Dminus (hP : P.IsClock) (f : Point → Int) (x : Point) :
    Eq (P.Dplus (P.Dminus f) x) (((Int.ofNat 3).mul (f x)).sub (P.sumOrbit f x)) :=
  let vars := Variables.cons (f x) (.cons (P.U f x) (.cons (P.Uinv f x) (.nil intRing)))
  have back : Eq (P.Dminus f (P.act x)) ((f x).sub (P.U f x)) :=
    Eq.map₂ Int.sub (congrArg f (act_inv hP.reversible x)) rfl
  (congrArg (fun t => Int.sub t (P.Dminus f x)) back).trans
    (prove intRing intRingLaws vars (.sub (.sub e0 e1) (.sub e2 e0))
      (.sub (.mul (.add .two .one) e0) (.add (.add e0 e1) e2)) rfl)

/-- Squaring the skew difference gives the negative of the mixed difference.
The orbit sum is unnormalised, so its coefficient here is one. -/
theorem contrast_sq (hP : P.IsClock) (f : Point → Int) (x : Point) :
    Eq (P.contrast (P.contrast f) x) ((P.sumOrbit f x).sub ((Int.ofNat 3).mul (f x))) :=
  let vars := Variables.cons (f x) (.cons (P.U f x) (.cons (P.Uinv f x) (.nil intRing)))
  have next : Eq (P.contrast f (P.act x)) ((P.Uinv f x).sub (f x)) :=
    Eq.map₂ Int.sub (congrArg f (act_sq hP x)) (congrArg f (act_inv hP.reversible x))
  have prev : Eq (P.contrast f (P.inv.act x)) ((f x).sub (P.U f x)) :=
    Eq.map₂ Int.sub (congrArg f (inv_act hP.reversible x)) (congrArg f (inv_act_sq hP x))
  (Eq.map₂ Int.sub next prev).trans
    (prove intRing intRingLaws vars (.sub (.sub e2 e0) (.sub e0 e1))
      (.sub (.add (.add e0 e1) e2) (.mul (.add .two .one) e0)) rfl)

/-- On the zero-sum subgroup the skew difference squares to multiplication by `-3`. -/
theorem ZeroOrbitSum.contrast_sq_eq (h : P.ZeroOrbitSum f) (hP : P.IsClock) (x : Point) :
    Eq (P.contrast (P.contrast f) x) ((Int.ofNat 3).neg.mul (f x)) :=
  (contrast_sq hP f x).trans ((Eq.map₂ Int.sub (h x) (Eq.refl ((Int.ofNat 3).mul (f x)))).trans
    ((Int.zero_sub _).trans (Int.neg_mul _ _).symm))

/-- Reversing an invertible action preserves the integer difference image. -/
theorem inImage_Dminus_iff (hP : P.IsReversible) (f : Point → Int) :
    Iff (InImage P.Dminus f) (InImage P.Dplus f) :=
  have flip (a b : Int) : Eq (a.neg.sub b.neg) (b.sub a) :=
    prove intRing intRingLaws (.cons a (.cons b (.nil intRing)))
      (.sub (.neg e0) (.neg e1)) (.sub e1 e0) rfl
  ⟨fun h => h.elim fun g hg => ⟨fun x => (P.Uinv g x).neg, fun x =>
    (flip (P.Uinv g (P.act x)) (P.Uinv g x)).trans
      ((congrArg (P.Uinv g x).sub (congrArg g (act_inv hP x))).trans (hg x))⟩,
   fun h => h.elim fun g hg => ⟨fun x => (P.U g x).neg, fun x =>
    (flip (P.U g (P.inv.act x)) (P.U g x)).trans
      ((congrArg (P.U g x).sub (congrArg g (inv_act hP x))).trans (hg x))⟩⟩

/-- The skew difference has the same image as the forward difference on a clock. -/
theorem inImage_contrast_iff (hP : P.IsClock) (f : Point → Int) :
    Iff (InImage P.contrast f) (InImage P.Dplus f) :=
  Iff.trans (Iff.intro
    (fun h => h.elim fun g hg => ⟨P.Uinv g, fun x =>
      (Eq.map₂ Int.sub (congrArg g (inv_act_sq hP x)) (Eq.refl (P.Uinv g x))).trans (hg x)⟩)
    (fun h => h.elim fun g hg => ⟨P.U g, fun x =>
      (Eq.map₂ Int.sub (congrArg g (act_sq hP x))
        (congrArg g (inv_act hP.reversible x))).trans (hg x)⟩))
    (inImage_Dminus_iff hP.reversible f)

/-- Forward differences telescope on every orbit, including the fixed point. -/
theorem zeroOrbitSum_of_inImage_Dplus (hP : P.IsClock) (h : InImage P.Dplus f) :
    P.ZeroOrbitSum f :=
  h.elim fun g hg x =>
    let vars := Variables.cons (g x) (.cons (P.U g x) (.cons (P.Uinv g x) (.nil intRing)))
    have next : Eq (f (P.act x)) ((P.Uinv g x).sub (P.U g x)) :=
      (hg (P.act x)).symm.trans (Eq.map₂ Int.sub (congrArg g (act_sq hP x)) rfl)
    have prev : Eq (f (P.inv.act x)) ((g x).sub (P.Uinv g x)) :=
      (hg (P.inv.act x)).symm.trans (Eq.map₂ Int.sub (congrArg g (inv_act hP.reversible x)) rfl)
    (Eq.map₂ Int.add (Eq.map₂ Int.add (hg x).symm next) prev).trans
      (prove intRing intRingLaws vars
        (.add (.add (.sub e1 e0) (.sub e2 e1)) (.sub e0 e2)) .zero rfl)

/-- Orbit sums are invariant. -/
theorem invariant_sumOrbit (hP : P.IsClock) (f : Point → Int) : P.Invariant (P.sumOrbit f) :=
  fun x =>
    (Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.refl (P.U f x)) (congrArg f (act_sq hP x)))
      (congrArg f (act_inv hP.reversible x))).trans
        ((Int.add_comm _ (f x)).trans (Int.add_assoc (f x) (P.U f x) (P.Uinv f x)).symm)

/-- Summing an invariant function returns three times its value. -/
theorem Invariant.sumOrbit_eq (h : P.Invariant f) (hP : P.IsClock) (x : Point) :
    Eq (P.sumOrbit f x) ((Int.ofNat 3).mul (f x)) :=
  (Eq.map₂ Int.add (congrArg (f x).add (h x)) (h.inv_act hP x)).trans (three_mul _).symm

private theorem cancel_three {a : Int} (ha : Eq ((Int.ofNat 3).mul a) Int.zero) :
    Eq a Int.zero :=
  Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero 2) (ha.trans (Int.mul_zero _).symm)

/-- A function with zero orbit sums vanishes at the unique fixed point. -/
theorem ZeroOrbitSum.center (h : P.ZeroOrbitSum f) (hP : P.IsClock) :
    Eq (f P.clockCenter) Int.zero :=
  have e := act_clockCenter hP
  have back := (congrArg P.inv.act e).symm.trans (act_inv hP.reversible P.clockCenter)
  cancel_three ((three_mul _).trans
    ((Eq.map₂ Int.add (congrArg (f P.clockCenter).add (congrArg f e))
      (congrArg f back)).symm.trans (h P.clockCenter)))

/-- The invariant and zero-sum subgroups meet only at the zero function. -/
theorem Invariant.eq_zero_of_zeroOrbitSum (h : P.Invariant f) (hP : P.IsClock)
    (hz : P.ZeroOrbitSum f) (x : Point) : Eq (f x) Int.zero :=
  cancel_three ((h.sumOrbit_eq hP x).symm.trans (hz x))

/-- Three times any function splits as its invariant orbit sum plus a forward difference. -/
theorem split_three (hP : P.IsClock) (f : Point → Int) :
    And (P.Invariant (P.sumOrbit f)) (And (P.ZeroOrbitSum (P.Dplus (P.Dminus f)))
      (∀ x, Eq ((Int.ofNat 3).mul (f x)) ((P.sumOrbit f x).add (P.Dplus (P.Dminus f) x)))) :=
  ⟨invariant_sumOrbit hP f, zeroOrbitSum_of_inImage_Dplus hP ⟨P.Dminus f, fun _ => rfl⟩,
    fun x => ((congrArg (P.sumOrbit f x).add (Dplus_Dminus hP f x)).trans
      ((Int.add_comm _ _).trans (Int.sub_add_cancel _ _))).symm⟩

private theorem sumOrbit_add (P : Word) (g d : Point → Int) (x : Point) :
    Eq (P.sumOrbit (fun y => (g y).add (d y)) x) ((P.sumOrbit g x).add (P.sumOrbit d x)) :=
  (congrArg (fun t => Int.add t ((P.Uinv g x).add (P.Uinv d x)))
    (Int.add_add_add_comm (g x) (d x) (P.U g x) (P.U d x))).trans
      (Int.add_add_add_comm _ _ _ _)

/-- An integral splitting exists precisely when each orbit sum is divisible by three. -/
theorem split_iff (hP : P.IsClock) (f : Point → Int) :
    Iff (Exists fun g : Point → Int => Exists fun d : Point → Int =>
      And (P.Invariant g) (And (P.ZeroOrbitSum d) (∀ x, Eq (f x) ((g x).add (d x)))))
      (∀ x, Exists fun a : Int => Eq (P.sumOrbit f x) ((Int.ofNat 3).mul a)) :=
  ⟨fun h => h.elim fun g hg => hg.elim fun d hd x =>
    have e := hd.right.right
    ⟨g x, (Eq.map₂ Int.add (Eq.map₂ Int.add (e x) (e (P.act x))) (e (P.inv.act x))).trans
      ((sumOrbit_add P g d x).trans
        ((Eq.map₂ Int.add (hd.left.sumOrbit_eq hP x) (hd.right.left x)).trans
          (Int.add_zero _)))⟩,
   fun h =>
    let g := fun x => (P.sumOrbit f x).ediv (Int.ofNat 3)
    let d := fun x => (f x).sub (g x)
    have inv : P.Invariant g := fun x =>
      congrArg (fun z => Int.ediv z (Int.ofNat 3)) (invariant_sumOrbit hP f x)
    have sum (x : Point) : Eq (P.sumOrbit g x) (P.sumOrbit f x) :=
      (h x).elim fun a e =>
        (inv.sumOrbit_eq hP x).trans ((congrArg (Int.ofNat 3).mul
          ((congrArg (fun z => Int.ediv z (Int.ofNat 3)) e).trans
            (Int.mul_ediv_cancel_left a (Int.ofNat_succ_ne_zero 2)))).trans e.symm)
    have totals (x : Point) : Eq (f x) ((g x).add (d x)) :=
      ((Int.add_comm (g x) (d x)).trans (Int.sub_add_cancel (f x) (g x))).symm
    ⟨g, d, inv, fun x => Int.add_left_cancel
      ((sumOrbit_add P g d x).symm.trans
        ((Eq.map₂ Int.add (Eq.map₂ Int.add (totals x) (totals (P.act x)))
          (totals (P.inv.act x))).symm.trans ((sum x).symm.trans (Int.add_zero _).symm))),
      totals⟩⟩

end Omega.ClosedWord.Word
