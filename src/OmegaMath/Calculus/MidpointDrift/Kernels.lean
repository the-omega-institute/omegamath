/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Lemmas
import OmegaMath.Geometry.BargmannGram.Fractions
public import OmegaMath.Calculus.MidpointDrift
public import OmegaMath.Algebra.Quaternion.OverRing.Step
public import OmegaMath.Ternion.Heap.Spinor

/-!
Omega original.

The exact squared-norm ratio of one implicit rational quaternion step at any sampling weight, and
the projective and signed fidelities of both halves of the midpoint step with generator `-2σ`.
-/

noncomputable section

@[expose] public section

namespace Omega.Calculus.MidpointDrift

open Polynomial (Variables Expr e0 e1 e2 e3 e4 e5 e6 e7)
open RingQuaternion (ofInt)
open IntRatio (Equivalent value)

/-! ### Fractions with a common denominator -/

private theorem equivalent_of_eq {x y : IntRatio} (h : Eq x y) : Equivalent x y :=
  Eq.subst (motive := Equivalent x) h (IntRatio.equivalent_refl x)

private theorem one_add_value (n : Int) (e : Nat) (he : Not (Eq e Nat.zero)) :
    Equivalent (IntRatio.one.add (value n e)) (value ((Int.ofNat e).add n) e) :=
  (IntRatio.add_congr_left (IntRatio.value_self e he).symm (value n e)).trans
    (IntRatio.value_add_same (Int.ofNat e) n e)

private theorem one_sub_value (n : Int) (e : Nat) (he : Not (Eq e Nat.zero)) :
    Equivalent (IntRatio.one.sub (value n e)) (value ((Int.ofNat e).sub n) e) :=
  (IntRatio.sub_congr (IntRatio.value_self e he).symm (IntRatio.equivalent_refl (value n e))).trans
    (Geometry.BargmannGram.value_sub_same (Int.ofNat e) n e)

private theorem inv_value (k e : Nat) (hk : Not (Eq k Nat.zero)) (he : Not (Eq e Nat.zero)) :
    Eq (value (Int.ofNat k) e).inv (value (Int.ofNat e) k) :=
  (Nat.rec (motive := fun k => Not (Eq k Nat.zero) →
      Eq (value (Int.ofNat k) e).inv (value (Int.ofNat e) k))
    (fun h => False.elim (h rfl))
    (fun k _ _ => (Nat.rec (motive := fun e => Not (Eq e Nat.zero) →
        Eq (value (Int.ofNat k.succ) e).inv (value (Int.ofNat e) k.succ))
      (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) e) he) k) hk

private theorem div_value (n : Int) (k e : Nat) (hk : Not (Eq k Nat.zero))
    (he : Not (Eq e Nat.zero)) :
    Equivalent ((value n e).mul (value (Int.ofNat k) e).inv) (value n k) :=
  (equivalent_of_eq ((congrArg (value n e).mul (inv_value k e hk he)).trans
    ((IntRatio.value_mul n (Int.ofNat e) e k).trans
      (congrArg (value (n.mul (Int.ofNat e))) (Nat.mul_comm e k))))).trans
    (IntRatio.value_scale_of_ne_zero n k e he)

/-! ### The norm ratio of one step -/

private theorem square_cast (a : Int) : Eq (a.mul a) (Int.ofNat (a.natAbs.mul a.natAbs)) :=
  Int.natAbs_mul_self.symm

private theorem scaled_norm (k : Int) (a : Quaternion) :
    Eq (RingQuaternion.normSq intRing (ofInt (Quaternion.scale k a)))
      ((k.mul k).mul (Int.ofNat a.normSq)) :=
  (RingQuaternion.normSq_scale intRingLaws k (ofInt a)).trans
    (congrArg (k.mul k).mul a.normSq_cast.symm)

private def cleared (t k : Int) (n : Nat) : Nat :=
  (t.natAbs.mul t.natAbs).add ((k.natAbs.mul k.natAbs).mul n)

private theorem cleared_cast (t k : Int) (n : Nat) :
    Eq (Int.ofNat (cleared t k n)) ((t.mul t).add ((k.mul k).mul (Int.ofNat n))) :=
  Eq.map₂ (fun a b : Int => a.add (b.mul (Int.ofNat n))) Int.natAbs_mul_self Int.natAbs_mul_self

private theorem cleared_ne_zero {t : Int} (ht : Not (Eq t Int.zero)) (k : Int) (n : Nat) :
    Not (Eq (cleared t k n) Nat.zero) :=
  fun h => (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero h).left).elim
    (fun e => ht (Int.natAbs_eq_zero.mp e)) (fun e => ht (Int.natAbs_eq_zero.mp e))

/-- The two norms after clearing every denominator. -/
private theorem step_cross (p : Int) (qPred : Nat) (a x₀ x : RationalQuaternion)
    (pure : Eq a.num.w Int.zero) (step : AlphaStepEquation p qPred a x₀ x) :
    let t := (Int.ofNat qPred.succ).mul (Int.ofNat a.den)
    let d := Int.ofNat x.den
    let d₀ := Int.ofNat x₀.den
    Eq ((Int.ofNat (cleared t p a.num.normSq)).mul
        ((d₀.mul d₀).mul (Int.ofNat x.num.normSq)))
      ((Int.ofNat (cleared t (p.sub (Int.ofNat qPred.succ)) a.num.normSq)).mul
        ((d.mul d).mul (Int.ofNat x₀.num.normSq))) :=
  let t := (Int.ofNat qPred.succ).mul (Int.ofNat a.den)
  let d := Int.ofNat x.den
  let d₀ := Int.ofNat x₀.den
  let k := p.sub (Int.ofNat qPred.succ)
  let X := ofInt (Quaternion.scale d₀ x.num)
  let X₀ := ofInt (Quaternion.scale d x₀.num)
  have ring := RingQuaternion.step_normSq intRingLaws t p k (ofInt a.num) (x₀ := X₀) (x := X)
    ((RingQuaternion.ofInt_equivalent_iff _ _).mpr step)
  have side (j : Int) : Eq (Int.ofNat (cleared t j a.num.normSq))
      (RingQuaternion.affineNorm intRing t j (ofInt a.num)) :=
    (cleared_cast t j a.num.normSq).trans
      ((congrArg (fun n : Int => (t.mul t).add ((j.mul j).mul n)) a.num.normSq_cast).trans
        (RingQuaternion.affineNorm_of_pure intRingLaws t j
          (a := ofInt a.num) pure).symm)
  (Eq.map₂ Int.mul (side p) (scaled_norm d₀ x.num).symm).trans
    (ring.trans (Eq.map₂ Int.mul (side k) (scaled_norm d x₀.num).symm).symm)

private theorem weight_value (p : Int) (qPred : Nat) (a : RationalQuaternion) :
    let q := qPred.succ
    Equivalent
      (IntRatio.one.add (((value p q).mul (value p q)).mul a.normSq))
      (value (Int.ofNat (cleared ((Int.ofNat q).mul (Int.ofNat a.den)) p a.num.normSq))
        ((q.mul q).mul (a.den.mul a.den))) :=
  let q := qPred.succ
  let n := Int.ofNat a.num.normSq
  let e := (q.mul q).mul (a.den.mul a.den)
  let t := (Int.ofNat q).mul (Int.ofNat a.den)
  have he : Not (Eq e Nat.zero) :=
    Ternion.nat_mul_ne_zero (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero qPred)
      (Nat.succ_ne_zero qPred)) (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero a.denPred)
        (Nat.succ_ne_zero a.denPred))
  have product : Eq (((value p q).mul (value p q)).mul a.normSq) (value ((p.mul p).mul n) e) :=
    (congrArg (fun x : IntRatio => x.mul a.normSq) (IntRatio.value_mul p p q q)).trans
      (IntRatio.value_mul (p.mul p) n (q.mul q) (a.den.mul a.den))
  have square : Eq (Int.ofNat e) (t.mul t) := congrArg Int.ofNat (Nat.square_mul q a.den).symm
  (equivalent_of_eq (congrArg IntRatio.one.add product)).trans
    ((one_add_value ((p.mul p).mul n) e he).trans
      (equivalent_of_eq (congrArg (fun k => value k e)
        ((congrArg (fun k : Int => k.add ((p.mul p).mul n)) square).trans
          (cleared_cast t p a.num.normSq).symm))))

/-- The square of `1 - α` for a weight `α = p / q`. -/
private theorem complement_square (p : Int) (qPred : Nat) :
    let α := value p qPred.succ
    let k := value (p.sub (Int.ofNat qPred.succ)) qPred.succ
    Equivalent ((IntRatio.one.sub α).mul (IntRatio.one.sub α)) (k.mul k) :=
  let q := qPred.succ
  let c := (Int.ofNat q).sub p
  have h := one_sub_value p q (Nat.succ_ne_zero qPred)
  let vars := Variables.cons p (Variables.cons (Int.ofNat q) (Variables.nil intRing))
  have flip : Eq (c.mul c) ((p.sub (Int.ofNat q)).mul (p.sub (Int.ofNat q))) :=
    Polynomial.prove intRing intRingLaws vars ((e1.sub e0).mul (e1.sub e0))
      ((e0.sub e1).mul (e0.sub e1)) rfl
  (IntRatio.mul_congr h h).trans
    (equivalent_of_eq ((IntRatio.value_mul c c q q).trans
      ((congrArg (fun n => value n (q.mul q)) flip).trans
        (IntRatio.value_mul (p.sub (Int.ofNat q)) (p.sub (Int.ofNat q)) q q).symm)))

private theorem complement_value (p : Int) (qPred : Nat) (a : RationalQuaternion) :
    let q := qPred.succ
    let β := IntRatio.one.sub (value p q)
    Equivalent (IntRatio.one.add ((β.mul β).mul a.normSq))
      (value (Int.ofNat (cleared ((Int.ofNat q).mul (Int.ofNat a.den))
        (p.sub (Int.ofNat q)) a.num.normSq)) ((q.mul q).mul (a.den.mul a.den))) :=
  (IntRatio.add_congr (IntRatio.equivalent_refl IntRatio.one)
    (IntRatio.mul_congr_left (complement_square p qPred) a.normSq)).trans
    (weight_value (p.sub (Int.ofNat qPred.succ)) qPred a)

private theorem den_square_ne_zero (x : RationalQuaternion) :
    Not (Eq (x.den.mul x.den) Nat.zero) :=
  Ternion.nat_mul_ne_zero (Nat.succ_ne_zero x.denPred) (Nat.succ_ne_zero x.denPred)

/-- For a pure generator `a`, sampling weight `α = p / q` and any start `x₀`, every solution `x` of
the step equation has `N(x) = (1 + (1 - α)² N(a)) / (1 + α² N(a)) · N(x₀)`. -/
theorem step_normSq_ratio (p : Int) (qPred : Nat) (a x₀ x : RationalQuaternion)
    (pure : Eq a.num.w Int.zero) (step : AlphaStepEquation p qPred a x₀ x) :
    let α := IntRatio.fraction p qPred
    let β := IntRatio.one.sub α
    Equivalent x.normSq
      (((IntRatio.one.add ((β.mul β).mul a.normSq)).mul
        (IntRatio.one.add ((α.mul α).mul a.normSq)).inv).mul x₀.normSq) :=
  let q := qPred.succ
  let t := (Int.ofNat q).mul (Int.ofNat a.den)
  let e := (q.mul q).mul (a.den.mul a.den)
  let u := cleared t p a.num.normSq
  let v := cleared t (p.sub (Int.ofNat q)) a.num.normSq
  let c := x.den.mul x.den
  let c₀ := x₀.den.mul x₀.den
  let n := Int.ofNat x.num.normSq
  let n₀ := Int.ofNat x₀.num.normSq
  have ht : Not (Eq t Int.zero) :=
    Int.mul_ne_zero (Int.ofNat_succ_ne_zero qPred) (Int.ofNat_succ_ne_zero a.denPred)
  have hu : Not (Eq u Nat.zero) := cleared_ne_zero ht p a.num.normSq
  have he : Not (Eq e Nat.zero) :=
    Ternion.nat_mul_ne_zero (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero qPred)
      (Nat.succ_ne_zero qPred)) (den_square_ne_zero a)
  have factor := (IntRatio.mul_congr (complement_value p qPred a)
    (IntRatio.inv_congr (weight_value p qPred a))).trans (div_value (Int.ofNat v) u e hu he)
  have right := (IntRatio.mul_congr_left factor x₀.normSq).trans
    (equivalent_of_eq (IntRatio.value_mul (Int.ofNat v) n₀ u c₀))
  let vars := Variables.cons (Int.ofNat u) (Variables.cons (Int.ofNat c₀) (Variables.cons n
    (Variables.cons (Int.ofNat v) (Variables.cons (Int.ofNat c) (Variables.cons n₀
      (Variables.nil intRing))))))
  have cross : Eq (n.mul ((Int.ofNat u).mul (Int.ofNat c₀)))
      (((Int.ofNat v).mul n₀).mul (Int.ofNat c)) :=
    (Polynomial.prove intRing intRingLaws vars (e2.mul (e0.mul e1)) (e0.mul (e1.mul e2)) rfl).trans
      ((step_cross p qPred a x₀ x pure step).trans
        (Polynomial.prove intRing intRingLaws vars (e3.mul (e4.mul e5))
          ((e3.mul e5).mul e4) rfl))
  ((IntRatio.value_cross_iff n ((Int.ofNat v).mul n₀) c (u.mul c₀) (den_square_ne_zero x)
    (Ternion.nat_mul_ne_zero hu (den_square_ne_zero x₀))).mpr cross).trans right.symm

/-- For a pure generator `a`, sampling weight `α = p / q` and any start `x₀`, every solution `x` of
the step equation has `N(x) (1 + α² N(a)) = N(x₀) (1 + (1 - α)² N(a))`. -/
theorem step_normSq_mul (p : Int) (qPred : Nat) (a x₀ x : RationalQuaternion)
    (pure : Eq a.num.w Int.zero) (step : AlphaStepEquation p qPred a x₀ x) :
    let α := IntRatio.fraction p qPred
    let β := IntRatio.one.sub α
    Equivalent (x.normSq.mul (IntRatio.one.add ((α.mul α).mul a.normSq)))
      (x₀.normSq.mul (IntRatio.one.add ((β.mul β).mul a.normSq))) :=
  let q := qPred.succ
  let t := (Int.ofNat q).mul (Int.ofNat a.den)
  let e := (q.mul q).mul (a.den.mul a.den)
  let u := Int.ofNat (cleared t p a.num.normSq)
  let v := Int.ofNat (cleared t (p.sub (Int.ofNat q)) a.num.normSq)
  let c := x.den.mul x.den
  let c₀ := x₀.den.mul x₀.den
  let n := Int.ofNat x.num.normSq
  let n₀ := Int.ofNat x₀.num.normSq
  have he : Not (Eq e Nat.zero) :=
    Ternion.nat_mul_ne_zero (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero qPred)
      (Nat.succ_ne_zero qPred)) (den_square_ne_zero a)
  have left := (IntRatio.mul_congr (IntRatio.equivalent_refl x.normSq)
    (weight_value p qPred a)).trans (equivalent_of_eq (IntRatio.value_mul n u c e))
  have right := (IntRatio.mul_congr (IntRatio.equivalent_refl x₀.normSq)
    (complement_value p qPred a)).trans (equivalent_of_eq (IntRatio.value_mul n₀ v c₀ e))
  let vars := Variables.cons u (Variables.cons (Int.ofNat c₀) (Variables.cons n
    (Variables.cons v (Variables.cons (Int.ofNat c) (Variables.cons n₀
      (Variables.cons (Int.ofNat e) (Variables.nil intRing)))))))
  have cross : Eq ((n.mul u).mul ((Int.ofNat c₀).mul (Int.ofNat e)))
      ((n₀.mul v).mul ((Int.ofNat c).mul (Int.ofNat e))) :=
    (Polynomial.prove intRing intRingLaws vars ((e2.mul e0).mul (e1.mul e6))
      ((e0.mul (e1.mul e2)).mul e6) rfl).trans
      ((congrArg (fun k : Int => k.mul (Int.ofNat e)) (step_cross p qPred a x₀ x pure step)).trans
        (Polynomial.prove intRing intRingLaws vars ((e3.mul (e4.mul e5)).mul e6)
          ((e5.mul e3).mul (e4.mul e6)) rfl))
  left.trans (((IntRatio.value_cross_iff (n.mul u) (n₀.mul v) (c.mul e) (c₀.mul e)
    (Ternion.nat_mul_ne_zero (den_square_ne_zero x) he)
    (Ternion.nat_mul_ne_zero (den_square_ne_zero x₀) he)).mpr cross).trans right.symm)

/-- For a pure generator `a` and any finite sampling weight `α`, the explicit step from any start
`x₀` multiplies the squared norm by `(1 + (1 - α)² N(a)) / (1 + α² N(a))`. -/
theorem alphaSample_normSq (weight : IntRatio) (a x₀ : RationalQuaternion)
    (finite : weight.Finite) (pure : Eq a.num.w Int.zero) :
    let β := IntRatio.one.sub weight
    Equivalent (alphaSample weight a x₀ finite).normSq
      (((IntRatio.one.add ((β.mul β).mul a.normSq)).mul
        (IntRatio.one.add ((weight.mul weight).mul a.normSq)).inv).mul x₀.normSq) :=
  (IntRatio.rec (motive := fun weight => ∀ finite : weight.Finite,
      let β := IntRatio.one.sub weight
      Equivalent (alphaSample weight a x₀ finite).normSq
        (((IntRatio.one.add ((β.mul β).mul a.normSq)).mul
          (IntRatio.one.add ((weight.mul weight).mul a.normSq)).inv).mul x₀.normSq))
    (fun h => False.elim h)
    (fun p d _ => step_normSq_ratio p d a x₀ (alphaStep p d a x₀) pure
      (alpha_step_equation p d a x₀ pure)) weight) finite

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- The generator must be pure: at weight zero, `a = x₀ = 1` and `x = 0` solve the step equation
and violate the norm relation. -/
theorem step_normSq_needs_pure :
    let α := IntRatio.fraction Int.zero Nat.zero
    let β := IntRatio.one.sub α
    let unit : RationalQuaternion := ⟨Quaternion.one, Nat.zero⟩
    let origin : RationalQuaternion := ⟨Quaternion.zero, Nat.zero⟩
    And (AlphaStepEquation Int.zero Nat.zero unit unit origin)
      (Not (Equivalent (origin.normSq.mul (IntRatio.one.add ((α.mul α).mul unit.normSq)))
        (unit.normSq.mul (IntRatio.one.add ((β.mul β).mul unit.normSq))))) :=
  And.intro rfl (fun h => Nat.succ_ne_zero Nat.zero.succ (Int.ofNat_inj.mp h).symm)

/-! ### Fidelities of the midpoint step -/

/-- The generator `-2σ`, for which the midpoint step is the left Cayley step of `σ`. -/
def cayleyGenerator (σ : RationalQuaternion) : RationalQuaternion :=
  ⟨Quaternion.scale Int.two.neg σ.num, σ.denPred⟩

/-- The generator `-2σ` is pure when `σ` is. -/
theorem cayleyGenerator_pure {σ : RationalQuaternion} (pure : Eq σ.num.w Int.zero) :
    Eq (cayleyGenerator σ).num.w Int.zero :=
  (congrArg Int.two.neg.mul pure).trans (Int.mul_zero Int.two.neg)

/-- The equation of the midpoint step with generator `-2σ`, that is `(1 - σ) x = (1 + σ) x₀` after
clearing denominators. -/
def CayleyStepEquation (σ x₀ x : RationalQuaternion) : Prop :=
  AlphaStepEquation Int.one Nat.zero.succ (cayleyGenerator σ) x₀ x

/-- The explicit midpoint step with generator `-2σ` solves its equation from every start. -/
theorem midpointStep_equation (σ x₀ : RationalQuaternion) (pure : Eq σ.num.w Int.zero) :
    CayleyStepEquation σ x₀ (midpointStep (cayleyGenerator σ) x₀) :=
  alpha_step_equation Int.one Nat.zero.succ (cayleyGenerator σ) x₀ (cayleyGenerator_pure pure)

private def two : Int := Int.ofNat Nat.zero.succ.succ

private theorem two_ne_zero : Not (Eq two Int.zero) := Int.ofNat_succ_ne_zero Nat.zero.succ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem one_sub_two : Eq (Int.one.sub two) Int.one.neg := rfl

private theorem cayley_ring {σ x₀ x : RationalQuaternion} (step : CayleyStepEquation σ x₀ x) :
    let t := two.mul (Int.ofNat σ.den)
    let s := RingQuaternion.scale intRing two (ofInt σ.num)
    let X := RingQuaternion.scale intRing (Int.ofNat x₀.den) (ofInt x.num)
    let X₀ := RingQuaternion.scale intRing (Int.ofNat x.den) (ofInt x₀.num)
    let S := RingQuaternion.scalar intRing t
    RingQuaternion.Equivalent intRing
      (RingQuaternion.mul intRing (RingQuaternion.sub intRing S s) X)
      (RingQuaternion.mul intRing (RingQuaternion.add intRing S s) X₀) :=
  let law := intRingLaws
  let t := two.mul (Int.ofNat σ.den)
  let s := RingQuaternion.scale intRing two (ofInt σ.num)
  let X := RingQuaternion.scale intRing (Int.ofNat x₀.den) (ofInt x.num)
  let X₀ := RingQuaternion.scale intRing (Int.ofNat x.den) (ofInt x₀.num)
  let S := RingQuaternion.scalar intRing t
  let e := RingQuaternion.exprRing
  let vars := Variables.cons two (Variables.cons (Int.ofNat σ.den)
    (RingQuaternion.values (ofInt σ.num) (Variables.nil intRing)))
  let V := RingQuaternion.variables Nat.zero.succ.succ
  let T := e0.mul e1
  let half := RingQuaternion.scale e e0 V
  let twice := RingQuaternion.scale e e0.neg V
  let left := ofInt (alphaStepLeft Int.one Nat.zero.succ (cayleyGenerator σ))
  let right := ofInt (alphaStepRight Int.one Nat.zero.succ (cayleyGenerator σ))
  have minus : RingQuaternion.Equivalent intRing (RingQuaternion.sub intRing S s) left :=
    RingQuaternion.certify law vars (RingQuaternion.sub e (RingQuaternion.scalar e T) half)
      (RingQuaternion.affine e T Expr.one twice) rfl rfl rfl rfl
  let right' := RingQuaternion.affine intRing t Int.one.neg
    (RingQuaternion.scale intRing two.neg (ofInt σ.num))
  have plus : RingQuaternion.Equivalent intRing right' (RingQuaternion.add intRing S s) :=
    RingQuaternion.certify law vars (RingQuaternion.affine e T Expr.one.neg twice)
      (RingQuaternion.add e (RingQuaternion.scalar e T) half) rfl rfl rfl rfl
  have shape : RingQuaternion.Equivalent intRing right right' :=
    Eq.subst (motive := fun k => RingQuaternion.Equivalent intRing right
        (RingQuaternion.affine intRing t k (RingQuaternion.scale intRing two.neg (ofInt σ.num))))
      one_sub_two (RingQuaternion.refl law right)
  RingQuaternion.trans law (RingQuaternion.mul_congr law minus (RingQuaternion.refl law X))
    (RingQuaternion.trans law ((RingQuaternion.ofInt_equivalent_iff _ _).mpr step)
      (RingQuaternion.mul_congr law (RingQuaternion.trans law shape plus)
        (RingQuaternion.refl law X₀)))

private def sumDen (σ : RationalQuaternion) : Nat := (σ.den.mul σ.den).add σ.num.normSq

private def gapNum (σ : RationalQuaternion) : Int :=
  (Int.ofNat (σ.den.mul σ.den)).sub (Int.ofNat σ.num.normSq)

private theorem sumDen_ne_zero (σ : RationalQuaternion) : Not (Eq (sumDen σ) Nat.zero) :=
  fun h => den_square_ne_zero σ (Nat.eq_zero_of_add_eq_zero h).left

/-- The inner product of the two ends after clearing every denominator. -/
private theorem cayley_cross {σ x₀ x : RationalQuaternion} (pure : Eq σ.num.w Int.zero)
    (step : CayleyStepEquation σ x₀ x) :
    Eq ((Int.ofNat (sumDen σ)).mul ((Int.ofNat x₀.den).mul (x₀.num.dot x.num)))
      ((gapNum σ).mul ((Int.ofNat x.den).mul (Int.ofNat x₀.num.normSq))) :=
  let law := intRingLaws
  let E := Int.ofNat σ.den
  let d := Int.ofNat x.den
  let d₀ := Int.ofNat x₀.den
  let N := Int.ofNat σ.num.normSq
  let D := x₀.num.dot x.num
  let n₀ := Int.ofNat x₀.num.normSq
  let t := two.mul E
  let s := RingQuaternion.scale intRing two (ofInt σ.num)
  have pureScaled : RingQuaternion.Pure intRing s :=
    (congrArg two.mul pure).trans (Int.mul_zero two)
  have base := RingQuaternion.cayley_step_dot law t pureScaled (cayley_ring step)
  have hs : Eq (RingQuaternion.normSq intRing s) ((two.mul two).mul N) :=
    scaled_norm two σ.num
  have hn : Eq (RingQuaternion.normSq intRing (RingQuaternion.scale intRing d (ofInt x₀.num)))
      ((d.mul d).mul n₀) := scaled_norm d x₀.num
  have hd : Eq (RingQuaternion.dot intRing (RingQuaternion.scale intRing d (ofInt x₀.num))
      (RingQuaternion.scale intRing d₀ (ofInt x.num))) ((d.mul d₀).mul D) :=
    RingQuaternion.dot_scale_scale law d d₀ (ofInt x₀.num) (ofInt x.num)
  have flat : Eq (((t.mul t).add ((two.mul two).mul N)).mul ((d.mul d₀).mul D))
      (((t.mul t).sub ((two.mul two).mul N)).mul ((d.mul d).mul n₀)) :=
    (Eq.map₂ (fun a b : Int => ((t.mul t).add a).mul b) hs hd).symm.trans
      (base.trans (Eq.map₂ (fun a b : Int => ((t.mul t).sub a).mul b) hs hn))
  let vars := Variables.cons two (Variables.cons E (Variables.cons N (Variables.cons d
    (Variables.cons d₀ (Variables.cons D (Variables.cons n₀ (Variables.nil intRing)))))))
  let factor := (e0.mul e0).mul e3
  let T := e0.mul e1
  Int.eq_of_mul_eq_mul_left
    (Int.mul_ne_zero (Int.mul_ne_zero two_ne_zero two_ne_zero) (Int.ofNat_succ_ne_zero x.denPred))
    ((Polynomial.prove intRing law vars
        (factor.mul (((e1.mul e1).add e2).mul (e4.mul e5)))
        (((T.mul T).add ((e0.mul e0).mul e2)).mul ((e3.mul e4).mul e5)) rfl).trans
      (flat.trans (Polynomial.prove intRing law vars
        (((T.mul T).sub ((e0.mul e0).mul e2)).mul ((e3.mul e3).mul e6))
        (factor.mul (((e1.mul e1).sub e2).mul (e3.mul e6))) rfl)))

/-- The two ends of a midpoint step have the same squared norm. -/
private theorem cayley_norm_cross {σ x₀ x : RationalQuaternion} (pure : Eq σ.num.w Int.zero)
    (step : CayleyStepEquation σ x₀ x) :
    Eq ((x₀.den.mul x₀.den).mul x.num.normSq) ((x.den.mul x.den).mul x₀.num.normSq) :=
  let t := (Int.ofNat Nat.zero.succ.succ).mul (Int.ofNat (cayleyGenerator σ).den)
  let n := (cayleyGenerator σ).num.normSq
  have ht : Not (Eq t Int.zero) :=
    Int.mul_ne_zero (Int.ofNat_succ_ne_zero Nat.zero.succ) (Int.ofNat_succ_ne_zero σ.denPred)
  have same : Eq (cleared t (Int.one.sub two) n) (cleared t Int.one n) :=
    (congrArg (fun k : Int => cleared t k n) one_sub_two).trans
      (congrArg (fun k : Nat => (t.natAbs.mul t.natAbs).add ((k.mul k).mul n))
        (Int.natAbs_neg Int.one))
  have base := (step_cross Int.one Nat.zero.succ (cayleyGenerator σ) x₀ x
    (cayleyGenerator_pure pure) step).trans
      (congrArg (fun k : Nat => (Int.ofNat k).mul
        (((Int.ofNat x.den).mul (Int.ofNat x.den)).mul (Int.ofNat x₀.num.normSq))) same)
  Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left
    (fun h => cleared_ne_zero ht Int.one n (Int.ofNat_inj.mp h)) base)

private theorem cayley_ratio (σ : RationalQuaternion) :
    Equivalent ((IntRatio.one.sub σ.normSq).mul (IntRatio.one.add σ.normSq).inv)
      (value (gapNum σ) (sumDen σ)) :=
  let e := σ.den.mul σ.den
  let n := Int.ofNat σ.num.normSq
  have he := den_square_ne_zero σ
  (IntRatio.mul_congr (one_sub_value n e he) (IntRatio.inv_congr (one_add_value n e he))).trans
    (div_value (gapNum σ) (sumDen σ) e (sumDen_ne_zero σ) he)

/-- For a pure `σ` and a nonzero start `x₀`, the midpoint step with generator `-2σ` ends at an `x`
for which both half steps, from `x₀` to `x` and from `x` to `[x, x₀, x]`, have projective fidelity
`((1 - N(σ)) / (1 + N(σ)))²`. -/
theorem midpoint_projective_kernel (σ x₀ x : RationalQuaternion) (pure : Eq σ.num.w Int.zero)
    (nonzero : x₀.num.Nonzero) (step : CayleyStepEquation σ x₀ x) :
    let k := (IntRatio.one.sub σ.normSq).mul (IntRatio.one.add σ.normSq).inv
    And (Equivalent (Ternion.kappa x₀.num x.num) (k.mul k))
      (Equivalent (Ternion.kappa x.num (Ternion.triad x.num x₀.num x.num)) (k.mul k)) :=
  let law := intRingLaws
  let w := Int.ofNat (sumDen σ)
  let c := gapNum σ
  let d := Int.ofNat x.den
  let d₀ := Int.ofNat x₀.den
  let D := x₀.num.dot x.num
  let n := Int.ofNat x.num.normSq
  let n₀ := Int.ofNat x₀.num.normSq
  have hn₀ := Quaternion.normSq_ne_zero nonzero
  have norms := cayley_norm_cross pure step
  have hn : Not (Eq x.num.normSq Nat.zero) := fun h =>
    (Nat.mul_eq_zero.mp (norms.symm.trans ((congrArg (Nat.mul (x₀.den.mul x₀.den)) h).trans
      (Nat.mul_zero (x₀.den.mul x₀.den))))).elim (den_square_ne_zero x) hn₀
  have inner := cayley_cross pure step
  let vars := Variables.cons w (Variables.cons d₀ (Variables.cons D (Variables.cons c
    (Variables.cons d (Variables.cons n₀ (Variables.cons n (Variables.nil intRing)))))))
  let left := e0.mul (e1.mul e2)
  let right := e3.mul (e4.mul e5)
  have cross : Eq ((D.mul D).mul (w.mul w)) ((c.mul c).mul (n₀.mul n)) :=
    Int.eq_of_mul_eq_mul_left
      (Int.mul_ne_zero (Int.ofNat_succ_ne_zero x₀.denPred) (Int.ofNat_succ_ne_zero x₀.denPred))
      ((Polynomial.prove intRing law vars ((e1.mul e1).mul ((e2.mul e2).mul (e0.mul e0)))
          (left.mul left) rfl).trans
        ((Eq.map₂ Int.mul inner inner).trans
          ((Polynomial.prove intRing law vars (right.mul right)
              (((e3.mul e3).mul e5).mul ((e4.mul e4).mul e5)) rfl).trans
            ((congrArg ((c.mul c).mul n₀).mul (congrArg Int.ofNat norms).symm).trans
              (Polynomial.prove intRing law vars
                (((e3.mul e3).mul e5).mul ((e1.mul e1).mul e6))
                ((e1.mul e1).mul ((e3.mul e3).mul (e5.mul e6))) rfl)))))
  have square := (IntRatio.mul_congr (cayley_ratio σ) (cayley_ratio σ)).trans
    (equivalent_of_eq (IntRatio.value_mul c c (sumDen σ) (sumDen σ)))
  have first : Equivalent (Ternion.kappa x₀.num x.num) _ :=
    ((IntRatio.value_cross_iff (D.mul D) (c.mul c) (x₀.num.normSq.mul x.num.normSq)
      ((sumDen σ).mul (sumDen σ)) (Ternion.nat_mul_ne_zero hn₀ hn)
      (Ternion.nat_mul_ne_zero (sumDen_ne_zero σ) (sumDen_ne_zero σ))).mpr cross).trans square.symm
  And.intro first ((kappa_triad_succ x₀.num x.num nonzero
    (Quaternion.nonzero_of_normSq_ne_zero hn)).symm.trans first)

/-! ### The signed fidelity -/

/-- A rational quaternion is a unit exactly when the squared norm of its numerator is the square of
its denominator. -/
theorem isUnit_iff (x : RationalQuaternion) :
    Iff x.IsUnit (Eq x.num.normSq (x.den.mul x.den)) :=
  let n := Int.ofNat x.num.normSq
  let e := Int.ofNat (x.den.mul x.den)
  let cross := IntRatio.value_cross_iff n Int.one (x.den.mul x.den) Nat.zero.succ
    (den_square_ne_zero x) (Nat.succ_ne_zero Nat.zero)
  Iff.intro
    (fun h => Int.ofNat_inj.mp ((Int.mul_one n).symm.trans ((cross.mp h).trans (Int.one_mul e))))
    (fun h => cross.mpr ((Int.mul_one n).trans
      ((congrArg Int.ofNat h).trans (Int.one_mul e).symm)))

/-- The signed fidelity `(1 + ⟨x, y⟩) / 2`, written with one common denominator. -/
def signedFidelity (x y : RationalQuaternion) : IntRatio :=
  let r := x.den.mul y.den
  value ((Int.ofNat r).add (x.num.dot y.num)) (r.mul Nat.zero.succ.succ)

/-- A unit rational quaternion as a point of the rational spinor sphere. -/
def toSpinor (x : RationalQuaternion) (unit : x.IsUnit) : PythSpinor :=
  PythSpinor.ofNumerator x.num x.denPred ((isUnit_iff x).mp unit)

/-- On unit quaternions the signed fidelity is the signed fidelity of the spinor sphere. -/
theorem signedFidelity_eq_kappa_spin (x y : RationalQuaternion) (hx : x.IsUnit) (hy : y.IsUnit) :
    Eq (PythSpinor.kappa_spin (toSpinor x hx) (toSpinor y hy)) (signedFidelity x y) := rfl

/-- The point `[x, x₀, x]` reached by repeating the half step from `x₀` to `x`. -/
def fullStep (x₀ x : RationalQuaternion) : RationalQuaternion :=
  ⟨Ternion.triad x.num x₀.num x.num,
    IntRatio.mulDenPred (IntRatio.mulDenPred x.denPred x₀.denPred) x.denPred⟩

private theorem dot_triad (a b : Quaternion) :
    Eq (b.dot (Ternion.triad b a b)) ((b.dot b).mul (a.dot b)) :=
  let e := RingQuaternion.exprRing
  let vars := RingQuaternion.values (ofInt a) (RingQuaternion.values (ofInt b)
    (Variables.nil intRing))
  let V := RingQuaternion.variables Nat.zero
  let W := RingQuaternion.variables Nat.zero.succ.succ.succ.succ
  Polynomial.prove intRing intRingLaws vars
    (RingQuaternion.dot e W (RingQuaternion.mul e
      (RingQuaternion.mul e W (RingQuaternion.conj e V)) W))
    ((RingQuaternion.dot e W W).mul (RingQuaternion.dot e V W)) rfl

/-- For a unit `x`, the half steps from `x₀` to `x` and from `x` to `[x, x₀, x]` have the same
signed fidelity. -/
theorem signedFidelity_fullStep (x₀ x : RationalQuaternion) (unit : x.IsUnit) :
    Equivalent (signedFidelity x (fullStep x₀ x)) (signedFidelity x₀ x) :=
  let d := x.den
  let d₀ := x₀.den
  let k := d.mul d
  let r := d₀.mul d
  let D := x₀.num.dot x.num
  have den : Eq (fullStep x₀ x).den ((d.mul d₀).mul d) :=
    (IntRatio.nat_denominator_mul (IntRatio.mulDenPred x.denPred x₀.denPred) x.denPred).symm.trans
      (congrArg (fun n : Nat => n.mul d)
        (IntRatio.nat_denominator_mul x.denPred x₀.denPred).symm)
  have radius : Eq (d.mul (fullStep x₀ x).den) (r.mul k) :=
    (congrArg d.mul den).trans ((congrArg d.mul (Nat.mul_assoc d d₀ d)).trans
      ((Nat.mul_assoc d d r).symm.trans (Nat.mul_comm k r)))
  have inner : Eq (x.num.dot (fullStep x₀ x).num) (D.mul (Int.ofNat k)) :=
    (dot_triad x₀.num x.num).trans
      ((congrArg (fun n : Int => n.mul D) (x.num.normSq_cast.symm.trans
        (congrArg Int.ofNat ((isUnit_iff x).mp unit)))).trans (Int.mul_comm (Int.ofNat k) D))
  have numerator : Eq ((Int.ofNat (d.mul (fullStep x₀ x).den)).add
      (x.num.dot (fullStep x₀ x).num)) (((Int.ofNat r).add D).mul (Int.ofNat k)) :=
    (Eq.map₂ (fun (n : Nat) (i : Int) => (Int.ofNat n).add i) radius inner).trans
      (Int.add_mul (Int.ofNat r) D (Int.ofNat k)).symm
  have denominator : Eq ((d.mul (fullStep x₀ x).den).mul Nat.zero.succ.succ)
      ((r.mul Nat.zero.succ.succ).mul k) :=
    (congrArg (fun n : Nat => n.mul Nat.zero.succ.succ) radius).trans
      (Nat.mul_right_comm r k Nat.zero.succ.succ)
  (equivalent_of_eq (Eq.map₂ value numerator denominator)).trans
    (IntRatio.value_scale_of_ne_zero ((Int.ofNat r).add D) (r.mul Nat.zero.succ.succ) k
      (den_square_ne_zero x))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem two_split : Eq two (Int.one.add Int.one) := rfl

/-- For a pure `σ` and a unit start `x₀`, the midpoint step with generator `-2σ` ends at an `x` for
which both half steps, from `x₀` to `x` and from `x` to `[x, x₀, x]`, have signed fidelity
`1 / (1 + N(σ))`. -/
theorem midpoint_signed_kernel (σ x₀ x : RationalQuaternion) (pure : Eq σ.num.w Int.zero)
    (unit : x₀.IsUnit) (step : CayleyStepEquation σ x₀ x) :
    let k := (IntRatio.one.add σ.normSq).inv
    And (Equivalent (signedFidelity x₀ x) k)
      (Equivalent (signedFidelity x (fullStep x₀ x)) k) :=
  let law := intRingLaws
  let e := σ.den.mul σ.den
  let Q := Int.ofNat e
  let N := Int.ofNat σ.num.normSq
  let d := Int.ofNat x.den
  let d₀ := Int.ofNat x₀.den
  let D := x₀.num.dot x.num
  let r := x₀.den.mul x.den
  have h₀ := (isUnit_iff x₀).mp unit
  have unitEnd : x.IsUnit := (isUnit_iff x).mpr
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (den_square_ne_zero x₀))
      ((cayley_norm_cross pure step).trans
        ((congrArg (x.den.mul x.den).mul h₀).trans
          (Nat.mul_comm (x.den.mul x.den) (x₀.den.mul x₀.den)))))
  have inner : Eq ((Q.add N).mul (d₀.mul D)) ((Q.sub N).mul (d.mul (d₀.mul d₀))) :=
    (cayley_cross pure step).trans
      (congrArg (fun n : Nat => (Q.sub N).mul (d.mul (Int.ofNat n))) h₀)
  let vars := Variables.cons Q (Variables.cons N (Variables.cons d₀ (Variables.cons d
    (Variables.cons D (Variables.nil intRing)))))
  let sum := e0.add e1
  let gap := e0.sub e1
  have reduced : Eq ((Q.add N).mul D) ((Q.sub N).mul (d.mul d₀)) :=
    Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero x₀.denPred)
      ((Polynomial.prove intRing law vars (e2.mul (sum.mul e4)) (sum.mul (e2.mul e4)) rfl).trans
        (inner.trans (Polynomial.prove intRing law vars (gap.mul (e3.mul (e2.mul e2)))
          (e2.mul (gap.mul (e3.mul e2))) rfl)))
  have cross : Eq (((d₀.mul d).add D).mul (Q.add N)) (Q.mul ((d₀.mul d).mul two)) :=
    (Polynomial.prove intRing law vars (((e2.mul e3).add e4).mul sum)
        (((e2.mul e3).mul sum).add (sum.mul e4)) rfl).trans
      ((congrArg ((d₀.mul d).mul (Q.add N)).add reduced).trans
        ((Polynomial.prove intRing law vars (((e2.mul e3).mul sum).add (gap.mul (e3.mul e2)))
            (e0.mul ((e2.mul e3).mul (Expr.one.add .one))) rfl).trans
          (congrArg (fun n : Int => Q.mul ((d₀.mul d).mul n)) two_split.symm)))
  have value_inv : Equivalent (IntRatio.one.add σ.normSq).inv (value Q (sumDen σ)) :=
    (IntRatio.inv_congr (one_add_value N e (den_square_ne_zero σ))).trans
      (equivalent_of_eq (inv_value (sumDen σ) e (sumDen_ne_zero σ) (den_square_ne_zero σ)))
  have first : Equivalent (signedFidelity x₀ x) (IntRatio.one.add σ.normSq).inv :=
    ((IntRatio.value_cross_iff ((d₀.mul d).add D) Q (r.mul Nat.zero.succ.succ) (sumDen σ)
      (Ternion.nat_mul_ne_zero (Ternion.nat_mul_ne_zero (Nat.succ_ne_zero x₀.denPred)
        (Nat.succ_ne_zero x.denPred)) (Nat.succ_ne_zero Nat.zero.succ))
      (sumDen_ne_zero σ)).mpr cross).trans value_inv.symm
  And.intro first ((signedFidelity_fullStep x₀ x unitEnd).trans first)

end Omega.Calculus.MidpointDrift
