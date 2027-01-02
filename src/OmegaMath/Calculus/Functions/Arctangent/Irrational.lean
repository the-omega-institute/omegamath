/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Circle
public import OmegaMath.Calculus.Functions.IrrationalValues.LinearForms
public import OmegaMath.Calculus.Functions.IntervalArguments
public import OmegaMath.Calculus.Functions.IrrationalValues.Arguments

/-!
Omega original.

Irrational numbers `a x + b` and `arctan x`. If `x` is irrational, then `a x + b` with rational `a`
and `b` is irrational exactly when `a` is not zero. The arctangent of a rational number `x` is
irrational exactly when `x` is not zero, because `cos(2 arctan x) = (1 - x²) / (1 + x²)` is rational
and the cosine of a nonzero rational number is irrational.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)

variable {x : Nat → RatioInterval}

/-- If `x` is irrational and `a`, `b` are rational, then `a x + b` is irrational exactly when `a` is
not zero. -/
theorem irrational_affine_iff (cx : Convergent x) (h : Irrational x) (a b : FiniteRatio) :
    Iff (Irrational (add (mul (const a) x) (const b))) (Not (Equivalent a zero)) :=
  Iff.intro
    (fun g z =>
      let X : ConvergentSequence := ⟨x, cx⟩
      have a0 : convergentRing.eqv (constantSequence a) convergentRing.zero := overlap_const z
      have same : convergentRing.eqv (convergentRing.add (convergentRing.mul (constantSequence a) X)
          (constantSequence b)) (constantSequence b) :=
        proveOf convergentRingLaws
          (.cons (constantSequence a) (.cons X (.cons (constantSequence b) (.nil convergentRing))))
          ((e0.mul e1).add e2) e2 e1 e0 .zero a0 rfl
      g.not_overlap b same)
    (fun z => h.of_image (fun r => (r.sub b).mul a.inv) (fun r n o =>
      have shifted : And (Le ((point a).mul (x n)).lower (r.sub b))
          (Le (r.sub b) ((point a).mul (x n)).upper) :=
        And.intro
          (FiniteRatio.le_congr (FiniteRatio.add_sub_cancel _ b) (equivalent_refl _)
            (FiniteRatio.add_le_add_right o.left b.neg))
          (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.add_sub_cancel _ b)
            (FiniteRatio.add_le_add_right o.right b.neg))
      ((RatioInterval.mul_range (point a) (x n) (r.sub b)).mp shifted).elim fun c hc =>
        hc.elim fun y hy =>
          have ca : Equivalent c a := RatioInterval.mem_point_iff.mp hy.left
          have unit := FiniteRatio.mul_inv_cancel_of_ne z
          have value : Equivalent y ((r.sub b).mul a.inv) :=
            LinearForms.proveOf₄ rationalRingLaws
              (.cons y (.cons a (.cons a.inv (.cons c (.cons (r.sub b) (.nil rationalRing))))))
              e0 (e4.mul e2) e2.neg e4 (e3.mul e0) (e0.mul e2).neg e3 e1
              e0.neg (e1.mul e2) .one .zero .zero .zero hy.right.right ca unit
              (equivalent_refl zero) rfl
          have inY := (RatioInterval.mem_iff_of_ordered (cx.ordered n)).mp hy.right.left
          And.intro (FiniteRatio.le_congr (equivalent_refl _) value inY.left)
            (FiniteRatio.le_congr value (equivalent_refl _) inY.right)))

/-- If `x` is irrational and `a` is rational, then `a x` is irrational exactly when `a` is not
zero. -/
theorem irrational_scale_iff (cx : Convergent x) (h : Irrational x) (a : FiniteRatio) :
    Iff (Irrational (mul (const a) x)) (Not (Equivalent a zero)) :=
  let M : ConvergentSequence := convergentRing.mul (constantSequence a) ⟨x, cx⟩
  have same : Overlap M.val (add M.val (const zero)) :=
    convergentRingLaws.symm (convergentRingLaws.add_zero M)
  Iff.trans (irrational_iff_of_overlap M.property (M.property.add (convergent_const zero)) same)
    (irrational_affine_iff cx h a zero)

end Omega.RatioInterval.Sequence

namespace Omega.Arctangent

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside point inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const Irrational)
open PowerSeries (sin cos)

variable {D F : RatioInterval}

/-- For rational `x` and a representation `y` of `arctan x` the number
`cos(2 y) = (1 - x²) / (1 + x²)` is rational. -/
theorem cos_two_arctan {x : FiniteRatio} {y z : Nat → RatioInterval} (hx : Inside (point x) D)
    (cy : Convergent y) (cz : Convergent z) (hz : ∀ n, Inside (z n) F)
    (e : RatioInterval.Sequence.Overlap ((arctan D).value x) y)
    (d : RatioInterval.Sequence.Overlap z (RatioInterval.Sequence.add y y)) :
    RatioInterval.Sequence.Overlap ((cos F).along z)
      (const ((one.sub (x.mul x)).mul (onePlus x).inv)) :=
  let K := y Nat.zero
  have hy (n : Nat) : Inside (y n) K := cy.nested Nat.zero n (Nat.zero_le n)
  have cx := convergent_const x
  let k := (one.sub (x.mul x)).mul (onePlus x).inv
  let X := constantSequence x
  let R := constantSequence k
  let s : ConvergentSequence := ⟨(sin K).along y, (sin K).convergent_along cy hy⟩
  let c : ConvergentSequence := ⟨(cos K).along y, (cos K).convergent_along cy hy⟩
  let C : ConvergentSequence := ⟨(cos F).along z, (cos F).convergent_along cz hz⟩
  have sx : convergentRing.eqv s (convergentRing.mul X c) :=
    sin_arctan cx (fun _ => hx) cy hy e
  have unit : convergentRing.eqv (convergentRing.mul (convergentRing.mul c c)
      (convergentRing.add convergentRing.one (convergentRing.mul X X))) convergentRing.one :=
    cos_arctan_mul_self cx (fun _ => hx) cy hy e
  have double : convergentRing.eqv C (convergentRing.add (convergentRing.mul c c)
      (convergentRing.neg (convergentRing.mul s s))) := fun n =>
    PowerSeries.cos_add_of_overlap (cy.ordered n) (cy.ordered n) (cz.ordered n) (hy n) (hy n)
      (hz n) (d n) n
  have ratio : Equivalent (k.mul (onePlus x)) (one.sub (x.mul x)) :=
    proveOf rationalRingLaws
      (.cons (one.sub (x.mul x)) (.cons (onePlus x) (.cons (onePlus x).inv (.nil rationalRing))))
      ((e0.mul e2).mul e1) e0 e0 (e1.mul e2) .one
      (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (onePlus_pos x))) rfl
  have quotient : convergentRing.eqv (convergentRing.mul R (convergentRing.add convergentRing.one
      (convergentRing.mul X X))) (convergentRing.add convergentRing.one (convergentRing.neg
        (convergentRing.mul X X))) :=
    (((RatioInterval.Sequence.Approximates.const k).mul
      ((RatioInterval.Sequence.Approximates.const one).add
        ((RatioInterval.Sequence.Approximates.const x).mul
          (RatioInterval.Sequence.Approximates.const x)))).overlap
      ((RatioInterval.Sequence.Approximates.const one).add
        ((RatioInterval.Sequence.Approximates.const x).mul
          (RatioInterval.Sequence.Approximates.const x)).neg) (N := Nat.zero) (fun _ _ => ratio))
  let u : Expr := e3.mul e3
  LinearForms.proveOf₄ convergentRingLaws
    (.cons C (.cons s (.cons c (.cons X (.cons R (.nil convergentRing))))))
    e0 e4 .one e0 ((e2.mul e2).add (e1.mul e1).neg)
    (e1.add (e3.mul e2)).neg e1 (e3.mul e2)
    e4 ((e2.mul e2).mul (Expr.one.add u)) .one
    (e2.mul e2).neg (e4.mul (Expr.one.add u)) (Expr.one.add u.neg)
    double sx unit quotient rfl

/-- The arctangent of a rational number `x` is irrational exactly when `x` is not zero. -/
theorem arctan_irrational_iff {x : FiniteRatio} (hx : Inside (point x) D) :
    Iff (Irrational ((arctan D).value x)) (Not (Equivalent x zero)) :=
  let Y : ConvergentSequence := (arctan D).element hx
  have cy := Y.property
  Iff.intro
    (fun h z =>
      let O : ConvergentSequence := (arctan (point zero)).element (inside_refl (point zero))
      have near : convergentRing.eqv Y O := fun n =>
        overlap_arctan D (point zero) (RatioInterval.ordered_point _)
          (RatioInterval.ordered_point _) hx (inside_refl _)
          (RatioInterval.Sequence.overlap_const z n) n n
      have value : convergentRing.eqv O convergentRing.zero :=
        hasValue_arctan_zero (D := point zero)
      h.not_overlap zero (convergentRingLaws.trans near value))
    (fun z =>
      let Z := convergentRing.add Y Y
      have hz (n : Nat) : Inside (Z.val n) (Z.val Nat.zero) :=
        Z.property.nested Nat.zero n (Nat.zero_le n)
      let k := (one.sub (x.mul x)).mul (onePlus x).inv
      have rational : RatioInterval.Sequence.Overlap ((cos (Z.val Nat.zero)).along Z.val)
          (const k) :=
        cos_two_arctan hx cy Z.property hz (RatioInterval.Sequence.overlap_self_iff.mpr cy.ordered)
          (convergentRingLaws.refl Z)
      have other : Not (Equivalent one k) := fun q =>
        have unit := FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos (onePlus_pos x))
        have double : Equivalent ((x.mul x).add (x.mul x)) zero :=
          proveOf₂ rationalRingLaws
            (.cons x (.cons (onePlus x).inv (.nil rationalRing)))
            ((e0.mul e0).add (e0.mul e0)) .zero
            (Expr.one.add (e0.mul e0)) .one ((Expr.one.sub (e0.mul e0)).mul e1)
            (Expr.one.sub (e0.mul e0)) ((Expr.one.add (e0.mul e0)).mul e1) .one q unit rfl
        have square : Equivalent (x.mul x) zero :=
          proveOf₂ rationalRingLaws (.cons x (.cons one.half (.nil rationalRing)))
            (e0.mul e0) .zero e1 ((e0.mul e0).add (e0.mul e0)) .zero
            (e0.mul e0).neg (e1.add e1) .one double (FiniteRatio.half_add_half one) rfl
        (FiniteRatio.mul_eq_zero_iff.mp square).elim z z
      have both : Irrational Z.val := PowerSeries.irrational_of_cos Z.property hz rational other
      let T := constantSequence one.half
      have half : convergentRing.eqv (convergentRing.add T T) convergentRing.one :=
        RatioInterval.Sequence.overlap_const (FiniteRatio.half_add_half one)
      have same : convergentRing.eqv (convergentRing.mul T Z) Y :=
        proveOf convergentRingLaws (.cons T (.cons Y (.nil convergentRing)))
          (e0.mul (e1.add e1)) e1 e1 (e0.add e0) .one half rfl
      have halved := (RatioInterval.Sequence.irrational_scale_iff Z.property both one.half).mpr
        (FiniteRatio.ne_zero_of_pos (FiniteRatio.half_pos FiniteRatio.zero_lt_one))
      halved.of_overlap (convergentRing.mul T Z).property.nested cy same)

end Omega.Arctangent
