/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Bounds
public import OmegaMath.Calculus.Functions.Arctangent.Circle
public import OmegaMath.Calculus.Functions.IntervalArguments

/-!
Omega original.

The number `pi = 4 arctan 1` as a computed sequence of intervals with widths at most `2 ^ -k`, and
the values of sine and cosine at `pi` and at `pi / 2`: `cos(pi / 2) = 0`, `sin(pi / 2) = 1`,
`cos pi = -1` and `sin pi = 0`. The values at `x + pi`, `x + 2 pi`, `pi - x` and `pi / 2 - x` follow
from the addition formulas, so sine and cosine have the period `2 pi`.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const overlap_trans_of_convergent)
open RatioInterval.Sequence (AtMost Precedes IsDyadic)
open Integral (StreamExtension)
open Integral.StreamExtension (natural_succ)
open PowerSeries (sin cos)
open Arctangent (arctan)
open Arithmetic.Machin (natural four)
open Arithmetic.MachinNumerals (two)

variable {D E F : RatioInterval}

/-! ### Addition formulas for sequences -/

section Sequences

variable {x y z : Nat → RatioInterval}

/-- `sin(x + y) = sin x cos y + cos x sin y` for convergent sequences; `z` is any representation of
the sum. -/
theorem sin_add (cx : Convergent x) (cy : Convergent y) (cz : Convergent z)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E) (hz : ∀ n, Inside (z n) F)
    (e : RatioInterval.Sequence.Overlap z (RatioInterval.Sequence.add x y)) :
    RatioInterval.Sequence.Overlap ((sin F).along z)
      (RatioInterval.Sequence.add
        (RatioInterval.Sequence.mul ((sin D).along x) ((cos E).along y))
        (RatioInterval.Sequence.mul ((cos D).along x) ((sin E).along y))) := fun n =>
  PowerSeries.sin_add_of_overlap (cx.ordered n) (cy.ordered n) (cz.ordered n) (hx n) (hy n) (hz n)
    (e n) n

/-- `cos(x + y) = cos x cos y - sin x sin y` for convergent sequences; `z` is any representation of
the sum. -/
theorem cos_add (cx : Convergent x) (cy : Convergent y) (cz : Convergent z)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) E) (hz : ∀ n, Inside (z n) F)
    (e : RatioInterval.Sequence.Overlap z (RatioInterval.Sequence.add x y)) :
    RatioInterval.Sequence.Overlap ((cos F).along z)
      (RatioInterval.Sequence.add
        (RatioInterval.Sequence.mul ((cos D).along x) ((cos E).along y))
        (RatioInterval.Sequence.neg
          (RatioInterval.Sequence.mul ((sin D).along x) ((sin E).along y)))) := fun n =>
  PowerSeries.cos_add_of_overlap (cx.ordered n) (cy.ordered n) (cz.ordered n) (hx n) (hy n) (hz n)
    (e n) n

end Sequences

/-! ### The number -/

/-- The function `4 arctan x` at the domain `[1, 1]`. -/
def fourArctan : StreamExtension (point one) := (arctan (point one)).smul (natural four)

/-- The function `2 arctan x` at the domain `[1, 1]`. -/
def twoArctan : StreamExtension (point one) := (arctan (point one)).smul (natural two)

/-- The number `pi = 4 arctan 1`. The interval at level `k` has width at most `2 ^ -k`. -/
def pi : Nat → RatioInterval := fourArctan.stream one

/-- The number `pi / 2 = 2 arctan 1`. -/
def halfPi : Nat → RatioInterval := twoArctan.stream one

/-- The intervals of `pi` are nested, their endpoints are in order, and the width at level `k` is at
most `2 ^ -k`. -/
theorem isDyadic_pi : IsDyadic pi := fourArctan.isDyadic_stream (inside_refl (point one))

/-- The intervals of `pi / 2` are nested, their endpoints are in order, and the width at level `k`
is at most `2 ^ -k`. -/
theorem isDyadic_halfPi : IsDyadic halfPi :=
  twoArctan.isDyadic_stream (inside_refl (point one))

/-- All intervals of `pi` lie in the one at level zero. -/
theorem pi_inside (n : Nat) : Inside (pi n) (pi Nat.zero) :=
  isDyadic_pi.nested Nat.zero n (Nat.zero_le n)

/-- All intervals of `pi / 2` lie in the one at level zero. -/
theorem halfPi_inside (n : Nat) : Inside (halfPi n) (halfPi Nat.zero) :=
  isDyadic_halfPi.nested Nat.zero n (Nat.zero_le n)

/-- The natural number two as a sum of ones. -/
theorem natural_two : Equivalent (natural two) (one.add one) :=
  equivalent_trans (natural_succ Nat.zero.succ) (FiniteRatio.add_congr (equivalent_trans
    (natural_succ Nat.zero) (rationalRingLaws.zero_add one)) (equivalent_refl one))

/-- The natural number four as a sum of ones. -/
theorem natural_four : Equivalent (natural four) ((one.add one).add (one.add one)) :=
  equivalent_trans (Arithmetic.Machin.natural_mul two two) (equivalent_trans
    (FiniteRatio.mul_congr natural_two natural_two) (prove rationalRing rationalRingLaws
      (.nil rationalRing) ((Expr.one.add .one).mul (Expr.one.add .one))
      ((Expr.one.add .one).add (Expr.one.add .one)) rfl))

/-- `pi = 4 arctan 1`, where the arctangent is computed on any interval that contains one. -/
theorem overlap_pi (h : Inside (point one) D) : RatioInterval.Sequence.Overlap pi
    (RatioInterval.Sequence.mul (const (natural four)) ((arctan D).value one)) :=
  have i := inside_refl (point one)
  have cq := (arctan D).convergent_value h
  overlap_trans_of_convergent isDyadic_pi.nested (fourArctan.convergent_value i)
    ((convergent_const _).mul cq).nested
    (RatioInterval.Sequence.overlap_sample (fourArctan.nested_value i) (fourArctan.nested_value i)
      (RatioInterval.Sequence.overlap_self_iff.mpr (fourArctan.ordered_value i)) _ (fun n => n))
    (fun n => RatioInterval.overlap_mul (RatioInterval.Sequence.overlap_self_iff.mpr
      (convergent_const (natural four)).ordered n) (Arctangent.overlap_arctan_value i h n))

/-- `pi / 2 = 2 arctan 1`, where the arctangent is computed on any interval that contains one. -/
theorem overlap_halfPi (h : Inside (point one) D) : RatioInterval.Sequence.Overlap halfPi
    (RatioInterval.Sequence.mul (const (natural two)) ((arctan D).value one)) :=
  have i := inside_refl (point one)
  have cq := (arctan D).convergent_value h
  overlap_trans_of_convergent isDyadic_halfPi.nested (twoArctan.convergent_value i)
    ((convergent_const _).mul cq).nested
    (RatioInterval.Sequence.overlap_sample (twoArctan.nested_value i) (twoArctan.nested_value i)
      (RatioInterval.Sequence.overlap_self_iff.mpr (twoArctan.ordered_value i)) _ (fun n => n))
    (fun n => RatioInterval.overlap_mul (RatioInterval.Sequence.overlap_self_iff.mpr
      (convergent_const (natural two)).ordered n) (Arctangent.overlap_arctan_value i h n))

/-- The number `pi` as an element of the ring of convergent sequences. -/
def piElement : ConvergentSequence := ⟨pi, isDyadic_pi.convergent⟩

/-- The number `pi / 2` as an element of the ring of convergent sequences. -/
def halfElement : ConvergentSequence := ⟨halfPi, isDyadic_halfPi.convergent⟩

/-- The number `arctan 1` as an element of the ring of convergent sequences. -/
def quarterElement : ConvergentSequence := (arctan (point one)).element (inside_refl (point one))

/-- `pi / 2` is twice `arctan 1`. -/
theorem halfPi_eq : convergentRing.eqv halfElement (convergentRing.add quarterElement
    quarterElement) :=
  let T : ConvergentSequence := constantSequence (natural two)
  have t : convergentRing.eqv T (convergentRing.add convergentRing.one convergentRing.one) :=
    RatioInterval.Sequence.overlap_const natural_two
  convergentRingLaws.trans (b := convergentRing.mul T quarterElement)
    (overlap_halfPi (inside_refl (point one)))
    (proveOf convergentRingLaws (.cons T (.cons quarterElement (.nil convergentRing)))
      (e0.mul e1) (e1.add e1) e1 e0 (Expr.one.add .one) t rfl)

/-- `pi` is twice `pi / 2`. -/
theorem pi_eq : convergentRing.eqv piElement (convergentRing.add halfElement halfElement) :=
  let T : ConvergentSequence := constantSequence (natural four)
  have t : convergentRing.eqv T (convergentRing.add
      (convergentRing.add convergentRing.one convergentRing.one)
      (convergentRing.add convergentRing.one convergentRing.one)) :=
    RatioInterval.Sequence.overlap_const natural_four
  have first : convergentRing.eqv piElement (convergentRing.mul T quarterElement) :=
    overlap_pi (inside_refl (point one))
  convergentRingLaws.trans first
    (proveOf₂ convergentRingLaws
      (.cons T (.cons quarterElement (.cons halfElement (.nil convergentRing))))
      (e0.mul e1) (e2.add e2) e1 e0 ((Expr.one.add .one).add (Expr.one.add .one))
      ((Expr.one.add .one).neg) e2 (e1.add e1) t halfPi_eq rfl)

/-! ### Sine and cosine at `pi / 2` and `pi` -/

/-- `sin(pi / 2) = 1` and `cos(pi / 2) = 0`. The interval `D` is any domain that contains
`pi / 2`. -/
theorem sin_cos_halfPi (h : ∀ n, Inside (halfPi n) D) :
    And (RatioInterval.Sequence.Overlap ((sin D).along halfPi) (const one))
      (RatioInterval.Sequence.Overlap ((cos D).along halfPi) (const zero)) :=
  let q := (arctan (point one)).value one
  have i := inside_refl (point one)
  let R := Arctangent.arctanRange (point one)
  have cq : Convergent q := (arctan (point one)).convergent_value i
  have hq (n : Nat) : Inside (q n) R :=
    Arctangent.inside_arctanRange (RatioInterval.ordered_point one) i n
  have self := RatioInterval.Sequence.overlap_self_iff.mpr cq.ordered
  have c1 := convergent_const one
  have i1 : ∀ _ : Nat, Inside (point one) (point one) := fun _ => i
  let s : ConvergentSequence := ⟨(sin R).along q, (sin R).convergent_along cq hq⟩
  let c : ConvergentSequence := ⟨(cos R).along q, (cos R).convergent_along cq hq⟩
  let S : ConvergentSequence := ⟨(sin D).along halfPi,
    (sin D).convergent_along isDyadic_halfPi.convergent h⟩
  let C : ConvergentSequence := ⟨(cos D).along halfPi,
    (cos D).convergent_along isDyadic_halfPi.convergent h⟩
  have same : convergentRing.eqv s (convergentRing.mul convergentRing.one c) :=
    Arctangent.sin_arctan (D := point one) c1 i1 cq hq self
  have square : convergentRing.eqv (convergentRing.mul (convergentRing.mul c c)
      (convergentRing.add convergentRing.one (convergentRing.mul convergentRing.one
        convergentRing.one))) convergentRing.one :=
    Arctangent.cos_arctan_mul_self (D := point one) c1 i1 cq hq self
  have sine : convergentRing.eqv S (convergentRing.add (convergentRing.mul s c)
      (convergentRing.mul c s)) := sin_add cq cq isDyadic_halfPi.convergent hq hq h halfPi_eq
  have cosine : convergentRing.eqv C (convergentRing.add (convergentRing.mul c c)
      (convergentRing.neg (convergentRing.mul s s))) :=
    cos_add cq cq isDyadic_halfPi.convergent hq hq h halfPi_eq
  let vars := Variables.cons s (.cons c (.nil convergentRing))
  And.intro
    (convergentRingLaws.trans sine (proveOf₂ convergentRingLaws vars
      ((e0.mul e1).add (e1.mul e0)) .one (e1.add e1) e0 (Expr.one.mul e1)
      .one ((e1.mul e1).mul (Expr.one.add (.mul .one .one))) .one same square rfl))
    (convergentRingLaws.trans cosine (proveOf convergentRingLaws vars
      ((e1.mul e1).add (e0.mul e0).neg) .zero (e0.add e1).neg e0 (Expr.one.mul e1) same rfl))

/-- `sin pi = 0` and `cos pi = -1`. The interval `D` is any domain that contains `pi`. -/
theorem sin_cos_pi (h : ∀ n, Inside (pi n) D) :
    And (RatioInterval.Sequence.Overlap ((sin D).along pi) (const zero))
      (RatioInterval.Sequence.Overlap ((cos D).along pi) (const one.neg)) :=
  let H := halfPi Nat.zero
  have ch := isDyadic_halfPi.convergent
  have cp := isDyadic_pi.convergent
  have v := sin_cos_halfPi halfPi_inside
  let s : ConvergentSequence := ⟨(sin H).along halfPi, (sin H).convergent_along ch halfPi_inside⟩
  let c : ConvergentSequence := ⟨(cos H).along halfPi, (cos H).convergent_along ch halfPi_inside⟩
  let S : ConvergentSequence := ⟨(sin D).along pi, (sin D).convergent_along cp h⟩
  let C : ConvergentSequence := ⟨(cos D).along pi, (cos D).convergent_along cp h⟩
  have vs : convergentRing.eqv s convergentRing.one := v.left
  have vc : convergentRing.eqv c convergentRing.zero := v.right
  have sine : convergentRing.eqv S (convergentRing.add (convergentRing.mul s c)
      (convergentRing.mul c s)) := sin_add ch ch cp halfPi_inside halfPi_inside h pi_eq
  have cosine : convergentRing.eqv C (convergentRing.add (convergentRing.mul c c)
      (convergentRing.neg (convergentRing.mul s s))) :=
    cos_add ch ch cp halfPi_inside halfPi_inside h pi_eq
  let vars := Variables.cons s (.cons c (.nil convergentRing))
  And.intro
    (convergentRingLaws.trans sine (proveOf convergentRingLaws vars
      ((e0.mul e1).add (e1.mul e0)) .zero (e0.add e0) e1 .zero vc rfl))
    (convergentRingLaws.trans cosine (proveOf₂ convergentRingLaws vars
      ((e1.mul e1).add (e0.mul e0).neg) Expr.one.neg e1 e1 .zero (e0.add .one).neg e0 .one vc vs
      rfl))

/-- `sin pi = 0`. -/
theorem sin_pi (h : ∀ n, Inside (pi n) D) :
    RatioInterval.Sequence.Overlap ((sin D).along pi) (const zero) := (sin_cos_pi h).left

/-- `cos pi = -1`. -/
theorem cos_pi (h : ∀ n, Inside (pi n) D) :
    RatioInterval.Sequence.Overlap ((cos D).along pi) (const one.neg) := (sin_cos_pi h).right

/-- `sin(pi / 2) = 1`. -/
theorem sin_halfPi (h : ∀ n, Inside (halfPi n) D) :
    RatioInterval.Sequence.Overlap ((sin D).along halfPi) (const one) := (sin_cos_halfPi h).left

/-- `cos(pi / 2) = 0`. -/
theorem cos_halfPi (h : ∀ n, Inside (halfPi n) D) :
    RatioInterval.Sequence.Overlap ((cos D).along halfPi) (const zero) := (sin_cos_halfPi h).right

end Omega.Pi
