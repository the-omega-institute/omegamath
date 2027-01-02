/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.IrrationalValues.LinearForms
public import OmegaMath.Calculus.Functions.Pi.Sine
public import OmegaMath.Calculus.Functions.Pi.Total

/-!
Omega original.

The zeros of sine and cosine. A convergent sequence `x` satisfies `sin x = 0` exactly when it equals
`k pi` for an integer `k`, and `cos x = 0` exactly when it equals `k pi + pi / 2`. The integer is
found by comparing `x` with `0` and with `pi` and shifting by one period at a time.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Overlap point)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const AtMost Precedes)
open PowerSeries (sin cos)
open Integral.StreamExtension (natural_succ)
open Arithmetic.Machin (natural four)

variable {D : RatioInterval} {X Y Z W : ConvergentSequence}

/-! ### The strict order on the ring -/

/-- The strict order of two convergent sequences. -/
def Less (X Y : ConvergentSequence) : Prop := Precedes X.val Y.val

/-- Equal numbers may be exchanged in a strict inequality. -/
theorem Less.congr (e : convergentRing.eqv X Z) (f : convergentRing.eqv Y W) (h : Less X Y) :
    Less Z W :=
  Precedes.congr_of_convergent X.property.nested Y.property.nested Z.property W.property e f h

/-- The strict order is transitive. -/
theorem Less.trans (h : Less X Y) (g : Less Y Z) : Less X Z :=
  Precedes.trans X.property.nested Y.property.ordered Y.property.nested Z.property.nested h g

/-- Adding a number keeps the strict order. -/
theorem Less.add_left (Z : ConvergentSequence) (h : Less X Y) :
    Less (convergentRing.add Z X) (convergentRing.add Z Y) :=
  Precedes.add_left Z.property X.property Y.property h

/-- If `x < y`, then `x < z` or `z < y`. -/
theorem Less.compare (h : Less X Y) (Z : ConvergentSequence) : Or (Less X Z) (Less Z Y) :=
  Precedes.compare X.property.nested Y.property.nested Z.property h

/-- Negation reverses the strict order. -/
theorem Less.neg (h : Less X Y) : Less (convergentRing.neg Y) (convergentRing.neg X) :=
  Precedes.neg h

/-- The number `pi` is positive. -/
theorem zero_less_pi : Less convergentRing.zero piElement := pi_pos

/-- The sine is positive strictly between `0` and `pi`. -/
theorem sinOf_pos (h : Less convergentRing.zero X) (g : Less X piElement) :
    Less convergentRing.zero (sinOf X) := sin_pos X.property (inside_first X) h g

/-- Between `-pi` and `pi` the sine vanishes at zero only. -/
theorem sinOf_eq_zero_of_between (h : Less (convergentRing.neg piElement) X)
    (g : Less X piElement) (e : convergentRing.eqv (sinOf X) convergentRing.zero) :
    convergentRing.eqv X convergentRing.zero :=
  (sin_eq_zero_iff_of_between X.property (inside_first X) h g).mp e

/-! ### Integer multiples of `pi` -/

/-- The number `k pi` for an integer `k`. -/
def multiple (k : Int) : ConvergentSequence :=
  convergentRing.mul (constantSequence (FiniteRatio.ofInt k)) piElement

private theorem ofInt_add (k l : Int) : Equivalent (FiniteRatio.ofInt (k.add l))
    ((FiniteRatio.ofInt k).add (FiniteRatio.ofInt l)) :=
  IntRatio.Equivalent.symm (IntRatio.value_add_same k l Nat.zero.succ)

/-- `(k + l) pi = k pi + l pi`. -/
theorem multiple_add (k l : Int) : convergentRing.eqv (multiple (k.add l))
    (convergentRing.add (multiple k) (multiple l)) :=
  let K := constantSequence (FiniteRatio.ofInt k)
  let L := constantSequence (FiniteRatio.ofInt l)
  have sum : convergentRing.eqv (constantSequence (FiniteRatio.ofInt (k.add l)))
      (convergentRing.add K L) :=
    RatioInterval.Sequence.overlap_const (ofInt_add k l)
  convergentRingLaws.trans (convergentRingLaws.mul_congr sum (convergentRingLaws.refl piElement))
    (convergentRingLaws.add_mul K L piElement)

/-- `0 pi = 0`. -/
theorem multiple_zero : convergentRing.eqv (multiple Int.zero) convergentRing.zero :=
  prove convergentRing convergentRingLaws (.cons piElement (.nil convergentRing))
    (Expr.zero.mul e0) .zero rfl

/-- `1 pi = pi`. -/
theorem multiple_one : convergentRing.eqv (multiple Int.one) piElement :=
  prove convergentRing convergentRingLaws (.cons piElement (.nil convergentRing))
    (Expr.one.mul e0) e0 rfl

/-- `(-k) pi = -(k pi)`. -/
theorem multiple_neg (k : Int) :
    convergentRing.eqv (multiple k.neg) (convergentRing.neg (multiple k)) :=
  have cancel : convergentRing.eqv (convergentRing.add (multiple k) (multiple k.neg))
      convergentRing.zero :=
    convergentRingLaws.trans (convergentRingLaws.symm (multiple_add k k.neg))
      (Eq.subst (motive := fun j => convergentRing.eqv (multiple j) convergentRing.zero)
        (Int.add_right_neg k).symm multiple_zero)
  proveOf convergentRingLaws (.cons (multiple k) (.cons (multiple k.neg) (.nil convergentRing)))
    e1 e0.neg .one (e0.add e1) .zero cancel rfl

/- If `sin x = 0`, then `sin(x + pi) = 0`. -/
private theorem zero_add_pi (h : convergentRing.eqv (sinOf X) convergentRing.zero) :
    convergentRing.eqv (sinOf (convergentRing.add X piElement)) convergentRing.zero :=
  convergentRingLaws.trans (sinOf_add_pi X) (proveOf convergentRingLaws
    (.cons (sinOf X) (.nil convergentRing)) e0.neg .zero Expr.one.neg e0 .zero h rfl)

private theorem sinOf_multiple_nat (n : Nat) :
    convergentRing.eqv (sinOf (multiple (Int.ofNat n))) convergentRing.zero :=
  Nat.rec (motive := fun n => convergentRing.eqv (sinOf (multiple (Int.ofNat n)))
      convergentRing.zero)
    (convergentRingLaws.trans (sinOf_congr multiple_zero) sinOf_zero)
    (fun n ih => convergentRingLaws.trans (sinOf_congr (convergentRingLaws.trans
      (multiple_add (Int.ofNat n) Int.one) (convergentRingLaws.add_congr
        (convergentRingLaws.refl _) multiple_one))) (zero_add_pi ih)) n

/-- `sin(k pi) = 0` for every integer `k`. -/
theorem sinOf_multiple (k : Int) :
    convergentRing.eqv (sinOf (multiple k)) convergentRing.zero :=
  Int.rec (motive := fun k => convergentRing.eqv (sinOf (multiple k)) convergentRing.zero)
    sinOf_multiple_nat
    (fun n =>
      let P := multiple (Int.ofNat n.succ)
      have minus : convergentRing.eqv (multiple (Int.negSucc n)) (convergentRing.neg P) :=
        multiple_neg (Int.ofNat n.succ)
      convergentRingLaws.trans (sinOf_congr minus) (convergentRingLaws.trans (sinOf_neg P)
        (proveOf convergentRingLaws (.cons (sinOf P) (.nil convergentRing)) e0.neg .zero
          Expr.one.neg e0 .zero (sinOf_multiple_nat n.succ) rfl))) k

/-! ### The search for the integer -/

private theorem minus_pi_less_zero : Less (convergentRing.neg piElement) convergentRing.zero :=
  zero_less_pi.neg.congr (convergentRingLaws.refl _)
    (prove convergentRing convergentRingLaws (.nil convergentRing) Expr.zero.neg .zero rfl)

private theorem search (n : Nat) : ∀ X, Less (convergentRing.neg piElement) X →
    Less X (multiple (Int.ofNat n.succ)) → convergentRing.eqv (sinOf X) convergentRing.zero →
      Exists fun k : Int => convergentRing.eqv X (multiple k) :=
  have base (X : ConvergentSequence) (h : Less (convergentRing.neg piElement) X)
      (g : Less X piElement) (e : convergentRing.eqv (sinOf X) convergentRing.zero) :
      Exists fun k : Int => convergentRing.eqv X (multiple k) :=
    ⟨Int.zero, convergentRingLaws.trans (sinOf_eq_zero_of_between h g e)
      (convergentRingLaws.symm multiple_zero)⟩
  Nat.rec (motive := fun n => ∀ X, Less (convergentRing.neg piElement) X →
      Less X (multiple (Int.ofNat n.succ)) → convergentRing.eqv (sinOf X) convergentRing.zero →
        Exists fun k : Int => convergentRing.eqv X (multiple k))
    (fun X h g e => base X h (g.congr (convergentRingLaws.refl X) multiple_one) e)
    (fun n ih X h g e => (zero_less_pi.compare X).elim
      (fun p =>
        let M := multiple (Int.ofNat n.succ)
        let Y := convergentRing.add (convergentRing.neg piElement) X
        let vars := Variables.cons X (.cons piElement (.cons M (.nil convergentRing)))
        have low : Less (convergentRing.neg piElement) Y :=
          (p.add_left (convergentRing.neg piElement)).congr (convergentRingLaws.add_zero _)
            (convergentRingLaws.refl Y)
        have high : Less Y M :=
          (g.add_left (convergentRing.neg piElement)).congr (convergentRingLaws.refl Y)
            (convergentRingLaws.trans (convergentRingLaws.add_congr (convergentRingLaws.refl _)
              (convergentRingLaws.trans (multiple_add (Int.ofNat n.succ) Int.one)
                (convergentRingLaws.add_congr (convergentRingLaws.refl M) multiple_one)))
              (prove convergentRing convergentRingLaws vars (e1.neg.add (e2.add e1)) e2 rfl))
        have back : convergentRing.eqv X (convergentRing.add Y piElement) :=
          prove convergentRing convergentRingLaws vars e0 ((e1.neg.add e0).add e1) rfl
        have vanish : convergentRing.eqv (sinOf Y) convergentRing.zero :=
          proveOf₂ convergentRingLaws
            (.cons (sinOf X) (.cons (sinOf Y) (.cons (sinOf (convergentRing.add Y piElement))
              (.nil convergentRing)))) e1 .zero (Expr.one.neg) e0 .zero .one e0 e1.neg
            e (convergentRingLaws.trans (sinOf_congr back) (sinOf_add_pi Y)) rfl
        (ih Y low high vanish).elim fun k hk => ⟨k.add Int.one,
          convergentRingLaws.trans back (convergentRingLaws.trans
            (convergentRingLaws.add_congr hk (convergentRingLaws.symm multiple_one))
            (convergentRingLaws.symm (multiple_add k Int.one)))⟩)
      (fun p => base X h p e)) n

/-- `1 < pi`. -/
theorem one_less_pi : Less convergentRing.one piElement :=
  let t := PowerSeries.thirdCoefficient
  let c := natural Nat.zero.succ.succ.succ
  have c3 : Equivalent c ((one.add one).add one) := equivalent_trans
    (natural_succ Nat.zero.succ.succ) (FiniteRatio.add_congr natural_two (equivalent_refl one))
  have unit : Equivalent (c.mul t) one :=
    FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
      (Arithmetic.Machin.natural_pos (Nat.succ_ne_zero _)))
  have value : Equivalent (one.add (one.add (one.sub t))) ((natural four).mul (one.sub t)) :=
    LinearForms.proveOf₄ rationalRingLaws
      (.cons t (.cons c (.cons (natural four) (.nil rationalRing))))
      (Expr.one.add (Expr.one.add (Expr.one.sub e0))) (e2.mul (Expr.one.sub e0))
      (Expr.one.sub e0).neg e2 ((Expr.one.add .one).add (Expr.one.add .one))
      e0.neg e1 ((Expr.one.add .one).add .one) .one (e1.mul e0) .one
      .zero .zero .zero natural_four c3 unit (equivalent_refl zero) rfl
  have positive : Lt zero (one.add (one.sub t)) := FiniteRatio.lt_of_lt_of_le
    FiniteRatio.zero_lt_one (FiniteRatio.le_congr (rationalRingLaws.add_zero one)
      (equivalent_refl _) (FiniteRatio.add_le_add_left
        (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_of_lt third_lt_one)) one))
  have less : Lt one ((natural four).mul (one.sub t)) :=
    FiniteRatio.lt_congr (equivalent_refl one) value (FiniteRatio.lt_add_of_pos positive one)
  (RatioInterval.Sequence.precedes_const_iff.mpr less).trans_atMost (convergent_const one)
    (convergent_const _).nested isDyadic_pi.convergent pi_bounds.left

private theorem bound_multiple (n : Nat) :
    Less (constantSequence (natural n)) (multiple (Int.ofNat n.succ)) :=
  Nat.rec (motive := fun n => Less (constantSequence (natural n)) (multiple (Int.ofNat n.succ)))
    (zero_less_pi.congr (convergentRingLaws.refl _) (convergentRingLaws.symm multiple_one))
    (fun n ih =>
      let N := constantSequence (natural n)
      let M := multiple (Int.ofNat n.succ)
      have left : convergentRing.eqv (convergentRing.add convergentRing.one N)
          (constantSequence (natural n.succ)) :=
        RatioInterval.Sequence.overlap_const (equivalent_trans (rationalRingLaws.add_comm _ _)
          (equivalent_symm (natural_succ n)))
      have middle : Less (convergentRing.add M convergentRing.one)
          (convergentRing.add M piElement) := one_less_pi.add_left M
      ((ih.add_left convergentRing.one).congr left (convergentRingLaws.add_comm _ _)).trans
        (middle.congr (convergentRingLaws.refl _) (convergentRingLaws.symm
          (convergentRingLaws.trans (multiple_add (Int.ofNat n.succ) Int.one)
            (convergentRingLaws.add_congr (convergentRingLaws.refl M) multiple_one))))) n

/-- Every number is less than some multiple `(n + 1) pi`. -/
theorem exists_less_multiple (X : ConvergentSequence) :
    Exists fun n : Nat => Less X (multiple (Int.ofNat n.succ)) :=
  let u := (X.val Nat.zero).upper
  let n := (Nat.zero.succ.succ).pow u.num.natAbs
  have small : Le u (natural n) :=
    FiniteRatio.le_trans (FiniteRatio.le_abs_self u) (FiniteRatio.abs_le_twoPow u)
  have below : AtMost X.val (const (natural n)) := fun k =>
    FiniteRatio.le_trans (FiniteRatio.le_trans (X.property.ordered k)
      (X.property.nested Nat.zero k (Nat.zero_le k)).right) small
  ⟨n, below.trans_precedes X.property (convergent_const _).nested (multiple _).property
    (bound_multiple n)⟩

/-- `sin x = 0` exactly when `x = k pi` for some integer `k`. -/
theorem sinOf_eq_zero_iff : Iff (convergentRing.eqv (sinOf X) convergentRing.zero)
    (Exists fun k : Int => convergentRing.eqv X (multiple k)) :=
  Iff.intro
    (fun e => (minus_pi_less_zero.compare X).elim
      (fun h => (exists_less_multiple X).elim fun n hn => search n X h hn e)
      (fun h =>
        let Y := convergentRing.neg X
        have positive : Less convergentRing.zero Y := h.neg.congr
          (prove convergentRing convergentRingLaws (.nil convergentRing) Expr.zero.neg .zero rfl)
          (convergentRingLaws.refl Y)
        have vanish : convergentRing.eqv (sinOf Y) convergentRing.zero :=
          convergentRingLaws.trans (sinOf_neg X) (proveOf convergentRingLaws
            (.cons (sinOf X) (.nil convergentRing)) e0.neg .zero Expr.one.neg e0 .zero e rfl)
        (exists_less_multiple Y).elim fun n hn =>
          (search n Y (minus_pi_less_zero.trans positive) hn vanish).elim fun k hk =>
            ⟨k.neg, convergentRingLaws.trans
              (convergentRingLaws.symm (convergentRingLaws.neg_neg X))
              (convergentRingLaws.trans (convergentRingLaws.neg_congr hk)
                (convergentRingLaws.symm (multiple_neg k)))⟩))
    (fun h => h.elim fun k hk => convergentRingLaws.trans (sinOf_congr hk) (sinOf_multiple k))

/-- `cos x = 0` exactly when `x = k pi + pi / 2` for some integer `k`. -/
theorem cosOf_eq_zero_iff : Iff (convergentRing.eqv (cosOf X) convergentRing.zero)
    (Exists fun k : Int => convergentRing.eqv X (convergentRing.add (multiple k) halfElement)) :=
  let Y := convergentRing.add halfElement (convergentRing.neg X)
  have turn : convergentRing.eqv (sinOf Y) (cosOf X) := sinOf_halfPi_sub X
  let vars (Z : ConvergentSequence) :=
    Variables.cons X (.cons halfElement (.cons Z (.nil convergentRing)))
  Iff.intro
    (fun e => (sinOf_eq_zero_iff.mp (convergentRingLaws.trans turn e)).elim fun k hk =>
      ⟨k.neg, convergentRingLaws.symm (convergentRingLaws.trans (convergentRingLaws.add_congr
        (multiple_neg k) (convergentRingLaws.refl halfElement)) (proveOf convergentRingLaws
          (vars (multiple k)) (e2.neg.add e1) e0 .one (e1.add e0.neg) e2 hk rfl))⟩)
    (fun h => h.elim fun k hk => convergentRingLaws.trans (convergentRingLaws.symm turn)
      (sinOf_eq_zero_iff.mpr ⟨k.neg, convergentRingLaws.symm (convergentRingLaws.trans
        (multiple_neg k) (proveOf convergentRingLaws (vars (multiple k)) e2.neg
          (e1.add e0.neg) .one e0 (e2.add e1) hk rfl))⟩))

/-- For a convergent sequence `x` the sine computed on any domain is zero exactly when `x = k pi`
for some integer `k`. -/
theorem sin_eq_zero_iff {x : Nat → RatioInterval} (cx : Convergent x)
    (hx : ∀ n, Inside (x n) D) :
    Iff (RatioInterval.Sequence.Overlap ((sin D).along x) (const zero))
      (Exists fun k : Int => RatioInterval.Sequence.Overlap x (multiple k).val) :=
  let X : ConvergentSequence := ⟨x, cx⟩
  let S : ConvergentSequence := ⟨(sin D).along x, (sin D).convergent_along cx hx⟩
  have same : convergentRing.eqv S (sinOf X) := sin_along X
  Iff.trans (Iff.intro
    (fun h : convergentRing.eqv S convergentRing.zero =>
      convergentRingLaws.trans (convergentRingLaws.symm same) h)
    (fun h => convergentRingLaws.trans same h)) (sinOf_eq_zero_iff (X := X))

end Omega.Pi
