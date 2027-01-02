/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Pi.Zeros

/-!
Omega original.

The number `pi` is the least positive zero of the sine, and it is the only positive zero of the
sine without a smaller one. The periods of the sine are exactly the integer multiples of `2 pi`, and
so are the periods of the cosine. Hence `2 pi` is the least positive period of both functions.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf e0 e1 e2 e3)
open FiniteRatio (Equivalent zero one equivalent_refl equivalent_symm)
open RatioInterval (Mem Overlap point)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (AtMost atMost_iff_not_precedes)

variable {P X Y : ConvergentSequence}

/-! ### The least positive zero of the sine -/

private theorem not_zero_of_pos (p : Less convergentRing.zero X) :
    Not (convergentRing.eqv X convergentRing.zero) := fun e =>
  (RatioInterval.Sequence.overlap_iff_not_precedes.mp e).right p

/-- Every positive zero of the sine is at least `pi`. -/
theorem pi_atMost_of_sinOf_eq_zero (p : Less convergentRing.zero P)
    (z : convergentRing.eqv (sinOf P) convergentRing.zero) : AtMost piElement.val P.val :=
  atMost_iff_not_precedes.mpr fun l => not_zero_of_pos (sinOf_pos p l) z

/-- A number is `pi` exactly when it is positive, the sine is zero there, and the sine is zero at no
positive number below it. -/
theorem eq_pi_iff : Iff (convergentRing.eqv P piElement)
    (And (Less convergentRing.zero P) (And (convergentRing.eqv (sinOf P) convergentRing.zero)
      (∀ X, Less convergentRing.zero X → Less X P →
        Not (convergentRing.eqv (sinOf X) convergentRing.zero)))) :=
  Iff.intro
    (fun e => And.intro
      (zero_less_pi.congr (convergentRingLaws.refl _) (convergentRingLaws.symm e))
      (And.intro (convergentRingLaws.trans (sinOf_congr e) sinOf_pi)
        (fun X p l => not_zero_of_pos (sinOf_pos p (l.congr (convergentRingLaws.refl X) e)))))
    (fun h => RatioInterval.Sequence.overlap_iff_not_precedes.mpr (And.intro
      (fun l => not_zero_of_pos (sinOf_pos h.left l) h.right.left)
      (fun l => h.right.right piElement zero_less_pi l sinOf_pi)))

/-! ### Where the cosine is one -/

/-- A number is zero if its square is zero. -/
theorem eq_zero_of_square
    (h : convergentRing.eqv (convergentRing.mul X X) convergentRing.zero) :
    convergentRing.eqv X convergentRing.zero := fun n =>
  ((RatioInterval.mul_range (X.val n) (X.val n) zero).mp
    (And.intro (h n).left (h n).right)).elim fun _ ha => ha.elim fun _ hb =>
      have inside {c : FiniteRatio} (m : Mem c (X.val n)) (e : Equivalent c zero) :
          Overlap (X.val n) (point zero) :=
        have i := (RatioInterval.mem_iff_of_ordered (X.property.ordered n)).mp m
        And.intro (FiniteRatio.le_congr (equivalent_refl _) e i.left)
          (FiniteRatio.le_congr e (equivalent_refl _) i.right)
      (FiniteRatio.mul_eq_zero_iff.mp (equivalent_symm hb.right.right)).elim
        (inside hb.left) (inside hb.right.left)

/-- `cos x = 1` exactly when `x` is an integer multiple of `2 pi`. -/
theorem cosOf_eq_one_iff : Iff (convergentRing.eqv (cosOf P) convergentRing.one)
    (Exists fun k : Int => convergentRing.eqv P (multiple (k.add k))) :=
  -- `cos(q + q) = 1 - 2 sin² q`
  have double (Q : ConvergentSequence) : convergentRing.eqv
      (cosOf (convergentRing.add Q Q)) (convergentRing.add convergentRing.one (convergentRing.neg
        (convergentRing.add (convergentRing.mul (sinOf Q) (sinOf Q))
          (convergentRing.mul (sinOf Q) (sinOf Q))))) :=
    convergentRingLaws.trans (cosOf_add Q Q) (proveOf convergentRingLaws
      (.cons (cosOf Q) (.cons (sinOf Q) (.nil convergentRing)))
      ((e0.mul e0).add (e1.mul e1).neg)
      (Expr.one.add ((e1.mul e1).add (e1.mul e1)).neg) .one ((e0.mul e0).add (e1.mul e1)) .one
      (cosOf_sinOf_square Q) rfl)
  Iff.intro
    (fun h =>
      let H := constantSequence one.half
      let Q := convergentRing.mul H P
      let s := convergentRing.mul (sinOf Q) (sinOf Q)
      have hh : convergentRing.eqv (convergentRing.add H H) convergentRing.one :=
        RatioInterval.Sequence.overlap_const (FiniteRatio.half_add_half one)
      have whole : convergentRing.eqv P (convergentRing.add Q Q) :=
        proveOf convergentRingLaws (.cons P (.cons H (.nil convergentRing))) e0
          ((e1.mul e0).add (e1.mul e0)) e0.neg (e1.add e1) .one hh rfl
      have value : convergentRing.eqv (convergentRing.add convergentRing.one
          (convergentRing.neg (convergentRing.add s s))) convergentRing.one :=
        convergentRingLaws.trans (convergentRingLaws.symm (double Q))
          (convergentRingLaws.trans (cosOf_congr (convergentRingLaws.symm whole)) h)
      have square : convergentRing.eqv s convergentRing.zero :=
        Omega.Polynomial.proveOf₂ convergentRingLaws (.cons s (.cons H (.nil convergentRing))) e0
          .zero e0.neg (e1.add e1) .one e1.neg (Expr.one.add (e0.add e0).neg) .one hh value rfl
      (sinOf_eq_zero_iff.mp (eq_zero_of_square square)).elim fun k hk =>
        ⟨k, convergentRingLaws.trans whole (convergentRingLaws.trans
          (convergentRingLaws.add_congr hk hk) (convergentRingLaws.symm (multiple_add k k)))⟩)
    (fun h => h.elim fun k hk =>
      convergentRingLaws.trans (cosOf_congr (convergentRingLaws.trans hk (multiple_add k k)))
        (convergentRingLaws.trans (double (multiple k)) (proveOf convergentRingLaws
          (.cons (sinOf (multiple k)) (.nil convergentRing))
          (Expr.one.add ((e0.mul e0).add (e0.mul e0)).neg) .one (e0.add e0).neg e0 .zero
          (sinOf_multiple k) rfl)))

/-! ### The periods -/

/-- The number `P` is a period of the function `f`: `f(x + P) = f(x)` for every `x`. -/
def IsPeriod (f : ConvergentSequence → ConvergentSequence) (P : ConvergentSequence) : Prop :=
  ∀ X, convergentRing.eqv (f (convergentRing.add X P)) (f X)

private theorem multiple_values (e : Exists fun k : Int =>
    convergentRing.eqv P (multiple (k.add k))) :
    And (convergentRing.eqv (sinOf P) convergentRing.zero)
      (convergentRing.eqv (cosOf P) convergentRing.one) :=
  And.intro (e.elim fun _ hk => convergentRingLaws.trans (sinOf_congr hk) (sinOf_multiple _))
    (cosOf_eq_one_iff.mpr e)

/-- The periods of the sine are exactly the integer multiples of `2 pi`. -/
theorem isPeriod_sinOf_iff : Iff (IsPeriod sinOf P)
    (Exists fun k : Int => convergentRing.eqv P (multiple (k.add k))) :=
  Iff.intro
    (fun h => cosOf_eq_one_iff.mp
      -- `cos P = sin(pi / 2 + P) = sin(pi / 2) = 1`
      (have turn : convergentRing.eqv (sinOf (convergentRing.add halfElement P)) (cosOf P) :=
        convergentRingLaws.trans (sinOf_congr (convergentRingLaws.add_congr
          (convergentRingLaws.refl halfElement) (convergentRingLaws.symm
            (convergentRingLaws.neg_neg P)))) (convergentRingLaws.trans
          (sinOf_halfPi_sub (convergentRing.neg P)) (cosOf_neg P))
      have top : convergentRing.eqv (sinOf halfElement) convergentRing.one :=
        sin_halfPi halfPi_inside
      convergentRingLaws.trans (convergentRingLaws.symm turn)
        (convergentRingLaws.trans (h halfElement) top)))
    (fun e X =>
      have v := multiple_values e
      convergentRingLaws.trans (sinOf_add X P) (Omega.Polynomial.proveOf₂ convergentRingLaws
        (.cons (sinOf X) (.cons (cosOf X) (.cons (sinOf P) (.cons (cosOf P)
          (.nil convergentRing))))) ((e0.mul e3).add (e1.mul e2)) e0 e1 e2 .zero e0 e3 .one
        v.left v.right rfl))

/-- The periods of the cosine are exactly the integer multiples of `2 pi`. -/
theorem isPeriod_cosOf_iff : Iff (IsPeriod cosOf P)
    (Exists fun k : Int => convergentRing.eqv P (multiple (k.add k))) :=
  Iff.intro
    (fun h => cosOf_eq_one_iff.mp
      -- `cos P = cos(0 + P) = cos 0 = 1`
      (convergentRingLaws.trans (cosOf_congr (prove convergentRing convergentRingLaws
          (.cons P (.nil convergentRing)) e0 (Expr.zero.add e0) rfl))
        (convergentRingLaws.trans (h convergentRing.zero) cosOf_zero)))
    (fun e X =>
      have v := multiple_values e
      convergentRingLaws.trans (cosOf_add X P) (Omega.Polynomial.proveOf₂ convergentRingLaws
        (.cons (sinOf X) (.cons (cosOf X) (.cons (sinOf P) (.cons (cosOf P)
          (.nil convergentRing))))) ((e1.mul e3).add (e0.mul e2).neg) e1 e0.neg e2 .zero e1 e3 .one
        v.left v.right rfl))

/-- The number `P` is the least positive period of the function `f`. -/
def IsLeastPeriod (f : ConvergentSequence → ConvergentSequence) (P : ConvergentSequence) : Prop :=
  And (Less convergentRing.zero P) (And (IsPeriod f P)
    (∀ Q, Less convergentRing.zero Q → IsPeriod f Q → AtMost P.val Q.val))

private theorem pos_of_double (h : Less convergentRing.zero (convergentRing.add X X)) :
    Less convergentRing.zero X :=
  (h.compare X).elim (fun p => p) (fun p =>
    (p.add_left (convergentRing.neg X)).congr
      (prove convergentRing convergentRingLaws (.cons X (.nil convergentRing)) (e0.neg.add e0) .zero
        rfl)
      (prove convergentRing convergentRingLaws (.cons X (.nil convergentRing))
        (e0.neg.add (e0.add e0)) e0 rfl))

private theorem two_pi_atMost (p : Less convergentRing.zero P)
    (e : Exists fun k : Int => convergentRing.eqv P (multiple (k.add k))) :
    AtMost (convergentRing.add piElement piElement).val P.val :=
  e.elim fun k hk =>
    have half : convergentRing.eqv P (convergentRing.add (multiple k) (multiple k)) :=
      convergentRingLaws.trans hk (multiple_add k k)
    have least := pi_atMost_of_sinOf_eq_zero
      (pos_of_double (p.congr (convergentRingLaws.refl _) half)) (sinOf_multiple k)
    AtMost.trans (convergentRing.add piElement piElement).property.nested
      (convergentRing.add (multiple k) (multiple k)).property P.property.nested
      (AtMost.add least least) (AtMost.of_overlap (convergentRingLaws.symm half))

private theorem two_pi_pos : Less convergentRing.zero (convergentRing.add piElement piElement) :=
  zero_less_pi.trans ((zero_less_pi.add_left piElement).congr
    (convergentRingLaws.add_zero piElement) (convergentRingLaws.refl _))

/-- `2 pi` is the least positive period of the sine. -/
theorem isLeastPeriod_sinOf : IsLeastPeriod sinOf (convergentRing.add piElement piElement) :=
  And.intro two_pi_pos (And.intro sinOf_add_two_pi
    (fun _ p h => two_pi_atMost p (isPeriod_sinOf_iff.mp h)))

/-- `2 pi` is the least positive period of the cosine. -/
theorem isLeastPeriod_cosOf : IsLeastPeriod cosOf (convergentRing.add piElement piElement) :=
  And.intro two_pi_pos (And.intro cosOf_add_two_pi
    (fun _ p h => two_pi_atMost p (isPeriod_cosOf_iff.mp h)))

end Omega.Pi
