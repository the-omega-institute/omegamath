/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.TwoCycles
import OmegaMath.Arithmetic.LinearCertificate
import OmegaMath.Arithmetic.Pulse
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Periods in the ratio two to three. A clock can keep the gap within `2 * r` up to the step before
the common return `6 * d - 1` and reach `6 * r` there, with positive charges and equal means.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (PeriodicFrom pulse pulse_hit pulse_miss pulse_periodic dvd_or_not)
open Omega.Arithmetic.Linear
open Omega.FiniteOrbit (orbit)
open Omega.Geometry.BargmannGram.Polynomial (Expr)

private def two (r : Int) : Int := (Int.ofNat 2).mul r
private def four (r : Int) : Int := (Int.ofNat 4).mul r

section Certificates
set_option allowUnsafeReducibility true
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat

private theorem charge_positive {w lo a b : Int} (ha : lo.le a) (hb : b.le (lo.add w)) :
    Int.lt Int.zero ((w.add Int.one).add (a.sub b)) :=
  let x := Expr.var
  le_of_combination (values4 w lo a b) ((Expr.const Int.zero).add (Expr.const Int.one))
    (((x 0).add (Expr.const Int.one)).add ((x 2).sub (x 3)))
    (((x 2).sub (x 1)).add (((x 1).add (x 0)).sub (x 3))) rfl (Int.nonneg_add ha hb)

private theorem same_width (r : Int) : Eq (two r) ((two r).neg.add (four r)) :=
  let x := Expr.var 0
  eq_of_normal (values2 r Int.zero) ((Expr.const (Int.ofNat 2)).mul x)
    ((((Expr.const (Int.ofNat 2)).mul x).neg).add ((Expr.const (Int.ofNat 4)).mul x)) rfl

private theorem below_two {r : Int} (hr : Int.zero.le r) : (two r).neg.le (two r) :=
  let x := Expr.var 0
  le_of_combination (values2 r Int.zero) (((Expr.const (Int.ofNat 2)).mul x).neg)
    ((Expr.const (Int.ofNat 2)).mul x)
    ((Expr.const (Int.ofNat 4)).mul (x.sub (Expr.const Int.zero))) rfl (nonneg_times 4 hr)

private theorem two_nonneg {r : Int} (hr : Int.zero.le r) : Int.zero.le (two r) :=
  let x := Expr.var 0
  le_of_combination (values2 r Int.zero) (Expr.const Int.zero)
    ((Expr.const (Int.ofNat 2)).mul x)
    ((Expr.const (Int.ofNat 2)).mul (x.sub (Expr.const Int.zero))) rfl (nonneg_times 2 hr)

private theorem neg_two_nonpos {r : Int} (hr : Int.zero.le r) : (two r).neg.le Int.zero :=
  let x := Expr.var 0
  le_of_combination (values2 r Int.zero) ((Expr.const (Int.ofNat 2)).mul x).neg
    (Expr.const Int.zero)
    ((Expr.const (Int.ofNat 2)).mul (x.sub (Expr.const Int.zero))) rfl (nonneg_times 2 hr)

private theorem four_nonneg {r : Int} (hr : Int.zero.le r) : Int.zero.le (four r) :=
  let x := Expr.var 0
  le_of_combination (values2 r Int.zero) (Expr.const Int.zero)
    ((Expr.const (Int.ofNat 4)).mul x)
    ((Expr.const (Int.ofNat 4)).mul (x.sub (Expr.const Int.zero))) rfl (nonneg_times 4 hr)

private theorem left_only (r : Int) :
    Eq ((four r).sub ((two r).add Int.zero)) (two r) :=
  let x := Expr.var 0
  eq_of_normal (values2 r Int.zero) (((Expr.const (Int.ofNat 4)).mul x).sub
    (((Expr.const (Int.ofNat 2)).mul x).add (Expr.const Int.zero)))
    ((Expr.const (Int.ofNat 2)).mul x) rfl

private theorem right_potential (r : Int) : Eq ((two r).add (four r).neg) (two r).neg :=
  let x := Expr.var 0
  eq_of_normal (values2 r Int.zero) (((Expr.const (Int.ofNat 2)).mul x).add
    ((Expr.const (Int.ofNat 4)).mul x).neg) ((Expr.const (Int.ofNat 2)).mul x).neg rfl

private theorem all_three (r : Int) :
    Eq ((four r).sub (two r).neg) ((Int.ofNat 6).mul r) :=
  let x := Expr.var 0
  eq_of_normal (values2 r Int.zero) (((Expr.const (Int.ofNat 4)).mul x).sub
    ((Expr.const (Int.ofNat 2)).mul x).neg) ((Expr.const (Int.ofNat 6)).mul x) rfl

end Certificates

/-- The value is `-2 * r`, zero or `2 * r`. -/
private def Level (r x : Int) : Prop :=
  Or (Eq x (two r).neg) (Or (Eq x Int.zero) (Eq x (two r)))

private theorem Level.bounds {r x : Int} (hr : Int.zero.le r) (h : Level r x) :
    And ((two r).neg.le x) (x.le (two r)) :=
  let P := fun x : Int => And ((two r).neg.le x) (x.le (two r))
  h.elim (fun e => Eq.subst (motive := P) e.symm (And.intro (Int.le_refl _) (below_two hr)))
    (fun h => h.elim
      (fun e => Eq.subst (motive := P) e.symm
        (And.intro (neg_two_nonpos hr) (two_nonneg hr)))
      (fun e => Eq.subst (motive := P) e.symm (And.intro (below_two hr) (Int.le_refl _))))

private def leftPart (d : Nat) (r : Int) : Nat → Int := pulse (four r) (Nat.mul 2 d)

private def rightPart (d : Nat) (r : Int) (n : Nat) : Int :=
  (pulse (two r) d n).add (pulse (four r).neg (Nat.mul 3 d) n)

private theorem six_dvd {d n : Nat} (two : Arithmetic.Dvd (Nat.mul 2 d) n)
    (three : Arithmetic.Dvd (Nat.mul 3 d) n) : Arithmetic.Dvd (Nat.mul 6 d) n :=
  have a : Arithmetic.Dvd (Nat.mul 6 d) (Nat.mul 3 n) :=
    two.elim (fun k hk => Exists.intro k ((congrArg (Nat.mul 3) hk).trans
      ((Nat.mul_assoc 3 (Nat.mul 2 d) k).symm.trans
        (congrArg (fun m : Nat => m.mul k) (Nat.mul_assoc 3 2 d).symm))))
  have b : Arithmetic.Dvd (Nat.mul 6 d) (Nat.mul 2 n) :=
    three.elim (fun k hk => Exists.intro k ((congrArg (Nat.mul 2) hk).trans
      ((Nat.mul_assoc 2 (Nat.mul 3 d) k).symm.trans
        (congrArg (fun m : Nat => m.mul k) (Nat.mul_assoc 2 3 d).symm))))
  have rest : Eq ((Nat.mul 3 n).sub (Nat.mul 2 n)) n :=
    (congrArg (fun m : Nat => m.sub (Nat.mul 2 n)) (Nat.succ_mul 2 n)).trans
      (Nat.add_sub_cancel_left (Nat.mul 2 n) n)
  Eq.subst (motive := Arithmetic.Dvd (Nat.mul 6 d)) rest (Nat.dvd_sub a b)

private theorem rightPart_level (d : Nat) (r : Int) (n : Nat) : Level r (rightPart d r n) :=
  (dvd_or_not d n.succ).elim
    (fun hd => (dvd_or_not (Nat.mul 3 d) n.succ).elim
      (fun h => Or.inl ((Eq.map₂ Int.add (pulse_hit _ hd) (pulse_hit _ h)).trans
        (right_potential r)))
      (fun h => Or.inr (Or.inr ((Eq.map₂ Int.add (pulse_hit _ hd) (pulse_miss _ h)).trans
        (Int.add_zero _)))))
    (fun hd => Or.inr (Or.inl (Eq.map₂ Int.add (pulse_miss _ hd)
      (pulse_miss _ (fun h => hd (Arithmetic.dvd_trans (Arithmetic.dvd_mul_left d 3) h))))))

private theorem leftPart_bounds {d : Nat} {r : Int} (hr : Int.zero.le r) (n : Nat) :
    And (Int.zero.le (leftPart d r n)) ((leftPart d r n).le (Int.zero.add (four r))) :=
  let P := fun x : Int => And (Int.zero.le x) (x.le (Int.zero.add (four r)))
  have positive : Int.zero.le (four r) := four_nonneg hr
  have top : Eq (Int.zero.add (four r)) (four r) := Int.zero_add _
  (dvd_or_not (Nat.mul 2 d) n.succ).elim
    (fun h => Eq.subst (motive := P) (pulse_hit _ h).symm
      (And.intro positive (Int.le_of_eq top.symm)))
    (fun h => Eq.subst (motive := P) (pulse_miss _ h).symm
      (And.intro (Int.le_refl _) (Eq.subst (motive := Int.zero.le) top.symm positive)))

private theorem gap_level {d n : Nat} {r : Int} (early : Nat.lt n.succ (Nat.mul 6 d)) :
    Level r ((leftPart d r n).sub (rightPart d r n)) :=
  (dvd_or_not d n.succ).elim
    (fun hd => (dvd_or_not (Nat.mul 2 d) n.succ).elim
      (fun h2 => (dvd_or_not (Nat.mul 3 d) n.succ).elim
        (fun h3 => False.elim (Arithmetic.lt_irrefl n.succ (Nat.lt_of_lt_of_le early
          (Nat.le_of_dvd (Nat.succ_pos n) (six_dvd h2 h3)))))
        (fun h3 => Or.inr (Or.inr ((Eq.map₂ Int.sub (pulse_hit _ h2)
          (Eq.map₂ Int.add (pulse_hit _ hd) (pulse_miss _ h3))).trans (left_only r)))))
      (fun h2 => (dvd_or_not (Nat.mul 3 d) n.succ).elim
        (fun h3 => Or.inr (Or.inr ((Eq.map₂ Int.sub (pulse_miss _ h2)
          ((Eq.map₂ Int.add (pulse_hit _ hd) (pulse_hit _ h3)).trans
            (right_potential r))).trans ((Int.zero_sub _).trans (Int.neg_neg _)))))
        (fun h3 => Or.inl ((Eq.map₂ Int.sub (pulse_miss _ h2)
          ((Eq.map₂ Int.add (pulse_hit _ hd) (pulse_miss _ h3)).trans
            (Int.add_zero _))).trans (Int.zero_sub _)))))
    (fun hd => Or.inr (Or.inl (Eq.map₂ Int.sub
      (pulse_miss _ (fun h => hd (Arithmetic.dvd_trans (Arithmetic.dvd_mul_left d 2) h)))
      (Eq.map₂ Int.add (pulse_miss _ hd)
        (pulse_miss _ (fun h => hd (Arithmetic.dvd_trans (Arithmetic.dvd_mul_left d 3) h)))))))

private theorem gap_last {d n : Nat} (r : Int) (last : Eq n.succ (Nat.mul 6 d)) :
    Eq ((leftPart d r n).sub (rightPart d r n)) ((Int.ofNat 6).mul r) :=
  have six : ∀ k m, Eq (Nat.mul k m) 6 → Arithmetic.Dvd (Nat.mul k d) n.succ := fun k m h =>
    Exists.intro m (last.trans ((congrArg (fun s : Nat => s.mul d) h.symm).trans
      ((Nat.mul_assoc k m d).trans ((congrArg (Nat.mul k) (Nat.mul_comm m d)).trans
        (Nat.mul_assoc k d m).symm))))
  have one : Arithmetic.Dvd d n.succ :=
    Eq.subst (motive := fun m => Arithmetic.Dvd m n.succ) (Nat.one_mul d) (six 1 6 rfl)
  (Eq.map₂ Int.sub (pulse_hit _ (six 2 3 rfl))
    ((Eq.map₂ Int.add (pulse_hit _ one) (pulse_hit _ (six 3 2 rfl))).trans
      (right_potential r))).trans (all_three r)

/-- **The factor three for periods two to three.** For `d` at least two and every nonnegative `r`
there are clocks with positive charges on cycles of lengths `2 * d` and `3 * d` with the mean
charge `4 * r + 1`. Their gap stays between `-2 * r` and `2 * r` before the index `6 * d - 1` and
is `6 * r` there. -/
theorem archiveClock_two_three_finite_radius_factor_sharp (d : Nat) (r : Int)
    (hd : Nat.le 2 d) (hr : Int.zero.le r) :
    let State := TwoCycleStates (Nat.mul 2 d) (Nat.mul 3 d)
    let mean := ((Int.ofNat 4).mul r).add Int.one
    Exists (fun step : State → State => Exists (fun charge : State → Int =>
      Exists (fun left : State => Exists (fun right : State =>
        And (∀ s, Int.lt Int.zero (charge s))
        (And (Eq (orbit step left (Nat.mul 2 d)) left)
        (And (Eq (orbit step right (Nat.mul 3 d)) right)
        (And (Eq (clockPrefixCharge step charge left (Nat.mul 2 d))
          ((Int.ofNat (Nat.mul 2 d)).mul mean))
        (And (Eq (clockPrefixCharge step charge right (Nat.mul 3 d))
          ((Int.ofNat (Nat.mul 3 d)).mul mean))
        (And (∀ k, Nat.lt k ((Nat.mul 6 d).sub 1) →
          And (((Int.ofNat 2).mul r).neg.le (clockPrefixGap step charge left right k))
            ((clockPrefixGap step charge left right k).le ((Int.ofNat 2).mul r)))
          (Eq (clockPrefixGap step charge left right ((Nat.mul 6 d).sub 1))
            ((Int.ofNat 6).mul r))))))))))) :=
  let mean := (four r).add Int.one
  let rise : Nat → Int := fun n => (Int.ofNat n).mul mean
  have positive : Nat.lt Nat.zero d := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd
  have times : ∀ k, Nat.lt Nat.zero k → Nat.lt Nat.zero (Nat.mul k d) := fun _ h =>
    Nat.mul_pos h positive
  have constant : ∀ n : Nat, Eq ((rise n.succ).sub (rise n)) mean := fun n =>
    (congrArg (fun z : Int => z.sub (rise n)) (Int.add_mul (Int.ofNat n) Int.one mean)).trans
      (((congrArg (fun z : Int => z.sub (rise n)) (Int.add_comm (rise n) _)).trans
        (Int.add_sub_cancel _ _)).trans (Int.one_mul mean))
  have riseSteady : ∀ e, PeriodicFrom (fun n => (rise n.succ).sub (rise n)) Nat.zero e :=
    fun e n _ => (constant (n.add e)).trans (constant n).symm
  have noOne : Not (Arithmetic.Dvd d Nat.one) := fun h => Nat.lt_irrefl 1
    (Nat.lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.succ_pos 0) h))
  have start : Eq (leftPart d r Nat.zero) (rightPart d r Nat.zero) :=
    (pulse_miss _ (fun h => noOne (Arithmetic.dvd_trans (Arithmetic.dvd_mul_left d 2) h))).trans
      (Eq.map₂ Int.add (pulse_miss _ noOne)
        (pulse_miss _ (fun h => noOne (Arithmetic.dvd_trans (Arithmetic.dvd_mul_left d 3) h)))).symm
  have last : Eq ((Nat.mul 6 d).sub 1).succ (Nat.mul 6 d) :=
    Nat.succ_pred_eq_of_pos (times 6 (Nat.succ_pos 5))
  have charge : ∀ {n : Nat} {x : Int}, Int.lt Int.zero (mean.add x) →
      Int.lt Int.zero (((rise n.succ).sub (rise n)).add x) := fun {n x} h =>
    Eq.subst (motive := fun z : Int => Int.lt Int.zero (z.add x)) (constant n).symm h
  (exists_two_cycles (times 2 (Nat.succ_pos 1)) (times 3 (Nat.succ_pos 2)) (rise := rise)
    (f := leftPart d r) (g := rightPart d r) (Int.zero_mul mean) (riseSteady _) (riseSteady _)
    (pulse_periodic _ (Arithmetic.dvd_refl _))
    (fun n h => Eq.map₂ Int.add (pulse_periodic _ (Arithmetic.dvd_mul_left d 3) n h)
      (pulse_periodic _ (Arithmetic.dvd_refl _) n h)) start
    (P := fun c => Int.lt Int.zero c)
    (fun n => charge (charge_positive (leftPart_bounds hr n.succ).left
      (leftPart_bounds hr n).right))
    (fun n => charge (charge_positive ((rightPart_level d r n.succ).bounds hr).left
      (Eq.subst (motive := Int.le _) (same_width r)
        ((rightPart_level d r n).bounds hr).right)))).elim (fun step h =>
      h.elim (fun charge h => h.elim (fun left h => h.elim (fun right h =>
        have value := h.right.right.right.right.right
        Exists.intro step (Exists.intro charge (Exists.intro left (Exists.intro right
          (And.intro h.left (And.intro h.right.left (And.intro h.right.right.left
            (And.intro h.right.right.right.left (And.intro h.right.right.right.right.left
              (And.intro
                (fun k early => (Eq.subst (motive := Level r) (value k).symm
                  (gap_level (Eq.subst (motive := Nat.lt k.succ) last
                    (Nat.succ_lt_succ early)))).bounds hr)
                ((value _).trans (gap_last r last)))))))))))))))

end Omega.Computability.ArchivePeriod
