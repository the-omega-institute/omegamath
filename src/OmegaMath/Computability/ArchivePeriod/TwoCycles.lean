/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.OneAction
import OmegaMath.Arithmetic.LinearCertificate
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Clocks on two disjoint cycles with a prescribed gap. The charge of a step is the increment of a
common sequence plus the change of a potential, so the accumulated charges are known exactly.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (lcm PeriodicFrom)
open Omega.FiniteOrbit (orbit)

/-- The period of the cycle on the given side. -/
def cyclePeriod (p q : Nat) (side : Bool) : Nat := Bool.rec p q side

/-- A finite disjoint union of cycles, with the side identifying the period. -/
abbrev TwoCycleStates (p q : Nat) := Sigma (fun side : Bool => Fin (cyclePeriod p q side))

section Cycles
variable {p q : Nat} (positive : ∀ side, Nat.lt Nat.zero (cyclePeriod p q side))

private def cycleAt (side : Bool) (n : Nat) : TwoCycleStates p q :=
  ⟨side, ⟨n.mod (cyclePeriod p q side), Nat.mod_lt n (positive side)⟩⟩

private def cycleStep (x : TwoCycleStates p q) : TwoCycleStates p q :=
  cycleAt positive x.fst x.snd.val.succ

private theorem cycleAt_congr (side : Bool) {m n : Nat}
    (h : Eq (m.mod (cyclePeriod p q side)) (n.mod (cyclePeriod p q side))) :
    Eq (cycleAt positive side m) (cycleAt positive side n) :=
  Eq.rec (motive := fun r e => Eq (cycleAt positive side m)
    (⟨side, ⟨r, Eq.subst (motive := fun r => Nat.lt r (cyclePeriod p q side)) e
      (Nat.mod_lt m (positive side))⟩⟩ : TwoCycleStates p q)) rfl h

private theorem step_cycleAt (side : Bool) (n : Nat) :
    Eq (cycleStep positive (cycleAt positive side n)) (cycleAt positive side n.succ) :=
  cycleAt_congr positive side (Nat.mod_add_mod n (cyclePeriod p q side) Nat.one)

private theorem orbit_cycle (side : Bool) (n : Nat) :
    Eq (orbit (cycleStep positive) (cycleAt positive side Nat.zero) n)
      (cycleAt positive side n) :=
  Nat.rec (motive := fun n => Eq (orbit (cycleStep positive)
      (cycleAt positive side Nat.zero) n) (cycleAt positive side n)) rfl
    (fun n ih => (congrArg (cycleStep positive) ih).trans (step_cycleAt positive side n)) n

private theorem cycle_closes (side : Bool) :
    Eq (orbit (cycleStep positive) (cycleAt positive side Nat.zero) (cyclePeriod p q side))
      (cycleAt positive side Nat.zero) :=
  (orbit_cycle positive side _).trans (cycleAt_congr positive side
    ((Nat.mod_self _).trans (Nat.zero_mod _).symm))

private theorem cycleAt_val (x : TwoCycleStates p q) :
    Eq (cycleAt positive x.fst x.snd.val) x :=
  Eq.rec (motive := fun r e => Eq (cycleAt positive x.fst x.snd.val)
    (⟨x.fst, ⟨r, Eq.subst (motive := fun r => Nat.lt r (cyclePeriod p q x.fst)) e
      (Nat.mod_lt x.snd.val (positive x.fst))⟩⟩ : TwoCycleStates p q)) rfl
    (Nat.mod_eq_of_lt x.snd.isLt)

/-- The charge of a step from the state with index `n` on a side with the given potential. -/
private def cycleRise (rise potential : Nat → Int) (n : Nat) : Int :=
  ((rise n.succ).sub (rise n)).add ((potential n.succ).sub (potential n))

private def cycleCharge (rise : Nat → Int) (potential : Bool → Nat → Int)
    (x : TwoCycleStates p q) : Int :=
  cycleRise rise (potential x.fst) x.snd.val

private theorem cycleCharge_at {rise : Nat → Int} {potential : Bool → Nat → Int}
    (steady : ∀ side n, Eq (cycleRise rise (potential side) (n.mod (cyclePeriod p q side)))
      (cycleRise rise (potential side) n)) (side : Bool) (n : Nat) :
    Eq (cycleCharge rise potential (cycleAt positive side n))
      (cycleRise rise (potential side) n) := steady side n

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem telescope (r r' a b z : Int) :
    Eq ((r.add (a.sub z)).add ((r'.sub r).add (b.sub a))) (r'.add (b.sub z)) :=
  let x := Geometry.BargmannGram.Polynomial.Expr.var
  Arithmetic.Linear.eq_of_normal (Arithmetic.Linear.values5 r r' a b z)
    (((x 0).add ((x 2).sub (x 4))).add (((x 1).sub (x 0)).add ((x 3).sub (x 2))))
    ((x 1).add ((x 3).sub (x 4))) rfl

private theorem prefix_cycle {rise : Nat → Int} {potential : Bool → Nat → Int}
    (steady : ∀ side n, Eq (cycleRise rise (potential side) (n.mod (cyclePeriod p q side)))
      (cycleRise rise (potential side) n)) (origin : Eq (rise Nat.zero) Int.zero)
    (side : Bool) (n : Nat) :
    Eq (clockPrefixCharge (cycleStep positive) (cycleCharge rise potential)
        (cycleAt positive side Nat.zero) n)
      ((rise n).add ((potential side n).sub (potential side Nat.zero))) :=
  Nat.rec (motive := fun n => Eq (clockPrefixCharge (cycleStep positive)
        (cycleCharge rise potential) (cycleAt positive side Nat.zero) n)
      ((rise n).add ((potential side n).sub (potential side Nat.zero))))
    (Eq.map₂ Int.add origin (Int.sub_self (potential side Nat.zero))).symm
    (fun n ih => (Eq.map₂ Int.add ih ((congrArg (cycleCharge rise potential)
        (orbit_cycle positive side n)).trans (cycleCharge_at positive steady side n))).trans
      (telescope _ _ _ _ _)) n

end Cycles

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem gap_of_prefix (r a b z : Int) :
    Eq ((r.add (a.sub z)).sub (r.add (b.sub z))) (a.sub b) :=
  let x := Geometry.BargmannGram.Polynomial.Expr.var
  Arithmetic.Linear.eq_of_normal (Arithmetic.Linear.values4 r a b z)
    (((x 0).add ((x 1).sub (x 3))).sub ((x 0).add ((x 2).sub (x 3)))) ((x 1).sub (x 2)) rfl

/-- **Clocks with a prescribed gap.** Let `f` have the period `p`, let `g` have the period `q`, let
both start at the same value, and let the increments of `rise` have both periods. Then two
disjoint cycles of lengths `p` and `q` carry a charge whose totals over one cycle are `rise p` and
`rise q` and whose gap is `f - g`. Every property of the numbers listed below holds for all
charges. -/
theorem exists_two_cycles {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    {rise f g : Nat → Int} (origin : Eq (rise Nat.zero) Int.zero)
    (riseP : PeriodicFrom (fun n => (rise n.succ).sub (rise n)) Nat.zero p)
    (riseQ : PeriodicFrom (fun n => (rise n.succ).sub (rise n)) Nat.zero q)
    (hf : PeriodicFrom f Nat.zero p) (hg : PeriodicFrom g Nat.zero q)
    (start : Eq (f Nat.zero) (g Nat.zero)) {P : Int → Prop}
    (left : ∀ n, P (((rise n.succ).sub (rise n)).add ((f n.succ).sub (f n))))
    (right : ∀ n, P (((rise n.succ).sub (rise n)).add ((g n.succ).sub (g n)))) :
    Exists (fun step : TwoCycleStates p q → TwoCycleStates p q =>
      Exists (fun charge : TwoCycleStates p q → Int =>
      Exists (fun l : TwoCycleStates p q => Exists (fun r : TwoCycleStates p q =>
        And (∀ state, P (charge state))
        (And (Eq (orbit step l p) l) (And (Eq (orbit step r q) r)
        (And (Eq (clockPrefixCharge step charge l p) (rise p))
        (And (Eq (clockPrefixCharge step charge r q) (rise q))
          (∀ n, Eq (clockPrefixGap step charge l r n) ((f n).sub (g n))))))))))) :=
  let positive : ∀ side, Nat.lt Nat.zero (cyclePeriod p q side) := fun side =>
    Bool.rec (motive := fun side => Nat.lt Nat.zero (cyclePeriod p q side)) hp hq side
  let potential : Bool → Nat → Int := fun side => Bool.rec f g side
  have shift : ∀ {h : Nat → Int} {d : Nat}, PeriodicFrom h Nat.zero d →
      PeriodicFrom (fun n => (rise n.succ).sub (rise n)) Nat.zero d →
      ∀ n, Eq (cycleRise rise h (n.mod d)) (cycleRise rise h n) := fun {h d} hh hr =>
    PeriodicFrom.mod (f := cycleRise rise h) (fun n late => Eq.map₂ Int.add (hr n late)
      (Eq.map₂ Int.sub ((congrArg h (Nat.succ_add n d).symm).trans
        (hh n.succ (Nat.zero_le _))) (hh n late)))
  have steady : ∀ side n, Eq (cycleRise rise (potential side) (n.mod (cyclePeriod p q side)))
      (cycleRise rise (potential side) n) := fun side =>
    Bool.rec (motive := fun side => ∀ n, Eq
        (cycleRise rise (potential side) (n.mod (cyclePeriod p q side)))
        (cycleRise rise (potential side) n)) (shift hf riseP) (shift hg riseQ) side
  have onLeft : ∀ n, P (cycleRise rise f n) := left
  have onRight : ∀ n, P (cycleRise rise g n) := right
  have all : ∀ side n, P (cycleRise rise (potential side) n) := fun side =>
    Bool.rec (motive := fun side => ∀ n, P (cycleRise rise (potential side) n)) onLeft onRight side
  have back : ∀ {h : Nat → Int} {d : Nat}, PeriodicFrom h Nat.zero d →
      Eq ((h d).sub (h Nat.zero)) Int.zero := fun {h d} hh =>
    Int.sub_eq_zero.mpr ((congrArg h (Nat.zero_add d).symm).trans
      (hh Nat.zero (Nat.le_refl Nat.zero)))
  have value := prefix_cycle positive steady origin
  Exists.intro (cycleStep positive) (Exists.intro (cycleCharge rise potential)
    (Exists.intro (cycleAt positive Bool.false Nat.zero)
      (Exists.intro (cycleAt positive Bool.true Nat.zero)
        (And.intro (fun x => all x.fst x.snd.val)
          (And.intro (cycle_closes positive Bool.false)
            (And.intro (cycle_closes positive Bool.true)
              (And.intro ((value Bool.false p).trans
                  ((congrArg (rise p).add (back hf)).trans (Int.add_zero _)))
                (And.intro ((value Bool.true q).trans
                    ((congrArg (rise q).add (back hg)).trans (Int.add_zero _)))
                  (fun n => (Eq.map₂ Int.sub (value Bool.false n) ((value Bool.true n).trans
                      (congrArg (fun z : Int => (rise n).add ((g n).sub z)) start.symm))).trans
                    (gap_of_prefix (rise n) (f n) (g n) (f Nat.zero)))))))))))

/-! ### Pulses -/

/-- The given amount at the last place of every block of length `d` and zero elsewhere. -/
def pulse (amount : Int) (d n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero) (n.succ.mod d)

/-- The pulse at the last place of a block. -/
theorem pulse_hit (amount : Int) {d n : Nat} (h : Arithmetic.Dvd d n.succ) :
    Eq (pulse amount d n) amount :=
  congrArg (Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero))
    (Nat.dvd_iff_mod_eq_zero.mp h)

/-- The pulse elsewhere. -/
theorem pulse_miss (amount : Int) {d n : Nat} (h : Not (Arithmetic.Dvd d n.succ)) :
    Eq (pulse amount d n) Int.zero :=
  Nat.rec (motive := fun r => Not (Eq r Nat.zero) →
      Eq (Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero) r) Int.zero)
    (fun no => False.elim (no rfl)) (fun _ _ _ => rfl) (n.succ.mod d)
    (fun e => h (Nat.dvd_iff_mod_eq_zero.mpr e))

/-- A multiple of the block length is a period of the pulse. -/
theorem pulse_periodic (amount : Int) {d e : Nat} (h : Arithmetic.Dvd d e) :
    PeriodicFrom (pulse amount d) Nat.zero e :=
  fun n _ => h.elim (fun k hk =>
    congrArg (Nat.rec (motive := fun _ => Int) amount (fun _ _ => Int.zero))
      ((congrArg (fun m : Nat => m.mod d) ((Nat.succ_add n e).symm.trans
        (congrArg n.succ.add hk))).trans (Nat.add_mul_mod_self_left n.succ d k)))

/-- Divisibility can be decided. -/
theorem dvd_or_not (d n : Nat) : Or (Arithmetic.Dvd d n) (Not (Arithmetic.Dvd d n)) :=
  (@Decidable.em _ (Nat.decEq (n.mod d) Nat.zero)).elim
    (fun h => Or.inl (Nat.dvd_iff_mod_eq_zero.mpr h))
    (fun h => Or.inr (fun no => h (Nat.dvd_iff_mod_eq_zero.mp no)))

/-- Two disjoint finite cycles can first exceed a signed gap of two one step before
their joint return. The gap is four at that step and zero at the joint return. -/
theorem archiveClockTwoCycles_cutoff_sharp (p q : Nat) (pLong : Nat.lt Nat.one p)
    (qLong : Nat.lt Nat.one q) :
    Exists (fun step : TwoCycleStates p q → TwoCycleStates p q =>
      Exists (fun charge : TwoCycleStates p q → Int =>
      Exists (fun left : TwoCycleStates p q => Exists (fun right : TwoCycleStates p q =>
        let gap := clockPrefixGap step charge left right
        And (Eq (orbit step left p) left) (And (Eq (orbit step right q) right)
          (And (Eq (gap (lcm p q)) (Int.ofNat 0))
            (And (Eq (gap ((lcm p q).sub 1)) (Int.ofNat 4))
              (∀ n, Nat.lt n ((lcm p q).sub 1) →
                And ((Int.ofNat 0).le (gap n)) ((gap n).le (Int.ofNat 2)))))))))) :=
  have pPositive : Nat.lt Nat.zero p := Nat.lt_of_succ_lt pLong
  have qPositive : Nat.lt Nat.zero q := Nat.lt_of_succ_lt qLong
  have joint : Eq ((lcm p q).sub 1).succ (lcm p q) :=
    Nat.succ_pred_eq_of_pos (Arithmetic.lcm_pos pPositive qPositive)
  let f := pulse (Int.ofNat 2) p
  let g := pulse (Int.ofNat 2).neg q
  have first : ∀ {d : Nat} (a : Int), Nat.lt Nat.one d → Eq (pulse a d Nat.zero) Int.zero :=
    fun a h => pulse_miss a (fun no => Nat.lt_irrefl Nat.one
      (Nat.lt_of_lt_of_le h (Nat.le_of_dvd (Nat.succ_pos Nat.zero) no)))
  have still : ∀ d, PeriodicFrom (fun _ => Int.zero.sub Int.zero) Nat.zero d := fun _ _ _ => rfl
  have within : ∀ {x y a b : Int}, Eq x a → Eq y b →
      And ((Int.ofNat 0).le (a.sub b)) ((a.sub b).le (Int.ofNat 2)) →
      And ((Int.ofNat 0).le (x.sub y)) ((x.sub y).le (Int.ofNat 2)) := fun ex ey h =>
    Eq.subst (motive := fun z : Int => And ((Int.ofNat 0).le z) (z.le (Int.ofNat 2)))
      (Eq.map₂ Int.sub ex ey).symm h
  have low : And ((Int.ofNat 0).le (Int.ofNat 2)) ((Int.ofNat 2).le (Int.ofNat 2)) :=
    And.intro (Int.ofNat_le.mpr (Nat.zero_le 2)) (Int.le_refl _)
  (exists_two_cycles pPositive qPositive (rise := fun _ => Int.zero) (f := f) (g := g) rfl
    (still p) (still q) (pulse_periodic _ (Arithmetic.dvd_refl p))
    (pulse_periodic _ (Arithmetic.dvd_refl q)) ((first _ pLong).trans (first _ qLong).symm)
    (P := fun _ => True) (fun _ => True.intro) (fun _ => True.intro)).elim (fun step h =>
      h.elim (fun charge h => h.elim (fun l h => h.elim (fun r h =>
        have value := h.right.right.right.right.right
        have back : ∀ {d : Nat} (a : Int), Nat.lt Nat.one d → Arithmetic.Dvd d (lcm p q) →
            Eq (pulse a d (lcm p q)) Int.zero := fun a long h =>
          (congrArg (pulse a _) (Nat.zero_add (lcm p q)).symm).trans
            ((pulse_periodic a h Nat.zero (Nat.le_refl _)).trans (first a long))
        Exists.intro step (Exists.intro charge (Exists.intro l (Exists.intro r
          (And.intro h.right.left (And.intro h.right.right.left (And.intro
            ((value (lcm p q)).trans (Eq.map₂ Int.sub (back _ pLong (Arithmetic.dvd_lcm_left p q))
              (back _ qLong (Arithmetic.dvd_lcm_right p q))))
            (And.intro
              ((value ((lcm p q).sub 1)).trans (Eq.map₂ Int.sub
                (pulse_hit _ (Eq.subst (motive := Arithmetic.Dvd p) joint.symm
                  (Arithmetic.dvd_lcm_left p q)))
                (pulse_hit _ (Eq.subst (motive := Arithmetic.Dvd q) joint.symm
                  (Arithmetic.dvd_lcm_right p q)))))
              (fun n early => Eq.subst (motive := fun z : Int =>
                  And ((Int.ofNat 0).le z) (z.le (Int.ofNat 2))) (value n).symm
                ((dvd_or_not p n.succ).elim
                  (fun hitP => (dvd_or_not q n.succ).elim
                    (fun hitQ => False.elim (Arithmetic.lt_irrefl n
                      (Nat.lt_of_lt_of_le early (Nat.le_of_succ_le_succ
                        (Eq.subst (motive := fun m => Nat.le m n.succ) joint.symm
                          (Arithmetic.le_of_dvd_of_pos (Arithmetic.lcm_dvd hitP hitQ)
                            (Nat.succ_le_succ (Nat.zero_le n))))))))
                    (fun missQ => within (pulse_hit _ hitP) (pulse_miss _ missQ) low))
                  (fun missP => (dvd_or_not q n.succ).elim
                    (fun hitQ => within (pulse_miss _ missP) (pulse_hit _ hitQ) low)
                    (fun missQ => within (pulse_miss _ missP) (pulse_miss _ missQ)
                      (And.intro (Int.le_refl _)
                        (Int.ofNat_le.mpr (Nat.zero_le 2))))))))))))))))))

end Omega.Computability.ArchivePeriod
