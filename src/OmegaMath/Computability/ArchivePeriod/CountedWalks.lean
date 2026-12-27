/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.FixedRate
import all OmegaInit.Core
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Walks for a prescribed mean, split into the observed pairs and the steps between neighbouring
phases. Between the two phases of a tick the number of steps is a multiple of `gcd p q`, and the
weight is the cost of the observed pairs plus a fixed price for every block of `gcd p q` steps.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (PeriodicFrom)

/-- Observed pairs with their tolerances, and a free edge between the two initial phases. -/
def ObservationOnlyEdge (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (observed : Nat → Nat) (x y : Phase p q) (weight : Nat) : Prop :=
  Or (Exists (fun k => And (Nat.lt k ((p.add q).sub (Nat.gcd p q))) (And (Eq weight (observed k))
      (Or (And (Eq x (leftAt p q hp k)) (Eq y (rightAt p q hq k)))
        (And (Eq y (leftAt p q hp k)) (Eq x (rightAt p q hq k)))))))
  (Or (And (Eq x (leftAt p q hp Nat.zero)) (And (Eq y (rightAt p q hq Nat.zero))
      (Eq weight Nat.zero)))
    (And (Eq x (rightAt p q hq Nat.zero)) (And (Eq y (leftAt p q hp Nat.zero))
      (Eq weight Nat.zero))))

/-- Every phase leads to its predecessor. -/
def RingEdge (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (x y : Phase p q) : Prop :=
  Exists (fun k => Or (And (Eq x (leftAt p q hp k.succ)) (Eq y (leftAt p q hp k)))
    (And (Eq x (rightAt p q hq k.succ)) (Eq y (rightAt p q hq k))))

/-- A walk with the number of its steps and the total cost of its other edges. -/
inductive CountedWalk {V : Type} (paid : V → V → Nat → Prop) (step : V → V → Prop) (start : V) :
    Nat → Nat → V → Prop
  | nil : CountedWalk paid step start Nat.zero Nat.zero start
  | pay {steps cost : Nat} {x y : V} {weight : Nat} : CountedWalk paid step start steps cost x →
      paid x y weight → CountedWalk paid step start steps (cost.add weight) y
  | move {steps cost : Nat} {x y : V} : CountedWalk paid step start steps cost x →
      step x y → CountedWalk paid step start steps.succ cost y

/-- A walk without steps is a walk of the other edges. -/
theorem CountedWalk.without_steps {V : Type} {paid : V → V → Nat → Prop} {step : V → V → Prop}
    {start finish : V} {steps cost : Nat} (path : CountedWalk paid step start steps cost finish)
    (none : Eq steps Nat.zero) : WeightedWalk paid start cost finish :=
  CountedWalk.rec (motive := fun steps cost y _ => Eq steps Nat.zero →
      WeightedWalk paid start cost y) (fun _ => WeightedWalk.nil)
    (fun _ link ih none => (ih none).snoc link)
    (fun {steps _ _ _} _ _ _ none => False.elim (Nat.succ_ne_zero steps none)) path none

section Observations
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) (cap : Nat → Nat)

/-- Observations can be read in both directions. -/
theorem observationOnly_symm (x y : Phase p q) (w : Nat)
    (h : ObservationOnlyEdge p q hp hq cap x y w) : ObservationOnlyEdge p q hp hq cap y x w :=
  h.elim (fun h => h.elim (fun k h => Or.inl (Exists.intro k (And.intro h.left
      (And.intro h.right.left (h.right.right.elim Or.inr Or.inl))))))
    (fun h => Or.inr (h.elim
      (fun h => Or.inr (And.intro h.right.left (And.intro h.left h.right.right)))
      (fun h => Or.inl (And.intro h.right.left (And.intro h.left h.right.right)))))

/-- The two phases of any tick are connected by observations. -/
theorem observationOnly_connected (tick : Nat) : Exists (fun cost =>
    WeightedWalk (ObservationOnlyEdge p q hp hq cap) (rightAt p q hq tick) cost
      (leftAt p q hp tick)) :=
  (connected_of_window (observationOnly_symm hp hq cap) hp hq (l := leftAt p q hp)
    (r := rightAt p q hq) (leftAt_mod hp) (rightAt_mod hq) (fun k hk => Exists.intro (cap k)
      (Or.inl (Exists.intro k (And.intro hk (And.intro rfl (Or.inl (And.intro rfl rfl)))))))
    tick).elim
    (fun cost path => Exists.intro cost (path.reverse (observationOnly_symm hp hq cap)))

/-- A walk of observations is a walk for every mean. -/
theorem observationOnly_lift (leftSlack rightSlack : Nat → Nat) {x y : Phase p q} {n : Nat}
    (path : WeightedWalk (ObservationOnlyEdge p q hp hq cap) x n y) :
    WeightedWalk (RateLimitedEdge p q hp hq cap leftSlack rightSlack) x n y :=
  WeightedWalk.rec (motive := fun n y _ =>
      WeightedWalk (RateLimitedEdge p q hp hq cap leftSlack rightSlack) x n y) WeightedWalk.nil
    (fun _ link ih => ih.snoc (link.elim Or.inl
      (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h)))))) path

variable {cap}

/-- A sequence with both periods has equal values at the ends of an observation. -/
theorem ObservationOnlyEdge.value {x y : Phase p q} {w : Nat}
    (link : ObservationOnlyEdge p q hp hq cap x y w) {h : Nat → Nat}
    (l : PeriodicFrom h Nat.zero p) (r : PeriodicFrom h Nat.zero q) :
    Eq (phaseValue h h x) (phaseValue h h y) :=
  have pair : ∀ k, Eq (phaseValue h h (leftAt p q hp k)) (phaseValue h h (rightAt p q hq k)) :=
    fun k => (phaseValue_left hp h l k).trans (phaseValue_right hq h r k).symm
  let v := phaseValue (p := p) (q := q) h h
  link.elim
    (fun h => h.elim (fun k h => h.right.right.elim
      (fun e => (congrArg v e.left).trans ((pair k).trans (congrArg v e.right).symm))
      (fun e => (congrArg v e.right).trans ((pair k).symm.trans (congrArg v e.left).symm))))
    (fun h => h.elim
      (fun e => (congrArg v e.left).trans ((pair Nat.zero).trans (congrArg v e.right.left).symm))
      (fun e => (congrArg v e.left).trans
        ((pair Nat.zero).symm.trans (congrArg v e.right.left).symm)))

/-- The values of a sequence with both periods at the ends of a step. -/
theorem step_value {x y : Phase p q} {k : Nat}
    (ends : Or (And (Eq x (leftAt p q hp k.succ)) (Eq y (leftAt p q hp k)))
      (And (Eq x (rightAt p q hq k.succ)) (Eq y (rightAt p q hq k)))) {h : Nat → Nat}
    (l : PeriodicFrom h Nat.zero p) (r : PeriodicFrom h Nat.zero q) :
    And (Eq (phaseValue h h x) (h k.succ)) (Eq (phaseValue h h y) (h k)) :=
  ends.elim
    (fun e => And.intro ((congrArg (phaseValue h h) e.left).trans (phaseValue_left hp h l k.succ))
      ((congrArg (phaseValue h h) e.right).trans (phaseValue_left hp h l k)))
    (fun e => And.intro
      ((congrArg (phaseValue h h) e.left).trans (phaseValue_right hq h r k.succ))
      ((congrArg (phaseValue h h) e.right).trans (phaseValue_right hq h r k)))

private theorem count_periodic (g steps : Nat) :
    PeriodicFrom (fun k => (steps.add k).mod g) Nat.zero g := fun k _ =>
  (congrArg (fun n : Nat => n.mod g) (Nat.add_assoc steps k g).symm).trans
    (Nat.add_mod_right (steps.add k) g)

/-- Between the two phases of a tick the number of steps is a multiple of `gcd p q`. -/
theorem steps_multiple_of_gcd {tick steps cost : Nat}
    (path : CountedWalk (ObservationOnlyEdge p q hp hq cap) (RingEdge p q hp hq)
      (rightAt p q hq tick) steps cost (leftAt p q hp tick)) :
    Arithmetic.Dvd (Nat.gcd p q) steps :=
  let g := Nat.gcd p q
  let start := rightAt p q hq tick
  let turn := fun steps : Nat => phaseValue (p := p) (q := q)
    (fun k => (steps.add k).mod g) (fun k => (steps.add k).mod g)
  have left : ∀ steps : Nat, PeriodicFrom (fun k => (steps.add k).mod g) Nat.zero p := fun steps =>
    (count_periodic g steps).multiple (Nat.le_refl Nat.zero) (Nat.gcd_dvd_left p q)
  have right : ∀ steps : Nat, PeriodicFrom (fun k => (steps.add k).mod g) Nat.zero q :=
    fun steps => (count_periodic g steps).multiple (Nat.le_refl Nat.zero) (Nat.gcd_dvd_right p q)
  have kept : Eq (turn steps (leftAt p q hp tick)) (turn Nat.zero start) :=
    CountedWalk.rec (motive := fun steps _ y _ => Eq (turn steps y) (turn Nat.zero start)) rfl
      (fun {steps _ _ _ _} _ link ih => (link.value hp hq (left steps) (right steps)).symm.trans ih)
      (fun {steps _ _ _} _ link ih => link.elim (fun k ends =>
        (step_value hp hq ends (left steps.succ) (right steps.succ)).right.trans
          ((congrArg (fun n : Nat => n.mod g) (Nat.succ_add steps k)).trans
            ((step_value hp hq ends (left steps) (right steps)).left.symm.trans ih)))) path
  have around : Eq ((steps.add tick).mod g) (tick.mod g) :=
    (phaseValue_left hp _ (left steps) tick).symm.trans (kept.trans
      ((phaseValue_right hq _ (right Nat.zero) tick).trans
        (congrArg (fun m : Nat => m.mod g) (Nat.zero_add tick))))
  Nat.dvd_iff_mod_eq_zero.mpr
    ((congrArg (fun m : Nat => m.mod g) (Nat.add_sub_cancel steps tick).symm).trans
      (Nat.sub_mod_eq_zero_of_mod_eq around))

end Observations

/-! ### The weight of a counted walk -/

/-- The part of `k * t` that the whole part of the mean leaves over. -/
private def rest (d t k : Nat) : Nat := (k.mul t).mod d

private theorem rest_step {d e : Nat} (hd : Nat.lt Nat.zero d) (k : Nat) :
    Eq ((d.mul (fixedRateSlack d (d.add e) k)).add (rest d (d.add e) k.succ))
      (e.add (rest d (d.add e) k)) :=
  let t := d.add e
  let F := meanFloor d t
  let s := fixedRateSlack d t k
  have whole : ∀ k : Nat, Eq ((d.mul (F k)).add (rest d t k)) (k.mul t) := fun k =>
    Nat.div_add_mod (k.mul t) d
  have grow : Eq (F k.succ) ((F k).add s.succ) := (meanFloor_succ (b := Nat.zero) (t := t) hd
    (Eq.subst (motive := fun m => Nat.le m t) (Nat.one_mul d).symm (Nat.le_add_right d e)) k).left
  have split : Eq (d.mul (F k.succ)) (((d.mul (F k)).add d).add (d.mul s)) :=
    (congrArg d.mul grow).trans ((Nat.mul_add d (F k) s.succ).trans
      ((congrArg (d.mul (F k)).add (Nat.add_comm (d.mul s) d)).trans
        (Nat.add_assoc (d.mul (F k)) d (d.mul s)).symm))
  have below : Eq (k.succ.mul t) (((d.mul (F k)).add d).add (e.add (rest d t k))) :=
    (Nat.succ_mul k t).trans ((congrArg (fun m : Nat => m.add t) (whole k).symm).trans
      ((Nat.add_add_add_comm (d.mul (F k)) (rest d t k) d e).trans
        (congrArg ((d.mul (F k)).add d).add (Nat.add_comm (rest d t k) e))))
  Nat.add_left_cancel (n := (d.mul (F k)).add d) ((Nat.add_assoc _ _ _).symm.trans
    ((congrArg (fun m : Nat => m.add (rest d t k.succ)) split.symm).trans
      ((whole k.succ).trans below)))

private theorem rest_periodic (d t : Nat) : PeriodicFrom (rest d t) Nat.zero d := fun k _ =>
  (congrArg (fun n : Nat => n.mod d) (Nat.add_mul k d t)).trans
    (Nat.add_mul_mod_self_left (k.mul t) d t)

private theorem pay_account {m w s c r a : Nat} {d : Nat}
    (h : Eq ((d.mul m).add s) (((d.mul c).add a).add r)) :
    Eq ((d.mul (m.add w)).add s) (((d.mul (c.add w)).add a).add r) :=
  have shift : ∀ m s : Nat, Eq ((d.mul (m.add w)).add s) (((d.mul m).add s).add (d.mul w)) :=
    fun m s => (congrArg (fun n : Nat => n.add s) (Nat.mul_add d m w)).trans
      (Nat.add_right_comm (d.mul m) (d.mul w) s)
  (shift m s).trans ((congrArg (fun n : Nat => n.add (d.mul w)) (h.trans
    (Nat.add_assoc (d.mul c) a r))).trans
      ((shift c (a.add r)).symm.trans (Nat.add_assoc (d.mul (c.add w)) a r).symm))

private theorem move_account {m w s c r r' e k : Nat} {d : Nat}
    (h : Eq ((d.mul m).add s) (((d.mul c).add (k.mul e)).add r))
    (g : Eq ((d.mul w).add r) (e.add r')) :
    Eq ((d.mul (m.add w)).add s) (((d.mul c).add (k.succ.mul e)).add r') :=
  let A := (d.mul c).add (k.mul e)
  (congrArg (fun n : Nat => n.add s) (Nat.mul_add d m w)).trans
    ((Nat.add_right_comm (d.mul m) (d.mul w) s).trans
      ((congrArg (fun n : Nat => n.add (d.mul w)) h).trans
        ((Nat.add_assoc A r (d.mul w)).trans
          ((congrArg A.add ((Nat.add_comm r (d.mul w)).trans g)).trans
            ((Nat.add_assoc A e r').symm.trans (congrArg (fun n : Nat => n.add r')
              ((Nat.add_assoc (d.mul c) (k.mul e) e).trans
                (congrArg (d.mul c).add (Nat.succ_mul k e).symm))))))))

section Weight
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) {d : Nat}
  (hd : Nat.lt Nat.zero d) (pDiv : Arithmetic.Dvd d p) (qDiv : Arithmetic.Dvd d q)
  (observed : Nat → Nat) (extra tick : Nat)

/-- The account of a walk: its weight against its steps, its costs and the parts left over. -/
private def Account (p q : Nat) (hq : Nat.lt Nat.zero q) (d extra tick n steps cost : Nat)
    (y : Phase p q) : Prop :=
  let left := phaseValue (p := p) (q := q) (rest d (d.add extra)) (rest d (d.add extra))
  Eq ((d.mul n).add (left (rightAt p q hq tick)))
    (((d.mul cost).add (steps.mul extra)).add (left y))

private theorem account_start : Account p q hq d extra tick Nat.zero Nat.zero Nat.zero
    (rightAt p q hq tick) :=
  congrArg (fun m : Nat => m.add _) (congrArg (d.mul Nat.zero).add (Nat.zero_mul extra)).symm

include pDiv qDiv

private theorem account_pay {n steps cost w : Nat} {x y : Phase p q}
    (link : ObservationOnlyEdge p q hp hq observed x y w)
    (h : Account p q hq d extra tick n steps cost x) :
    Account p q hq d extra tick (n.add w) steps (cost.add w) y :=
  have period := rest_periodic d (d.add extra)
  pay_account (Eq.subst (motive := fun m : Nat => Eq _ (((d.mul cost).add (steps.mul extra)).add m))
    (link.value hp hq (period.multiple (Nat.le_refl Nat.zero) pDiv)
      (period.multiple (Nat.le_refl Nat.zero) qDiv)) h)

include hd

private theorem account_move {n steps cost k : Nat} {x y : Phase p q}
    (ends : Or (And (Eq x (leftAt p q hp k.succ)) (Eq y (leftAt p q hp k)))
      (And (Eq x (rightAt p q hq k.succ)) (Eq y (rightAt p q hq k))))
    (h : Account p q hq d extra tick n steps cost x) :
    Account p q hq d extra tick (n.add (fixedRateSlack d (d.add extra) k)) steps.succ cost y :=
  have period := rest_periodic d (d.add extra)
  have value := step_value hp hq ends (period.multiple (Nat.le_refl Nat.zero) pDiv)
    (period.multiple (Nat.le_refl Nat.zero) qDiv)
  move_account h (Eq.mpr (Eq.map₂ (fun r r' : Nat => Eq
    ((d.mul (fixedRateSlack d (d.add extra) k)).add r) (extra.add r')) value.left value.right)
      (rest_step hd k))

private theorem to_counted {n : Nat} {y : Phase p q}
    (path : WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
      (fixedRateSlack d (d.add extra))) (rightAt p q hq tick) n y) :
    Exists (fun steps => Exists (fun cost =>
      And (CountedWalk (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq)
        (rightAt p q hq tick) steps cost y) (Account p q hq d extra tick n steps cost y))) :=
  let slack := fixedRateSlack d (d.add extra)
  let Goal := fun (n : Nat) (y : Phase p q) => Exists (fun steps => Exists (fun cost =>
    And (CountedWalk (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq)
      (rightAt p q hq tick) steps cost y) (Account p q hq d extra tick n steps cost y)))
  WeightedWalk.rec (motive := fun n y _ => Goal n y)
    (Exists.intro Nat.zero (Exists.intro Nat.zero (And.intro CountedWalk.nil
      (account_start hq extra tick))))
    (fun {n x y w} _ link ih => ih.elim (fun steps ih => ih.elim (fun cost ih =>
      have paid : ObservationOnlyEdge p q hp hq observed x y w → Goal (n.add w) y := fun link =>
        Exists.intro steps (Exists.intro (cost.add w) (And.intro (ih.left.pay link)
          (account_pay hp hq pDiv qDiv observed extra tick link ih.right)))
      have moved : ∀ (k : Nat), Eq w (slack k) → Or (And (Eq x (leftAt p q hp k.succ))
          (Eq y (leftAt p q hp k))) (And (Eq x (rightAt p q hq k.succ)) (Eq y (rightAt p q hq k))) →
          Goal (n.add w) y := fun k hw ends =>
        Exists.intro steps.succ (Exists.intro cost (And.intro
          (ih.left.move (Exists.intro k ends))
          (Eq.subst (motive := fun w : Nat => Account p q hq d extra tick (n.add w) steps.succ
              cost y) hw.symm
            (account_move hp hq hd pDiv qDiv extra tick ends ih.right))))
      link.elim (fun h => paid (Or.inl h))
        (fun h => h.elim (fun h => paid (Or.inr (Or.inl h)))
          (fun h => h.elim (fun h => paid (Or.inr (Or.inr h)))
            (fun h => h.elim
              (fun h => h.elim (fun k h => moved k h.right.right.right
                (Or.inl (And.intro h.right.left h.right.right.left))))
              (fun h => h.elim (fun k h => moved k h.right.right.right
                (Or.inr (And.intro h.right.left h.right.right.left)))))))))) path

private theorem of_counted {steps cost : Nat} {y : Phase p q}
    (path : CountedWalk (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq)
      (rightAt p q hq tick) steps cost y) :
    Exists (fun n => And (WeightedWalk (RateLimitedEdge p q hp hq observed
        (fixedRateSlack d (d.add extra)) (fixedRateSlack d (d.add extra)))
      (rightAt p q hq tick) n y) (Account p q hq d extra tick n steps cost y)) :=
  let slack := fixedRateSlack d (d.add extra)
  let edge := RateLimitedEdge p q hp hq observed slack slack
  CountedWalk.rec (motive := fun steps cost y _ => Exists (fun n =>
      And (WeightedWalk edge (rightAt p q hq tick) n y)
        (Account p q hq d extra tick n steps cost y)))
    (Exists.intro Nat.zero (And.intro WeightedWalk.nil
      (account_start hq extra tick)))
    (fun {_ _ _ _ w} _ link ih => ih.elim (fun n ih => Exists.intro (n.add w) (And.intro
      (ih.left.snoc (link.elim Or.inl
        (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h))))))
      (account_pay hp hq pDiv qDiv observed extra tick link ih.right))))
    (fun _ link ih => ih.elim (fun n ih => link.elim (fun k ends =>
      Exists.intro (n.add (slack k)) (And.intro
        (ih.left.snoc (ends.elim
          (fun e => Eq.mpr (Eq.map₂ (fun x y => edge x y (slack k)) e.left e.right)
            (edge_left hp hq observed slack slack (fixedRateSlack_periodic hd pDiv) k))
          (fun e => Eq.mpr (Eq.map₂ (fun x y => edge x y (slack k)) e.left e.right)
            (edge_right hp hq observed slack slack (fixedRateSlack_periodic hd qDiv) k))))
        (account_move hp hq hd pDiv qDiv extra tick ends ih.right))))) path

/-- **The weights of all walks.** Let `d` divide both periods. A weight occurs for a walk from the
right to the left phase of a tick at the mean `(d + extra) / d` exactly when it is the cost of the
observations of a walk with `gcd p q * rounds` steps plus `(gcd p q / d) * rounds * extra`. -/
theorem fixed_rate_walk_iff_counted (n : Nat) :
    Iff (WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
        (fixedRateSlack d (d.add extra))) (rightAt p q hq tick) n (leftAt p q hp tick))
      (Exists (fun rounds => Exists (fun cost =>
        And (CountedWalk (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq)
            (rightAt p q hq tick) ((Nat.gcd p q).mul rounds) cost (leftAt p q hp tick))
          (Eq n (cost.add ((((Nat.gcd p q).div d).mul rounds).mul extra)))))) :=
  let g := Nat.gcd p q
  have period := rest_periodic d (d.add extra)
  have same := (phaseValue_left (q := q) hp (rest d (d.add extra))
    (period.multiple (Nat.le_refl Nat.zero) pDiv) tick).trans
      (phaseValue_right (p := p) hq (rest d (d.add extra))
        (period.multiple (Nat.le_refl Nat.zero) qDiv) tick).symm
  have gd : Eq g (d.mul (g.div d)) := ((Nat.mul_comm d (g.div d)).trans
    (Nat.div_mul_cancel (Nat.dvd_gcd pDiv qDiv))).symm
  have value : ∀ {n rounds cost : Nat},
      Account p q hq d extra tick n (g.mul rounds) cost (leftAt p q hp tick) →
      Eq n (cost.add (((g.div d).mul rounds).mul extra)) := fun {n rounds cost} h =>
    have paid : Eq (d.mul n) ((d.mul cost).add ((g.mul rounds).mul extra)) :=
      Nat.add_right_cancel (h.trans (congrArg (Nat.add _) same))
    have blocks : Eq ((g.mul rounds).mul extra) (d.mul (((g.div d).mul rounds).mul extra)) :=
      (congrArg (fun m : Nat => (m.mul rounds).mul extra) gd).trans
        ((congrArg (fun m : Nat => m.mul extra) (Nat.mul_assoc d (g.div d) rounds)).trans
          (Nat.mul_assoc d ((g.div d).mul rounds) extra))
    Nat.eq_of_mul_eq_mul_left hd (paid.trans ((congrArg (d.mul cost).add blocks).trans
      (Nat.mul_add d cost (((g.div d).mul rounds).mul extra)).symm))
  Iff.intro
    (fun path => (to_counted hp hq hd pDiv qDiv observed extra tick path).elim (fun _ h =>
      h.elim (fun cost h => (steps_multiple_of_gcd hp hq h.left).elim (fun rounds hr =>
        have moved := Eq.subst (motive := fun steps => And (CountedWalk _ _ _ steps cost _)
          (Account p q hq d extra tick n steps cost (leftAt p q hp tick))) hr h
        Exists.intro rounds (Exists.intro cost (And.intro moved.left (value moved.right)))))))
    (fun h => h.elim (fun _ h => h.elim (fun _ h =>
      (of_counted hp hq hd pDiv qDiv observed extra tick h.left).elim (fun _ found =>
        Eq.subst (motive := fun n => WeightedWalk _ _ n _)
          ((value found.right).trans h.right.symm) found.left))))

/-- If the observations alone cost at least `bound`, every walk weighs at least `bound` or the
price of one block of `gcd p q` steps. -/
theorem fixed_rate_walk_lower {bound n : Nat}
    (least : ∀ cost, WeightedWalk (ObservationOnlyEdge p q hp hq observed) (rightAt p q hq tick)
      cost (leftAt p q hp tick) → Nat.le bound cost)
    (path : WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
      (fixedRateSlack d (d.add extra))) (rightAt p q hq tick) n (leftAt p q hp tick)) :
    Or (Nat.le bound n) (Nat.le (((Nat.gcd p q).div d).mul extra) n) :=
  let price := fun rounds : Nat => (((Nat.gcd p q).div d).mul rounds).mul extra
  ((fixed_rate_walk_iff_counted hp hq hd pDiv qDiv observed extra tick n).mp path).elim
    (fun rounds h => h.elim (fun cost h => (Nat.eq_zero_or_pos rounds).elim
      (fun none => Or.inl (Nat.le_trans
        (least cost (h.left.without_steps (congrArg (Nat.gcd p q).mul none)))
        (Eq.subst (motive := Nat.le cost) h.right.symm (Nat.le_add_right cost (price rounds)))))
      (fun some => Or.inr (Nat.le_trans
        (Nat.mul_le_mul_right extra (Nat.le_mul_of_pos_right ((Nat.gcd p q).div d) some))
        (Eq.subst (motive := Nat.le (price rounds)) h.right.symm
          (Nat.le_add_left (price rounds) cost))))))

end Weight

end Omega.Computability.ArchivePeriod
