/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.CountedWalks
import OmegaMath.Arithmetic.MultiplesApart
import all OmegaInit.Core
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The mean at which the observations alone determine the gap, for every bound of the observations.
The observed pairs that contain one marked phase are charged, so the bound of the observations is
the price of this phase. At a suitable tick exactly `gcd p q` steps between neighbouring phases
lead from the right to the left phase, and no walk with such steps uses fewer of them.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega

/-! ### A marked vertex -/

/-- The distance of two natural numbers. -/
def natGap (a b : Nat) : Nat := ((Int.ofNat a).sub (Int.ofNat b)).natAbs

private theorem natGap_symm (a b : Nat) : Eq (natGap a b) (natGap b a) :=
  (Int.natAbs_neg _).symm.trans (congrArg Int.natAbs (Int.neg_sub _ _))

private theorem natGap_self (a : Nat) : Eq (natGap a a) Nat.zero :=
  congrArg Int.natAbs (Int.sub_self (Int.ofNat a))

private theorem natGap_zero (a : Nat) : Eq (natGap a Nat.zero) a :=
  (congrArg Int.natAbs (Int.sub_zero (Int.ofNat a))).trans (Int.natAbs_ofNat' a)

private theorem le_add_natGap (a b : Nat) : Nat.le b (a.add (natGap a b)) :=
  Int.ofNat_le.mp (natAbs_sub_le_iff.mp (Nat.le_refl (natGap a b))).right

section Marked
variable {V : Type} (same : ∀ a b : V, Decidable (Eq a b)) (marker : V) (price : Nat)

/-- The given price at the marked vertex and zero at all others. -/
def markedLabel (v : V) : Nat := @ite Nat (Eq v marker) (same v marker) price Nat.zero

private theorem markedLabel_self : Eq (markedLabel same marker price marker) price :=
  ite_eq_left rfl

private theorem markedLabel_other {v : V} (h : Not (Eq v marker)) :
    Eq (markedLabel same marker price v) Nat.zero := ite_eq_right h

variable {same marker price} {edge : V → V → Nat → Prop} {rate : Nat}
  (symm : ∀ x y w, edge x y w → edge y x w)
  (cost : ∀ x y w, edge x y w → Eq w (rate.mul
    (natGap (markedLabel same marker price x) (markedLabel same marker price y))))

include cost in
/-- A walk to the marked vertex pays its price. -/
private theorem price_le_to {other : V} (off : Not (Eq other marker)) {n : Nat}
    (path : WeightedWalk edge other n marker) : Nat.le (rate.mul price) n :=
  let label := markedLabel same marker price
  have bound := path.label_le (value := fun v => Int.ofNat (rate.mul (label v)))
    (fun x y w link => Int.ofNat_le.mpr (Eq.subst
      (motive := fun w : Nat => Nat.le (rate.mul (label y)) ((rate.mul (label x)).add w))
      (cost x y w link).symm (Eq.subst (motive := Nat.le (rate.mul (label y)))
        (Nat.mul_add rate (label x) (natGap (label x) (label y)))
        (Nat.mul_le_mul_left rate (le_add_natGap (label x) (label y))))))
  have start : Eq ((rate.mul (label other)).add n) n :=
    (congrArg (fun m : Nat => (rate.mul m).add n)
      (markedLabel_other same marker price off)).trans (Nat.zero_add n)
  Eq.mp (Eq.map₂ Nat.le (congrArg rate.mul (markedLabel_self same marker price)) start)
    (Int.ofNat_le.mp bound)

include symm cost in
/-- A walk between the marked vertex and another one pays the price. -/
private theorem price_le {x y : V} (ends : Or (And (Eq y marker) (Not (Eq x marker)))
    (And (Eq x marker) (Not (Eq y marker)))) {n : Nat} (path : WeightedWalk edge x n y) :
    Nat.le (rate.mul price) n :=
  ends.elim
    (fun h => price_le_to cost h.right
      (Eq.subst (motive := WeightedWalk edge x n) h.left path))
    (fun h => price_le_to cost h.right
      (Eq.subst (motive := WeightedWalk edge y n) h.left (path.reverse symm)))

include cost in
/-- A vertex that can be reached from the marked one can be reached for the price. -/
private theorem price_from {n : Nat} {y : V} (path : WeightedWalk edge marker n y) :
    Or (Eq y marker) (WeightedWalk edge marker (rate.mul price) y) :=
  WeightedWalk.rec
    (motive := fun _ y _ => Or (Eq y marker) (WeightedWalk edge marker (rate.mul price) y))
    (Or.inl rfl)
    (fun {_ x y w} _ link ih => (@Decidable.em _ (same y marker)).elim Or.inl (fun offY =>
      have atY := markedLabel_other same marker price offY
      Or.inr ((@Decidable.em _ (same x marker)).elim
        (fun onX =>
          have pays : Eq w (rate.mul price) := (cost x y w link).trans (congrArg rate.mul
            ((Eq.map₂ natGap ((congrArg (markedLabel same marker price) onX).trans
              (markedLabel_self same marker price)) atY).trans (natGap_zero price)))
          Eq.mp (Eq.map₂ (fun a w => WeightedWalk edge a w y) onX pays)
            (WeightedWalk.single link))
        (fun offX =>
          have free : Eq w Nat.zero := (cost x y w link).trans (congrArg rate.mul
            ((Eq.map₂ natGap (markedLabel_other same marker price offX) atY).trans
              (natGap_self Nat.zero)))
          ih.elim (fun onX => False.elim (offX onX)) (fun walk =>
            Eq.subst (motive := fun w : Nat => WeightedWalk edge marker ((rate.mul price).add w) y)
              free (walk.snoc link)))))) path

include symm cost in
/-- Connected vertices, one of them marked, are joined by a walk that costs the price. -/
private theorem price_walk {x y : V} (ends : Or (And (Eq y marker) (Not (Eq x marker)))
    (And (Eq x marker) (Not (Eq y marker)))) {n : Nat} (path : WeightedWalk edge x n y) :
    WeightedWalk edge x (rate.mul price) y :=
  ends.elim
    (fun h => (price_from cost (Eq.subst (motive := fun v => WeightedWalk edge v n x) h.left
      (path.reverse symm))).elim (fun no => False.elim (h.right no))
      (fun walk => Eq.subst (motive := WeightedWalk edge x (rate.mul price)) h.left.symm
        (walk.reverse symm)))
    (fun h => (price_from cost (Eq.subst (motive := fun v => WeightedWalk edge v n y) h.left
      path)).elim (fun no => False.elim (h.right no))
      (fun walk => Eq.subst (motive := fun v => WeightedWalk edge v (rate.mul price) y)
        h.left.symm walk))

end Marked

/-! ### A tick with one block of steps -/

private theorem steps_down {V : Type} {paid : V → V → Nat → Prop} {step : V → V → Prop}
    {phase : Nat → V} (down : ∀ k, step (phase k.succ) (phase k)) {start : V} (n : Nat) :
    ∀ {steps cost}, CountedWalk paid step start steps cost (phase n) →
      CountedWalk paid step start (steps.add n) cost (phase Nat.zero) :=
  Nat.rec (motive := fun n => ∀ {steps cost}, CountedWalk paid step start steps cost (phase n) →
      CountedWalk paid step start (steps.add n) cost (phase Nat.zero)) (fun path => path)
    (fun k ih {steps cost} path => Eq.subst
      (motive := fun m => CountedWalk paid step start m cost (phase Nat.zero))
      (Nat.succ_add steps k) (ih (path.move (down k)))) n

section Tick
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)

/-- The steps down the right cycle, and the free edge between the initial phases. -/
private theorem down_right (observed : Nat → Nat) (r : Nat) :
    CountedWalk (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq) (rightAt p q hq r)
      r Nat.zero (leftAt p q hp Nat.zero) :=
  Eq.subst (motive := fun m => CountedWalk (ObservationOnlyEdge p q hp hq observed)
      (RingEdge p q hp hq) (rightAt p q hq r) m Nat.zero (leftAt p q hp Nat.zero)) (Nat.zero_add r)
    ((steps_down (phase := rightAt p q hq)
      (fun k => Exists.intro k (Or.inr (And.intro rfl rfl))) r CountedWalk.nil).pay
        (weight := Nat.zero)
        (Or.inr (Or.inr (And.intro rfl (And.intro rfl rfl)))))

/-- Except for two periods of length one, some tick is not a multiple of both periods and has a
free walk from the right to the left phase with exactly `gcd p q` steps. -/
private theorem exists_short_tick (nontrivial : Nat.lt 2 (p.add q)) : Exists (fun tick : Nat =>
    And (Or (Not (Eq (tick.mod p) Nat.zero)) (Not (Eq (tick.mod q) Nat.zero)))
      (∀ observed : Nat → Nat, CountedWalk (ObservationOnlyEdge p q hp hq observed)
        (RingEdge p q hp hq) (rightAt p q hq tick) (Nat.gcd p q) Nat.zero (leftAt p q hp tick))) :=
  (Nat.lt_or_ge 1 p).elim
    (fun long => (Arithmetic.exists_multiples_gcd_apart hp hq).elim (fun a h => h.elim (fun b h =>
      (Nat.exists_eq_add_one.mpr (Nat.gcd_pos_of_pos_left q hp)).elim (fun r hr =>
        let tick := (q.mul b).add r
        have next : Eq (p.mul a) tick.succ := h.trans (congrArg (q.mul b).add hr)
        have right : Eq (rightAt p q hq r) (rightAt p q hq tick) :=
          rightAt_congr hq ((Nat.add_mul_mod_self_left r q b).symm.trans
            (congrArg (fun n : Nat => n.mod q) (Nat.add_comm r (q.mul b))))
        have around : Eq (leftAt p q hp Nat.zero) (leftAt p q hp tick.succ) :=
          leftAt_congr hp ((Nat.zero_mod p).trans ((Nat.mul_mod_right p a).symm.trans
            (congrArg (fun n : Nat => n.mod p) next)))
        Exists.intro tick (And.intro
          (Or.inl (fun zero =>
            have divides : Arithmetic.Dvd p tick := Nat.dvd_iff_mod_eq_zero.mpr zero
            have one : Arithmetic.Dvd p 1 := (Nat.dvd_add_right divides).mp
              (Exists.intro a next.symm)
            Nat.lt_irrefl 1 (Eq.subst (motive := Nat.lt 1) (Nat.dvd_one.mp one) long)))
          (fun observed => Eq.mpr (Eq.map₂ (fun v n => CountedWalk
              (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq) v n Nat.zero
              (leftAt p q hp tick)) right.symm hr)
            ((down_right hp hq observed r).move
              (Exists.intro tick (Or.inl (And.intro around rfl))))))))))
    (fun short =>
      have one : Eq p 1 := Nat.le_antisymm short hp
      have rest : Nat.lt 1 q := Nat.lt_of_add_lt_add_left (n := 1)
        (Eq.subst (motive := fun n : Nat => Nat.lt 2 (n.add q)) one nontrivial)
      have single : Eq (leftAt p q hp Nat.zero) (leftAt p q hp 1) :=
        leftAt_congr hp (Eq.subst (motive := fun n => Eq (Nat.zero.mod n) (Nat.mod 1 n)) one.symm
          ((Nat.mod_one Nat.zero).trans (Nat.mod_one 1).symm))
      have block : Eq 1 (Nat.gcd p q) :=
        Eq.subst (motive := fun n => Eq 1 (Nat.gcd n q)) one.symm (Nat.gcd_one_left q).symm
      Exists.intro 1 (And.intro
        (Or.inr (fun zero => Nat.zero_ne_one (zero.symm.trans (Nat.mod_eq_of_lt rest))))
        (fun observed => Eq.mp (Eq.map₂ (fun n v => CountedWalk
            (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq) (rightAt p q hq 1) n
            Nat.zero v) block single) (down_right hp hq observed 1))))

end Tick

/-! ### The sharp threshold -/

private theorem left_not_right {p q : Nat} (i : Fin p) (j : Fin q) :
    Not (Eq (Sum.inl i : Phase p q) (Sum.inr j)) := fun h =>
  Eq.mp (congrArg (Sum.rec (motive := fun _ => Prop) (fun _ => True) (fun _ => False)) h)
    True.intro

/-- **The sharp threshold for every bound.** Except for two periods of length one, every bound of
the observations occurs at some tick where the mean `(d + extra) / d` saturates it exactly when
`bound ≤ (gcd p q / d) * extra`. -/
theorem rationalGap_gcd_saturation_sharp (p q : Nat) (hp : Nat.lt Nat.zero p)
    (hq : Nat.lt Nat.zero q) (nontrivial : Nat.lt 2 (p.add q)) (d : Nat)
    (hd : Nat.lt Nat.zero d) (pd : Arithmetic.Dvd d p) (qd : Arithmetic.Dvd d q) (bound : Nat) :
    Exists (fun obs : Nat → Nat => Exists (fun tick : Nat =>
      let start := rightAt p q hq tick
      let finish := leftAt p q hp tick
      let observed := ObservationOnlyEdge p q hp hq (fun k => d.mul (obs k))
      And (WeightedWalk observed start (d.mul bound) finish)
        (And (∀ w, WeightedWalk observed start w finish → Nat.le (d.mul bound) w)
          (∀ extra : Nat, let slack := fixedRateSlack d (d.add extra)
            let edge := RateLimitedEdge p q hp hq obs slack slack
            Iff (And (WeightedWalk edge start bound finish)
                (∀ w, WeightedWalk edge start w finish → Nat.le bound w))
              (Nat.le bound (((Nat.gcd p q).div d).mul extra)))))) :=
  let g := Nat.gcd p q
  (exists_short_tick hp hq nontrivial).elim (fun tick short =>
    let l := leftAt p q hp
    let r := rightAt p q hq
    let start := r tick
    let finish := l tick
    have marked : Exists (fun marker : Phase p q =>
        And (And (Not (Eq (l Nat.zero) marker)) (Not (Eq (r Nat.zero) marker)))
          (Or (And (Eq finish marker) (Not (Eq start marker)))
            (And (Eq start marker) (Not (Eq finish marker))))) :=
      short.left.elim
        (fun away => Exists.intro finish (And.intro (And.intro
            (fun no => away (Eq.subst (motive := fun n => Eq n Nat.zero)
              (congrArg (phaseValue (fun n => n) (fun n => n)) no) (Nat.zero_mod p)))
            (fun no => left_not_right _ _ no.symm))
          (Or.inl (And.intro rfl (fun no => left_not_right _ _ no.symm)))))
        (fun away => Exists.intro start (And.intro (And.intro
            (fun no => left_not_right _ _ no)
            (fun no => away (Eq.subst (motive := fun n => Eq n Nat.zero)
              (congrArg (phaseValue (fun n => n) (fun n => n)) no) (Nat.zero_mod q))))
          (Or.inr (And.intro rfl (fun no => left_not_right _ _ no)))))
    marked.elim (fun marker h =>
      let label := markedLabel samePhase marker bound
      let obs := fun k => natGap (label (l k)) (label (r k))
      have zeroL : Eq (label (l Nat.zero)) Nat.zero :=
        markedLabel_other samePhase marker bound h.left.left
      have zeroR : Eq (label (r Nat.zero)) Nat.zero :=
        markedLabel_other samePhase marker bound h.left.right
      have cost : ∀ (c : Nat) (x y : Phase p q) (w : Nat),
          ObservationOnlyEdge p q hp hq (fun k => c.mul (obs k)) x y w →
          Eq w (c.mul (natGap (label x) (label y))) := fun c x y w link =>
          have at0 : ∀ {a b}, Eq x a → Eq y b → Eq (label a) Nat.zero → Eq (label b) Nat.zero →
              Eq w Nat.zero → Eq w (c.mul (natGap (label x) (label y))) := fun ex ey ha hb hw =>
            hw.trans ((congrArg c.mul (natGap_self Nat.zero)).symm.trans
              (congrArg c.mul (Eq.map₂ natGap ((congrArg label ex).trans ha)
                ((congrArg label ey).trans hb)).symm))
          link.elim
            (fun link => link.elim (fun _ link => link.right.left.trans (congrArg c.mul
              (link.right.right.elim
                (fun e => (Eq.map₂ natGap (congrArg label e.left) (congrArg label e.right)).symm)
                (fun e => (natGap_symm _ _).trans
                  (Eq.map₂ natGap (congrArg label e.right) (congrArg label e.left)).symm)))))
            (fun link => link.elim
              (fun e => at0 e.left e.right.left zeroL zeroR e.right.right)
              (fun e => at0 e.left e.right.left zeroR zeroL e.right.right))
      have unit : ∀ x y w, ObservationOnlyEdge p q hp hq obs x y w →
          Eq w ((1 : Nat).mul (natGap (label x) (label y))) := fun x y w link =>
        cost 1 x y w (link.elim (fun h => Or.inl (h.elim (fun k h => Exists.intro k (And.intro
          h.left (And.intro (h.right.left.trans (Nat.one_mul (obs k)).symm) h.right.right)))))
          Or.inr)
      have single := Nat.one_mul bound
      Exists.intro obs (Exists.intro tick (And.intro
        ((observationOnly_connected hp hq _ tick).elim (fun _ path =>
          price_walk (observationOnly_symm hp hq _) (cost d) h.right path))
        (And.intro (fun _ path => price_le (observationOnly_symm hp hq _) (cost d) h.right path)
          (fun extra =>
            have weights := fixed_rate_walk_iff_counted hp hq hd pd qd obs extra tick
            have least : ∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq obs) start n finish →
                Nat.le bound n := fun n path => Eq.subst (motive := fun m => Nat.le m n) single
              (price_le (observationOnly_symm hp hq obs) unit h.right path)
            Iff.intro
              (fun saturated => saturated.right _ ((weights _).mpr (Exists.intro 1
                (Exists.intro Nat.zero (And.intro
                  (Eq.subst (motive := fun n => CountedWalk _ _ _ n Nat.zero finish)
                    (Nat.mul_one g).symm (short.right obs))
                  ((congrArg (fun n : Nat => n.mul extra) (Nat.mul_one (g.div d)).symm).trans
                    (Nat.zero_add _).symm))))))
              (fun enough => And.intro
                ((observationOnly_connected hp hq obs tick).elim (fun _ path =>
                  observationOnly_lift hp hq obs _ _
                    (Eq.subst (motive := fun w => WeightedWalk _ start w finish) single
                      (price_walk (observationOnly_symm hp hq obs) unit h.right path))))
                (fun _ path => (fixed_rate_walk_lower hp hq hd pd qd obs extra tick least
                  path).elim (fun h => h) (Nat.le_trans enough)))))))))

end Omega.Computability.ArchivePeriod
