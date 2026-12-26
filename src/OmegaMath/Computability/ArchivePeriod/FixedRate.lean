/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.ObservedPhases
public import OmegaMath.Computability.ArchivePeriod.TwoCycles
public import OmegaMath.Data.ImprovingEdge
public import OmegaInit.Data.Nat.Div.Basic
import OmegaMath.Arithmetic.LinearCertificate
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Two clocks with positive integer charges and the same prescribed mean charge. A clock cannot fall
behind its mean by more than the minimal charge allows, so neighbouring phases are joined by
directed edges. Together with the observed tolerances the least weight of a directed walk is the
exact signed gap at any later tick.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (PeriodicFrom)
open Omega.ImprovingEdge (Improvable improve_family or_both)
open Omega.Arithmetic.Linear
open Omega.FiniteOrbit (orbit orbit_add)
open Omega.Geometry.BargmannGram.Polynomial (Expr)

/-! ### The mean charge -/

/-- The whole part of `k` steps with the mean charge `t / d`. -/
def meanFloor (d t k : Nat) : Nat := (k.mul t).div d

/-- How far a clock with positive charges can fall behind its mean at the given step. -/
def fixedRateSlack (d t k : Nat) : Nat :=
  (((Int.ofNat (meanFloor d t k.succ)).sub (Int.ofNat (meanFloor d t k))).sub Int.one).toNat

section Certificates
set_option allowUnsafeReducibility true
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat

private theorem slack_of_step (a s : Nat) : Eq
    (((Int.ofNat ((a.add 1).add s)).sub (Int.ofNat a)).sub Int.one) (Int.ofNat s) :=
  let x := Expr.var
  eq_of_normal (values2 (Int.ofNat a) (Int.ofNat s))
    (((((x 0).add (Expr.const Int.one)).add (x 1)).sub (x 0)).sub (Expr.const Int.one)) (x 1) rfl

private theorem cancel_common (a b c : Int) : Eq ((a.add c).sub (b.add c)) (a.sub b) :=
  let x := Expr.var
  eq_of_normal (values3 a b c) (((x 0).add (x 2)).sub ((x 1).add (x 2))) ((x 0).sub (x 1)) rfl

private theorem total_cancels (a b c : Int) : Eq ((c.add a).sub (b.add c)) (a.sub b) :=
  let x := Expr.var
  eq_of_normal (values3 a b c) (((x 2).add (x 0)).sub ((x 1).add (x 2))) ((x 0).sub (x 1)) rfl

private theorem observed_shift {a b n : Int} (f : Int) (h : b.le (a.add n)) :
    (b.sub f).le ((a.sub f).add n) :=
  let x := Expr.var
  le_of_combination (values4 a b n f) ((x 1).sub (x 3)) (((x 0).sub (x 3)).add (x 2))
    (((x 0).add (x 2)).sub (x 1)) rfl h

private theorem charge_step {c : Int} (a b s : Int) (h : Int.lt Int.zero c) :
    (a.sub b).le (((a.add c).sub (b.add (s.add Int.one))).add s) :=
  let x := Expr.var
  le_of_combination (values4 a b c s) ((x 0).sub (x 1))
    ((((x 0).add (x 2)).sub ((x 1).add ((x 3).add (Expr.const Int.one)))).add (x 3))
    ((x 2).sub ((Expr.const Int.zero).add (Expr.const Int.one))) rfl h

private theorem gap_of_label {a b f n : Int} (h : (a.sub f).le ((b.sub f).add n)) :
    (a.sub b).le n :=
  let x := Expr.var
  le_of_combination (values4 a b f n) ((x 0).sub (x 1)) (x 3)
    ((((x 1).sub (x 2)).add (x 3)).sub ((x 0).sub (x 2))) rfl h

private theorem charge_of_label {x' y s : Int} (b : Int) (h : x'.le (y.add s)) :
    Int.lt Int.zero (((b.add (s.add Int.one)).sub b).add (y.sub x')) :=
  let x := Expr.var
  le_of_combination (values4 x' y s b) ((Expr.const Int.zero).add (Expr.const Int.one))
    ((((x 3).add ((x 2).add (Expr.const Int.one))).sub (x 3)).add ((x 1).sub (x 0)))
    (((x 1).add (x 2)).sub (x 0)) rfl h

private theorem rise_cancels (a n : Int) : Eq ((a.add n).sub a) n :=
  let x := Expr.var
  eq_of_normal (values2 a n) (((x 0).add (x 1)).sub (x 0)) (x 1) rfl

end Certificates

section Mean
variable {d t : Nat} (hd : Nat.lt Nat.zero d)

include hd in
/-- A mean charge above `b` gives a slack of at least `b`, and the slack is the part of the mean
increment above one. -/
theorem meanFloor_succ {b : Nat} (rate : Nat.le ((b.add 1).mul d) t) (k : Nat) :
    And (Eq (meanFloor d t k.succ) ((meanFloor d t k).add (fixedRateSlack d t k).succ))
      (Nat.le b (fixedRateSlack d t k)) :=
  have grows : Nat.le ((meanFloor d t k).add (b.add 1)) (meanFloor d t k.succ) :=
    Eq.subst (motive := fun m => Nat.le m (meanFloor d t k.succ))
      (Nat.add_mul_div_left (k.mul t) (b.add 1) hd)
      (Nat.div_le_div_right (c := d) (Eq.subst (motive := Nat.le _) (Nat.succ_mul k t).symm
        (Nat.add_le_add_left (Eq.subst (motive := fun m => Nat.le m t)
          (Nat.mul_comm (b.add 1) d) rate) (k.mul t))))
  have one : Nat.le ((meanFloor d t k).add 1) (meanFloor d t k.succ) :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le b)) _) grows
  (Nat.exists_eq_add_of_le one).elim (fun s hs =>
    have slack : Eq (fixedRateSlack d t k) s := congrArg Int.toNat
      ((congrArg (fun m : Nat => ((Int.ofNat m).sub (Int.ofNat (meanFloor d t k))).sub
        Int.one) hs).trans (slack_of_step (meanFloor d t k) s))
    have step : Eq (meanFloor d t k.succ) ((meanFloor d t k).add s.succ) :=
      hs.trans ((Nat.add_assoc (meanFloor d t k) 1 s).trans
        (congrArg (meanFloor d t k).add (Nat.add_comm 1 s)))
    And.intro (Eq.subst (motive := fun s : Nat =>
        Eq (meanFloor d t k.succ) ((meanFloor d t k).add s.succ)) slack.symm step)
      (Eq.subst (motive := Nat.le b) slack.symm (Nat.le_of_succ_le_succ
        (Nat.le_of_add_le_add_left (Eq.subst (motive := Nat.le _) step grows)))))

include hd in
/-- Over a multiple of the denominator the whole part grows by a fixed amount. -/
theorem meanFloor_add {p : Nat} (divides : Arithmetic.Dvd d p) (k : Nat) :
    Eq (meanFloor d t (k.add p)) ((meanFloor d t k).add (meanFloor d t p)) :=
  divides.elim (fun m hm =>
    have value : ∀ k : Nat, Eq (meanFloor d t (k.add p)) ((meanFloor d t k).add (m.mul t)) :=
      fun k => (congrArg (fun n : Nat => n.div d) ((Nat.add_mul k p t).trans
        (congrArg (k.mul t).add ((congrArg (fun n : Nat => n.mul t) hm).trans
          (Nat.mul_assoc d m t))))).trans (Nat.add_mul_div_left (k.mul t) (m.mul t) hd)
    have origin : Eq (meanFloor d t Nat.zero) Nat.zero :=
      (congrArg (fun n : Nat => n.div d) (Nat.zero_mul t)).trans (Nat.zero_div d)
    have whole : Eq (meanFloor d t p) (m.mul t) :=
      (congrArg (meanFloor d t) (Nat.zero_add p).symm).trans ((value Nat.zero).trans
        ((congrArg (fun n : Nat => n.add (m.mul t)) origin).trans (Nat.zero_add _)))
    (value k).trans (congrArg (meanFloor d t k).add whole.symm))

include hd in
/-- The increments of the whole part repeat after every multiple of the denominator. -/
theorem meanFloor_increment_periodic {p : Nat} (divides : Arithmetic.Dvd d p) :
    PeriodicFrom (fun k => (Int.ofNat (meanFloor d t k.succ)).sub (Int.ofNat (meanFloor d t k)))
      Nat.zero p :=
  fun k _ => (Eq.map₂ (fun a b : Nat => (Int.ofNat a).sub (Int.ofNat b))
    ((congrArg (meanFloor d t) (Nat.succ_add k p).symm).trans (meanFloor_add hd divides k.succ))
    (meanFloor_add hd divides k)).trans
    (cancel_common (Int.ofNat _) (Int.ofNat _) (Int.ofNat _))

include hd in
/-- The slack repeats after every multiple of the denominator. -/
theorem fixedRateSlack_periodic {p : Nat} (divides : Arithmetic.Dvd d p) :
    PeriodicFrom (fixedRateSlack d t) Nat.zero p :=
  fun k late => congrArg (fun z : Int => (z.sub Int.one).toNat)
    (meanFloor_increment_periodic hd divides k late)

end Mean

/-! ### The graph of a prescribed mean -/

/-- Edges of the graph of admissible corrections. Phases observed at the same tick of the window
are joined in both directions with the observed tolerance, the two initial phases with the weight
zero, and every phase leads to its predecessor with the slack of the step between them. -/
def RateLimitedEdge (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (observed leftSlack rightSlack : Nat → Nat) (x y : Phase p q) (w : Nat) : Prop :=
  Or (Exists (fun k => And (Nat.lt k ((p.add q).sub (Nat.gcd p q))) (And (Eq w (observed k))
      (Or (And (Eq x (leftAt p q hp k)) (Eq y (rightAt p q hq k)))
        (And (Eq y (leftAt p q hp k)) (Eq x (rightAt p q hq k)))))))
  (Or (And (Eq x (leftAt p q hp Nat.zero)) (And (Eq y (rightAt p q hq Nat.zero))
      (Eq w Nat.zero)))
  (Or (And (Eq x (rightAt p q hq Nat.zero)) (And (Eq y (leftAt p q hp Nat.zero))
      (Eq w Nat.zero)))
  (Or (Exists (fun k => And (Nat.lt k p) (And (Eq x (leftAt p q hp k.succ))
      (And (Eq y (leftAt p q hp k)) (Eq w (leftSlack k))))))
    (Exists (fun k => And (Nat.lt k q) (And (Eq x (rightAt p q hq k.succ))
      (And (Eq y (rightAt p q hq k)) (Eq w (rightSlack k)))))))))

section Graph
variable {p q : Nat} {hp : Nat.lt Nat.zero p} {hq : Nat.lt Nat.zero q}
  {observed leftSlack rightSlack : Nat → Nat}

/-- A property of all edges follows from the six kinds of edges. -/
theorem RateLimitedEdge.all {P : Phase p q → Phase p q → Nat → Prop}
    (forward : ∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
      P (leftAt p q hp k) (rightAt p q hq k) (observed k))
    (backward : ∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
      P (rightAt p q hq k) (leftAt p q hp k) (observed k))
    (out : P (leftAt p q hp Nat.zero) (rightAt p q hq Nat.zero) Nat.zero)
    (back : P (rightAt p q hq Nat.zero) (leftAt p q hp Nat.zero) Nat.zero)
    (left : ∀ k, Nat.lt k p → P (leftAt p q hp k.succ) (leftAt p q hp k) (leftSlack k))
    (right : ∀ k, Nat.lt k q → P (rightAt p q hq k.succ) (rightAt p q hq k) (rightSlack k))
    {x y : Phase p q} {w : Nat}
    (link : RateLimitedEdge p q hp hq observed leftSlack rightSlack x y w) : P x y w :=
  have move : ∀ {x' y' w'}, Eq x x' → Eq y y' → Eq w w' → P x' y' w' → P x y w :=
    fun ex ey ew h => Eq.subst (motive := fun x => P x y w) ex.symm
      (Eq.subst (motive := fun y => P _ y w) ey.symm (Eq.subst (motive := P _ _) ew.symm h))
  link.elim
    (fun h => h.elim (fun k h => h.right.right.elim
      (fun e => move e.left e.right h.right.left (forward k h.left))
      (fun e => move e.right e.left h.right.left (backward k h.left))))
    (fun h => h.elim (fun h => move h.left h.right.left h.right.right out)
      (fun h => h.elim (fun h => move h.left h.right.left h.right.right back)
        (fun h => h.elim
          (fun h => h.elim (fun k h => move h.right.left h.right.right.left h.right.right.right
            (left k h.left)))
          (fun h => h.elim (fun k h => move h.right.left h.right.right.left h.right.right.right
            (right k h.left))))))

section Kinds
variable (hp hq observed leftSlack rightSlack)

/-- The edge from the left to the right phase of a tick of the window. -/
theorem edge_forward {k : Nat} (hk : Nat.lt k ((p.add q).sub (Nat.gcd p q))) :
    RateLimitedEdge p q hp hq observed leftSlack rightSlack
      (leftAt p q hp k) (rightAt p q hq k) (observed k) :=
  Or.inl (Exists.intro k (And.intro hk (And.intro rfl (Or.inl (And.intro rfl rfl)))))

/-- The edge from the right to the left phase of a tick of the window. -/
theorem edge_backward {k : Nat} (hk : Nat.lt k ((p.add q).sub (Nat.gcd p q))) :
    RateLimitedEdge p q hp hq observed leftSlack rightSlack
      (rightAt p q hq k) (leftAt p q hp k) (observed k) :=
  Or.inl (Exists.intro k (And.intro hk (And.intro rfl (Or.inr (And.intro rfl rfl)))))

/-- The edge from the left to the right initial phase. -/
theorem edge_out : RateLimitedEdge p q hp hq observed leftSlack rightSlack
    (leftAt p q hp Nat.zero) (rightAt p q hq Nat.zero) Nat.zero :=
  Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl)))

/-- The edge from the right to the left initial phase. -/
theorem edge_back : RateLimitedEdge p q hp hq observed leftSlack rightSlack
    (rightAt p q hq Nat.zero) (leftAt p q hp Nat.zero) Nat.zero :=
  Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl))))

private theorem ring_left {k : Nat} (hk : Nat.lt k p) :
    RateLimitedEdge p q hp hq observed leftSlack rightSlack
      (leftAt p q hp k.succ) (leftAt p q hp k) (leftSlack k) :=
  Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro k
    (And.intro hk (And.intro rfl (And.intro rfl rfl)))))))

private theorem ring_right {k : Nat} (hk : Nat.lt k q) :
    RateLimitedEdge p q hp hq observed leftSlack rightSlack
      (rightAt p q hq k.succ) (rightAt p q hq k) (rightSlack k) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Exists.intro k
    (And.intro hk (And.intro rfl (And.intro rfl rfl)))))))

/-- Every left phase leads to its predecessor. -/
theorem edge_left (h : PeriodicFrom leftSlack Nat.zero p) (k : Nat) :
    RateLimitedEdge p q hp hq observed leftSlack rightSlack
      (leftAt p q hp k.succ) (leftAt p q hp k) (leftSlack k) :=
  let edge := RateLimitedEdge p q hp hq observed leftSlack rightSlack
  Eq.subst (motive := edge (leftAt p q hp k.succ) (leftAt p q hp k)) (h.mod k)
    (Eq.mp (Eq.map₂ (fun x y => edge x y (leftSlack (k.mod p)))
      (leftAt_congr hp (Nat.mod_add_mod k p Nat.one)) (leftAt_mod hp k))
      (ring_left hp hq observed leftSlack rightSlack (Nat.mod_lt k hp)))

/-- Every right phase leads to its predecessor. -/
theorem edge_right (h : PeriodicFrom rightSlack Nat.zero q) (k : Nat) :
    RateLimitedEdge p q hp hq observed leftSlack rightSlack
      (rightAt p q hq k.succ) (rightAt p q hq k) (rightSlack k) :=
  let edge := RateLimitedEdge p q hp hq observed leftSlack rightSlack
  Eq.subst (motive := edge (rightAt p q hq k.succ) (rightAt p q hq k)) (h.mod k)
    (Eq.mp (Eq.map₂ (fun x y => edge x y (rightSlack (k.mod q)))
      (rightAt_congr hq (Nat.mod_add_mod k q Nat.one)) (rightAt_mod hq k))
      (ring_right hp hq observed leftSlack rightSlack (Nat.mod_lt k hq)))

/-- For given labels one finds an edge that improves its end, or there is none. -/
theorem rateLimited_improve (d : Phase p q → Nat) :
    Or (Improvable (RateLimitedEdge p q hp hq observed leftSlack rightSlack) d)
      (Stable (RateLimitedEdge p q hp hq observed leftSlack rightSlack) d) :=
  let edge := RateLimitedEdge p q hp hq observed leftSlack rightSlack
  let size := (p.add q).sub (Nat.gcd p q)
  let family := fun (m : Nat) (s f : Nat → Phase p q) (w : Nat → Nat)
      (h : ∀ k, Nat.lt k m → edge (s k) (f k) (w k)) => improve_family (edge := edge) m h d
  (or_both (family size _ _ observed (fun _ => edge_forward hp hq observed leftSlack rightSlack))
    (or_both (family size _ _ observed
        (fun _ => edge_backward hp hq observed leftSlack rightSlack))
      (or_both (family 1 (fun _ => leftAt p q hp Nat.zero) (fun _ => rightAt p q hq Nat.zero)
          (fun _ => Nat.zero) (fun _ _ => edge_out hp hq observed leftSlack rightSlack))
        (or_both (family 1 (fun _ => rightAt p q hq Nat.zero) (fun _ => leftAt p q hp Nat.zero)
            (fun _ => Nat.zero) (fun _ _ => edge_back hp hq observed leftSlack rightSlack))
          (or_both (family p (fun k => leftAt p q hp k.succ) (leftAt p q hp) leftSlack
              (fun _ => ring_left hp hq observed leftSlack rightSlack))
            (family q (fun k => rightAt p q hq k.succ) (rightAt p q hq) rightSlack
              (fun _ => ring_right hp hq observed leftSlack rightSlack))))))).elim Or.inl
    (fun h => Or.inr (fun _ _ _ link => link.all
      (P := fun x y w => Nat.le (d y) ((d x).add w)) h.left h.right.left
      (h.right.right.left Nat.zero (Nat.succ_pos 0))
      (h.right.right.right.left Nat.zero (Nat.succ_pos 0))
      h.right.right.right.right.left h.right.right.right.right.right))

private theorem walk_down {V : Type} {edge : V → V → Nat → Prop} {phase : Nat → V}
    {weight : Nat → Nat} (step : ∀ k, edge (phase k.succ) (phase k) (weight k)) (j n : Nat) :
    Exists (fun cost => WeightedWalk edge (phase (j.add n)) cost (phase j)) :=
  Nat.rec (motive := fun n => Exists (fun cost =>
      WeightedWalk edge (phase (j.add n)) cost (phase j)))
    (Exists.intro Nat.zero WeightedWalk.nil)
    (fun n ih => ih.elim (fun _ path => Exists.intro _
      ((WeightedWalk.single (step (j.add n))).append path))) n

/-- With periodic slacks a directed walk leads from the right to the left phase of any tick. -/
theorem rateLimited_connected (h : PeriodicFrom leftSlack Nat.zero p)
    (g : PeriodicFrom rightSlack Nat.zero q) (tick : Nat) :
    Exists (fun cost => WeightedWalk (RateLimitedEdge p q hp hq observed leftSlack rightSlack)
      (rightAt p q hq tick) cost (leftAt p q hp tick)) :=
  let edge := RateLimitedEdge p q hp hq observed leftSlack rightSlack
  have down := walk_down (edge := edge) (phase := rightAt p q hq)
    (edge_right hp hq observed leftSlack rightSlack g) Nat.zero tick
  have around : Nat.le tick (p.mul tick) := Nat.le_mul_of_pos_left tick hp
  down.elim (fun _ first => (Nat.exists_eq_add_of_le around).elim (fun rest hrest =>
    (walk_down (edge := edge) (phase := leftAt p q hp)
      (edge_left hp hq observed leftSlack rightSlack h) tick rest).elim (fun _ last =>
        have origin : Eq (leftAt p q hp (tick.add rest)) (leftAt p q hp Nat.zero) :=
          leftAt_congr hp ((congrArg (fun n : Nat => n.mod p)
            (hrest.symm.trans (Nat.zero_add _).symm)).trans
              (Nat.add_mul_mod_self_left Nat.zero p tick))
        Exists.intro _ (WeightedWalk.append (Eq.subst (motive := fun n =>
            WeightedWalk edge (rightAt p q hq n) _ (rightAt p q hq Nat.zero))
              (Nat.zero_add tick) first)
          ((WeightedWalk.single (edge_back hp hq observed leftSlack rightSlack)).append
            (Eq.subst (motive := fun v => WeightedWalk edge v _ (leftAt p q hp tick))
              origin last))))))

end Kinds
end Graph

/-! ### The exact gap -/

private theorem clockPrefixCharge_add {S : Type u} (step : S → S) (charge : S → Int) {start : S}
    {p : Nat} (back : Eq (orbit step start p) start) (k : Nat) :
    Eq (clockPrefixCharge step charge start (k.add p))
      ((clockPrefixCharge step charge start p).add (clockPrefixCharge step charge start k)) :=
  have flipped : Eq (clockPrefixCharge step charge start (p.add k))
      ((clockPrefixCharge step charge start p).add (clockPrefixCharge step charge start k)) :=
    Nat.rec (motive := fun k => Eq (clockPrefixCharge step charge start (p.add k))
        ((clockPrefixCharge step charge start p).add (clockPrefixCharge step charge start k)))
      (Int.add_zero _).symm
      (fun k ih => (Eq.map₂ Int.add ih (congrArg charge ((orbit_add step start p k).trans
        (congrArg (fun s => orbit step s k) back)))).trans (Int.add_assoc _ _ _)) k
  (congrArg (clockPrefixCharge step charge start) (Nat.add_comm k p)).trans flipped

/-- **The exact signed gap at a prescribed mean charge.** Let `d` divide both periods and let the
mean charge `t / d` be at least one. The least weight of a directed walk from the right to the
left phase of a tick bounds the gap at this tick for all pairs of clocks with positive charges and
this mean whose gaps in the window respect the observed tolerances. Two disjoint cycles attain the
bound. -/
theorem fixed_rate_clock_gap_exact {S : Type u}
    (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (d t : Nat) (hd : Nat.lt Nat.zero d) (rate : Nat.le d t)
    (pDiv : Arithmetic.Dvd d p) (qDiv : Arithmetic.Dvd d q)
    (observed : Nat → Nat) (tick : Nat) :
    let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    Exists (fun cost => And (WeightedWalk edge start cost finish)
      (And (∀ n, WeightedWalk edge start n finish → Nat.le cost n)
      (And (∀ (step : S → S) (charge : S → Int) (l r : S),
          (∀ state, Int.lt Int.zero (charge state)) →
          Eq (orbit step l p) l → Eq (orbit step r q) r →
          Eq (clockPrefixCharge step charge l p) (Int.ofNat ((p.mul t).div d)) →
          Eq (clockPrefixCharge step charge r q) (Int.ofNat ((q.mul t).div d)) →
          (∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
            Nat.le (clockPrefixGap step charge l r k).natAbs (observed k)) →
          (clockPrefixGap step charge l r tick).le (Int.ofNat cost))
        (Exists (fun step : TwoCycleStates p q → TwoCycleStates p q =>
          Exists (fun charge : TwoCycleStates p q → Int =>
          Exists (fun l : TwoCycleStates p q => Exists (fun r : TwoCycleStates p q =>
            And (∀ state, Int.lt Int.zero (charge state))
            (And (Eq (orbit step l p) l) (And (Eq (orbit step r q) r)
            (And (Eq (clockPrefixCharge step charge l p) (Int.ofNat ((p.mul t).div d)))
            (And (Eq (clockPrefixCharge step charge r q) (Int.ofNat ((q.mul t).div d)))
            (And (∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
                Nat.le (clockPrefixGap step charge l r k).natAbs (observed k))
              (Eq (clockPrefixGap step charge l r tick)
                (Int.ofNat cost))))))))))))))) :=
  let slack := fixedRateSlack d t
  let edge := RateLimitedEdge p q hp hq observed slack slack
  let F := meanFloor d t
  have slackP : PeriodicFrom slack Nat.zero p := fixedRateSlack_periodic hd pDiv
  have slackQ : PeriodicFrom slack Nat.zero q := fixedRateSlack_periodic hd qDiv
  have grow : ∀ k : Nat, Eq (F k.succ) ((F k).add (slack k).succ) := fun k =>
    (meanFloor_succ (b := Nat.zero) hd (Eq.subst (motive := fun m => Nat.le m t)
      (Nat.one_mul d).symm rate) k).left
  (rateLimited_connected hp hq observed slack slack slackP slackQ tick).elim (fun _ connected =>
    (exact_directed_gap samePhase (allPhases p q) mem_allPhases
      (rateLimited_improve hp hq observed slack slack) connected).elim (fun cost h =>
        Exists.intro cost (And.intro h.left (And.intro h.right.left (And.intro
          (fun step charge l r positive backL backR totalL totalR tested =>
            let get := fun (x : S) (k : Nat) =>
              (clockPrefixCharge step charge x k).sub (Int.ofNat (F k))
            have periodic : ∀ {x : S} {e : Nat}, Arithmetic.Dvd d e → Eq (orbit step x e) x →
                Eq (clockPrefixCharge step charge x e) (Int.ofNat (F e)) →
                PeriodicFrom (get x) Nat.zero e := fun {x e} div back total k _ =>
              (Eq.map₂ Int.sub ((clockPrefixCharge_add step charge back k).trans
                (congrArg (fun z : Int => z.add (clockPrefixCharge step charge x k)) total))
                (congrArg Int.ofNat (meanFloor_add hd div k))).trans
                  (total_cancels _ (Int.ofNat (F k)) (Int.ofNat (F e)))
            have perL := periodic pDiv backL totalL
            have perR := periodic qDiv backR totalR
            let value := phaseValue (p := p) (q := q) (get l) (get r)
            have atL : ∀ k, Eq (value (leftAt p q hp k)) (get l k) :=
              phaseValue_left hp (get r) perL
            have atR : ∀ k, Eq (value (rightAt p q hq k)) (get r k) :=
              phaseValue_right hq (get l) perR
            have ring : ∀ (x : S) (k : Nat),
                (get x k).le ((get x k.succ).add (Int.ofNat (slack k))) := fun x k =>
              Eq.subst (motive := fun m : Nat => (get x k).le
                  (((clockPrefixCharge step charge x k.succ).sub (Int.ofNat m)).add
                    (Int.ofNat (slack k)))) (grow k).symm
                (charge_step _ (Int.ofNat (F k)) (Int.ofNat (slack k)) (positive _))
            have put : ∀ {x y : Phase p q} {a b : Int} {w : Nat}, Eq (value x) a →
                Eq (value y) b → b.le (a.add (Int.ofNat w)) →
                (value y).le ((value x).add (Int.ofNat w)) := fun {_ _ _ _ w} ex ey h =>
              Eq.mpr (Eq.map₂ (fun b a : Int => b.le (a.add (Int.ofNat w))) ey ex) h
            have bounded : ∀ x y w, edge x y w →
                (value y).le ((value x).add (Int.ofNat w)) := fun _ _ _ link =>
              link.all (P := fun x y w => (value y).le ((value x).add (Int.ofNat w)))
                (fun k hk => put (atL k) (atR k)
                  (observed_shift _ (natAbs_sub_le_iff.mp (tested k hk)).right))
                (fun k hk => put (atR k) (atL k)
                  (observed_shift _ (natAbs_sub_le_iff.mp (tested k hk)).left))
                (put (atL Nat.zero) (atR Nat.zero) (Int.le_of_eq (Int.add_zero _).symm))
                (put (atR Nat.zero) (atL Nat.zero) (Int.le_of_eq (Int.add_zero _).symm))
                (fun k _ => put (atL k.succ) (atL k) (ring l k))
                (fun k _ => put (atR k.succ) (atR k) (ring r k))
            gap_of_label (Eq.mp (Eq.map₂ (fun a b : Int => a.le (b.add (Int.ofNat cost)))
              (atL tick) (atR tick)) (h.right.right.left value bounded)))
          (h.right.right.right.elim (fun value label =>
            let f := fun k => value (leftAt p q hp k)
            let g := fun k => value (rightAt p q hq k)
            have origin : Eq (f Nat.zero) (g Nat.zero) := Int.le_antisymm
              (Eq.subst (motive := (f Nat.zero).le) (Int.add_zero _)
                (label.left _ _ _ (edge_back hp hq observed slack slack)))
              (Eq.subst (motive := (g Nat.zero).le) (Int.add_zero _)
                (label.left _ _ _ (edge_out hp hq observed slack slack)))
            have positive : ∀ {k : Nat} {x y : Int}, x.le (y.add (Int.ofNat (slack k))) →
                Int.lt Int.zero (((Int.ofNat (F k.succ)).sub (Int.ofNat (F k))).add
                  (y.sub x)) := fun {k x y} h =>
              Eq.subst (motive := fun m : Nat => Int.lt Int.zero
                  (((Int.ofNat m).sub (Int.ofNat (F k))).add (y.sub x))) (grow k).symm
                (charge_of_label (Int.ofNat (F k)) h)
            (exists_two_cycles hp hq (rise := fun k => Int.ofNat (F k)) (f := f) (g := g)
              (congrArg Int.ofNat ((congrArg (fun n : Nat => n.div d) (Nat.zero_mul t)).trans
                (Nat.zero_div d)))
              (meanFloor_increment_periodic hd pDiv) (meanFloor_increment_periodic hd qDiv)
              (fun k _ => congrArg value (leftAt_congr hp (Nat.add_mod_right k p)))
              (fun k _ => congrArg value (rightAt_congr hq (Nat.add_mod_right k q))) origin
              (P := fun c => Int.lt Int.zero c)
              (fun k => positive (label.left _ _ _
                (edge_left hp hq observed slack slack slackP k)))
              (fun k => positive (label.left _ _ _
                (edge_right hp hq observed slack slack slackQ k)))).elim (fun step h =>
                h.elim (fun charge h => h.elim (fun l h => h.elim (fun r h =>
                  have gap := h.right.right.right.right.right
                  Exists.intro step (Exists.intro charge (Exists.intro l (Exists.intro r
                    (And.intro h.left (And.intro h.right.left (And.intro h.right.right.left
                      (And.intro h.right.right.right.left
                        (And.intro h.right.right.right.right.left (And.intro
                          (fun k hk => Eq.subst (motive := fun z : Int =>
                              Nat.le z.natAbs (observed k)) (gap k).symm
                            (natAbs_sub_le_iff.mpr (And.intro
                              (label.left _ _ _ (edge_backward hp hq observed slack slack hk))
                              (label.left _ _ _ (edge_forward hp hq observed slack slack hk)))))
                          ((gap tick).trans ((congrArg (fun z : Int => z.sub (g tick))
                            label.right).trans (rise_cancels (g tick)
                              (Int.ofNat cost))))))))))))))))))))))))

end Omega.Computability.ArchivePeriod
