/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.FixedRate
public import OmegaInit.Data.Nat.MinMax
import OmegaMath.Arithmetic.LinearCertificate
import all OmegaInit.Core
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Clocks with a prescribed mean are bounded by the observations alone once the mean is large. The
bound of the observations is the least weight of a walk in the graph of observed pairs with one
vertex for both initial phases. A walk with an edge between neighbouring phases costs at least the
mean excess, which gives the exact threshold in both statements below.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (PeriodicFrom)
open Omega.ImprovingEdge (Improvable improve_family or_both)
open Omega.Arithmetic.Linear
open Omega.Geometry.BargmannGram.Polynomial (Expr)

/-- The right initial phase is identified with the left initial phase. -/
def commonOriginPhase (p q : Nat) (hp : Nat.lt Nat.zero p) (v : Phase p q) : Phase p q :=
  Sum.rec (motive := fun _ => Phase p q) Sum.inl
    (fun j => @ite (Phase p q) (Eq j.val Nat.zero) (Nat.decEq j.val Nat.zero)
      (leftAt p q hp Nat.zero) (Sum.inr j)) v

/-- Observed pairs with their tolerances, after the initial phases are identified. -/
def WeightedOriginEdge (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (cap : Nat → Nat) (x y : Phase p q) (weight : Nat) : Prop :=
  Exists (fun k => And (Nat.lt k ((p.add q).sub (Nat.gcd p q))) (And (Eq weight (cap k))
    (let left := commonOriginPhase p q hp (leftAt p q hp k)
      let right := commonOriginPhase p q hp (rightAt p q hq k)
      Or (And (Eq x left) (Eq y right)) (And (Eq y left) (Eq x right)))))

section Origin
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) (cap : Nat → Nat)

private theorem origin_symm (x y : Phase p q) (w : Nat)
    (h : WeightedOriginEdge p q hp hq cap x y w) : WeightedOriginEdge p q hp hq cap y x w :=
  h.elim (fun k h => Exists.intro k (And.intro h.left (And.intro h.right.left
    (h.right.right.elim Or.inr Or.inl))))

private theorem origin_forward {k : Nat} (hk : Nat.lt k ((p.add q).sub (Nat.gcd p q))) :
    WeightedOriginEdge p q hp hq cap (commonOriginPhase p q hp (leftAt p q hp k))
      (commonOriginPhase p q hp (rightAt p q hq k)) (cap k) :=
  Exists.intro k (And.intro hk (And.intro rfl (Or.inl (And.intro rfl rfl))))

private theorem origin_improve (d : Phase p q → Nat) :
    Or (Improvable (WeightedOriginEdge p q hp hq cap) d)
      (Stable (WeightedOriginEdge p q hp hq cap) d) :=
  let edge := WeightedOriginEdge p q hp hq cap
  let size := (p.add q).sub (Nat.gcd p q)
  let l := fun k => commonOriginPhase p q hp (leftAt p q hp k)
  let r := fun k => commonOriginPhase p q hp (rightAt p q hq k)
  (or_both
    (improve_family (edge := edge) size (source := l) (target := r) (weight := cap)
      (fun _ => origin_forward hp hq cap) d)
    (improve_family (edge := edge) size (source := r) (target := l) (weight := cap)
      (fun _ hk => origin_symm hp hq cap _ _ _ (origin_forward hp hq cap hk)) d)).elim Or.inl
    (fun stable => Or.inr (fun _ y w link => link.elim (fun k h =>
      let Goal := fun (x y : Phase p q) => Nat.le (d y) ((d x).add w)
      have cost : ∀ x y : Phase p q, Nat.le (d y) ((d x).add (cap k)) → Goal x y := fun x y h' =>
        Eq.subst (motive := fun w : Nat => Nat.le (d y) ((d x).add w)) h.right.left.symm h'
      h.right.right.elim
        (fun e => Eq.subst (motive := fun x => Goal x y) e.left.symm
          (Eq.subst (motive := Goal (l k)) e.right.symm (cost _ _ (stable.left k h.left))))
        (fun e => Eq.subst (motive := fun x => Goal x y) e.right.symm
          (Eq.subst (motive := Goal (r k)) e.left.symm (cost _ _ (stable.right k h.left)))))))

private theorem origin_connected (tick : Nat) : Exists (fun cost =>
    WeightedWalk (WeightedOriginEdge p q hp hq cap)
      (commonOriginPhase p q hp (leftAt p q hp tick)) cost
      (commonOriginPhase p q hp (rightAt p q hq tick))) :=
  connected_of_window (origin_symm hp hq cap) hp hq
    (l := fun k => commonOriginPhase p q hp (leftAt p q hp k))
    (r := fun k => commonOriginPhase p q hp (rightAt p q hq k))
    (fun k => congrArg (commonOriginPhase p q hp) (leftAt_mod hp k))
    (fun k => congrArg (commonOriginPhase p q hp) (rightAt_mod hq k))
    (fun k hk => Exists.intro (cap k) (origin_forward hp hq cap hk)) tick

/-- The bound of the observations: the least weight of a walk in the graph of observed pairs. -/
private theorem origin_least (tick : Nat) : Exists (fun bound =>
    And (WeightedWalk (WeightedOriginEdge p q hp hq cap)
        (commonOriginPhase p q hp (leftAt p q hp tick)) bound
        (commonOriginPhase p q hp (rightAt p q hq tick)))
      (∀ n, WeightedWalk (WeightedOriginEdge p q hp hq cap)
        (commonOriginPhase p q hp (leftAt p q hp tick)) n
        (commonOriginPhase p q hp (rightAt p q hq tick)) → Nat.le bound n)) :=
  (origin_connected hp hq cap tick).elim (fun _ connected =>
    (exists_least_walk samePhase (allPhases p q) mem_allPhases (origin_improve hp hq cap)
      connected).elim (fun d h => Exists.intro (d _) h.right.right))

private theorem origin_right : Eq (commonOriginPhase p q hp (rightAt p q hq Nat.zero))
    (leftAt p q hp Nat.zero) := ite_eq_left (Nat.zero_mod q)

/-! ### Between the two graphs -/

variable (slack : Nat → Nat)

private theorem origin_links (v : Phase p q) :
    let edge := RateLimitedEdge p q hp hq cap slack slack
    And (WeightedWalk edge v Nat.zero (commonOriginPhase p q hp v))
      (WeightedWalk edge (commonOriginPhase p q hp v) Nat.zero v) :=
  let edge := RateLimitedEdge p q hp hq cap slack slack
  let Goal := fun v w : Phase p q =>
    And (WeightedWalk edge v Nat.zero w) (WeightedWalk edge w Nat.zero v)
  have still : ∀ v, Goal v v := fun _ => And.intro WeightedWalk.nil WeightedWalk.nil
  Sum.rec (motive := fun v => Goal v (commonOriginPhase p q hp v)) (fun i => still (Sum.inl i))
    (fun j => (@Decidable.em _ (Nat.decEq j.val Nat.zero)).elim
      (fun h =>
        have at0 : Eq (rightAt p q hq Nat.zero) (Sum.inr j) :=
          congrArg Sum.inr (Fin.eq_of_val_eq ((Nat.zero_mod q).trans h.symm))
        Eq.subst (motive := Goal (Sum.inr j)) (ite_eq_left h).symm
          (Eq.subst (motive := fun v => Goal v (leftAt p q hp Nat.zero)) at0
            (And.intro (WeightedWalk.single (edge_back hp hq cap slack slack))
              (WeightedWalk.single (edge_out hp hq cap slack slack)))))
      (fun h => Eq.subst (motive := Goal (Sum.inr j)) (ite_eq_right h).symm
        (still (Sum.inr j)))) v

private theorem lift_walk {a b : Phase p q} {n : Nat}
    (path : WeightedWalk (WeightedOriginEdge p q hp hq cap) a n b) :
    WeightedWalk (RateLimitedEdge p q hp hq cap slack slack) a n b :=
  let edge := RateLimitedEdge p q hp hq cap slack slack
  WeightedWalk.rec (motive := fun n b _ => WeightedWalk edge a n b) WeightedWalk.nil
    (fun {_ x y _} _ link ih => ih.append (link.elim (fun k h =>
      have one : WeightedWalk edge (commonOriginPhase p q hp (leftAt p q hp k)) (cap k)
          (commonOriginPhase p q hp (rightAt p q hq k)) :=
        (WeightedWalk.single (edge_forward hp hq cap slack slack h.left)).append
          (origin_links hp hq cap slack (rightAt p q hq k)).left
      have two : WeightedWalk edge (commonOriginPhase p q hp (rightAt p q hq k)) (cap k)
          (commonOriginPhase p q hp (leftAt p q hp k)) :=
        Eq.subst (motive := fun n => WeightedWalk edge _ n (leftAt p q hp k))
          (Nat.zero_add (cap k))
          ((origin_links hp hq cap slack (rightAt p q hq k)).right.append
            (WeightedWalk.single (edge_backward hp hq cap slack slack h.left)))
      Eq.subst (motive := fun w => WeightedWalk edge x w y) h.right.left.symm
        (h.right.right.elim
          (fun e => Eq.mpr (Eq.map₂ (fun x y => WeightedWalk edge x (cap k) y) e.left e.right)
            one)
          (fun e => Eq.mpr (Eq.map₂ (fun x y => WeightedWalk edge x (cap k) y) e.right e.left)
            two))))) path

/-- A walk of the observations from the left to the right phase gives a walk of the same weight
from the right to the left phase in the graph of a prescribed mean. -/
private theorem lift_back {tick n : Nat}
    (path : WeightedWalk (WeightedOriginEdge p q hp hq cap)
      (commonOriginPhase p q hp (leftAt p q hp tick)) n
      (commonOriginPhase p q hp (rightAt p q hq tick))) :
    WeightedWalk (RateLimitedEdge p q hp hq cap slack slack) (rightAt p q hq tick) n
      (leftAt p q hp tick) :=
  Eq.subst (motive := fun n => WeightedWalk (RateLimitedEdge p q hp hq cap slack slack)
      (rightAt p q hq tick) n (leftAt p q hp tick)) (Nat.zero_add n)
    ((origin_links hp hq cap slack (rightAt p q hq tick)).left.append
      (lift_walk hp hq cap slack (path.reverse (origin_symm hp hq cap))))

/-- An edge either belongs to the observations, or it leads from a phase to its predecessor. -/
private theorem edge_kind {x y : Phase p q} {w : Nat}
    (link : RateLimitedEdge p q hp hq cap slack slack x y w) :
    Or (And (∀ a n, WeightedWalk (WeightedOriginEdge p q hp hq cap) a n
          (commonOriginPhase p q hp x) →
        WeightedWalk (WeightedOriginEdge p q hp hq cap) a (n.add w) (commonOriginPhase p q hp y))
      (∀ h : Nat → Nat, PeriodicFrom h Nat.zero p → PeriodicFrom h Nat.zero q →
        Eq (phaseValue h h x) (phaseValue h h y)))
    (Exists (fun k => And (Eq w (slack k)) (∀ h : Nat → Nat, PeriodicFrom h Nat.zero p →
      PeriodicFrom h Nat.zero q →
        And (Eq (phaseValue h h x) (h k.succ)) (Eq (phaseValue h h y) (h k))))) :=
  let origin := WeightedOriginEdge p q hp hq cap
  link.all (P := fun x y w => Or
      (And (∀ a n, WeightedWalk origin a n (commonOriginPhase p q hp x) →
          WeightedWalk origin a (n.add w) (commonOriginPhase p q hp y))
        (∀ h : Nat → Nat, PeriodicFrom h Nat.zero p → PeriodicFrom h Nat.zero q →
          Eq (phaseValue h h x) (phaseValue h h y)))
      (Exists (fun k => And (Eq w (slack k)) (∀ h : Nat → Nat, PeriodicFrom h Nat.zero p →
        PeriodicFrom h Nat.zero q →
          And (Eq (phaseValue h h x) (h k.succ)) (Eq (phaseValue h h y) (h k))))))
    (fun k hk => Or.inl (And.intro (fun _ _ path => path.snoc (origin_forward hp hq cap hk))
      (fun h l r => (phaseValue_left hp h l k).trans (phaseValue_right hq h r k).symm)))
    (fun k hk => Or.inl (And.intro
      (fun _ _ path => path.snoc (origin_symm hp hq cap _ _ _ (origin_forward hp hq cap hk)))
      (fun h l r => (phaseValue_right hq h r k).trans (phaseValue_left hp h l k).symm)))
    (Or.inl (And.intro
      (fun a n path => Eq.subst (motive := WeightedWalk origin a n) (origin_right hp hq).symm
        path)
      (fun h l r => (phaseValue_left hp h l Nat.zero).trans
        (phaseValue_right hq h r Nat.zero).symm)))
    (Or.inl (And.intro
      (fun a n path => Eq.subst (motive := WeightedWalk origin a n) (origin_right hp hq) path)
      (fun h l r => (phaseValue_right hq h r Nat.zero).trans
        (phaseValue_left hp h l Nat.zero).symm)))
    (fun k _ => Or.inr (Exists.intro k (And.intro rfl (fun h l _ => And.intro
      (phaseValue_left hp h l k.succ) (phaseValue_left hp h l k)))))
    (fun k _ => Or.inr (Exists.intro k (And.intro rfl (fun h _ r => And.intro
      (phaseValue_right hq h r k.succ) (phaseValue_right hq h r k)))))

end Origin

/-! ### A large mean -/

/-- **Saturation of the exact gap.** The least weight `bound` of a walk of observed pairs between
the phases of a tick is also the least weight for a prescribed mean `t / d` as soon as this mean
is at least `bound + 1`. -/
theorem fixed_rate_clock_gap_saturates (p q : Nat) (hp : Nat.lt Nat.zero p)
    (hq : Nat.lt Nat.zero q) (observed : Nat → Nat) (tick : Nat) :
    let edge := WeightedOriginEdge p q hp hq observed
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    Exists (fun bound => And (WeightedWalk edge (commonOriginPhase p q hp finish) bound
        (commonOriginPhase p q hp start))
      (And (∀ n, WeightedWalk edge (commonOriginPhase p q hp finish) n
          (commonOriginPhase p q hp start) → Nat.le bound n)
        (∀ d t : Nat, Nat.lt Nat.zero d → Nat.le ((bound.add 1).mul d) t →
          let limited := RateLimitedEdge p q hp hq observed (fixedRateSlack d t)
            (fixedRateSlack d t)
          And (WeightedWalk limited start bound finish)
            (∀ n, WeightedWalk limited start n finish → Nat.le bound n)))) :=
  let edge := WeightedOriginEdge p q hp hq observed
  let start := commonOriginPhase p q hp (rightAt p q hq tick)
  (origin_least hp hq observed tick).elim (fun bound h => Exists.intro bound
    (And.intro h.left (And.intro h.right (fun d t hd rate =>
      let slack := fixedRateSlack d t
      let limited := RateLimitedEdge p q hp hq observed slack slack
      have split : ∀ {n y}, WeightedWalk limited (rightAt p q hq tick) n y →
          Or (Nat.le bound n) (WeightedWalk edge start n (commonOriginPhase p q hp y)) :=
        fun path => WeightedWalk.rec (motive := fun n y _ =>
            Or (Nat.le bound n) (WeightedWalk edge start n (commonOriginPhase p q hp y)))
          (Or.inr WeightedWalk.nil)
          (fun {n _ _ w} _ link ih => ih.elim
            (fun large => Or.inl (Nat.le_trans large (Nat.le_add_right n w)))
            (fun walk => (edge_kind hp hq observed slack link).elim
              (fun free => Or.inr (free.left _ _ walk))
              (fun ring => ring.elim (fun k hk => Or.inl (Nat.le_trans
                (Eq.subst (motive := Nat.le bound) hk.left.symm (meanFloor_succ hd rate k).right)
                (Nat.le_add_left w n)))))) path
      And.intro (lift_back hp hq observed slack h.left)
        (fun n path => (split path).elim (fun large => large)
          (fun walk => h.right n (walk.reverse (origin_symm hp hq observed))))))))

/-! ### The threshold for periods divisible by the denominator -/

section Certificates
set_option allowUnsafeReducibility true
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat

private theorem slack_cost {a b d e r r' : Nat}
    (h : Eq ((a.add (b.add d)).add r') ((a.add r).add (d.add e))) :
    Nat.le (e.add r) (b.add r') :=
  let x := Expr.var
  let c := fun n : Nat => Int.ofNat n
  Int.ofNat_le.mp (le_of_combination (values6 (c a) (c b) (c d) (c e) (c r) (c r'))
    ((x 3).add (x 4)) ((x 1).add (x 5))
    ((((x 0).add ((x 1).add (x 2))).add (x 5)).sub (((x 0).add (x 4)).add ((x 2).add (x 3)))) rfl
    (nonneg_of_eq (congrArg Int.ofNat h.symm)))

private theorem add_cost {m e r r' a b s : Nat} (h : Nat.le (m.add r') (a.add s))
    (g : Nat.le (e.add r) (b.add r')) : Nat.le ((m.add e).add r) ((a.add b).add s) :=
  let x := Expr.var
  let c := fun n : Nat => Int.ofNat n
  Int.ofNat_le.mp (le_of_combination
    (Expr.bind (c m) (values6 (c e) (c r) (c r') (c a) (c b) (c s)))
    (((x 0).add (x 1)).add (x 2)) (((x 4).add (x 5)).add (x 6))
    ((((x 4).add (x 6)).sub ((x 0).add (x 3))).add (((x 5).add (x 3)).sub ((x 1).add (x 2)))) rfl
    (Int.nonneg_add (Int.ofNat_le.mpr h) (Int.ofNat_le.mpr g)))

end Certificates

/-- The part of `k * t` that the whole part of the mean leaves over. -/
private def rest (d t k : Nat) : Nat := (k.mul t).mod d

private theorem rest_step {d e : Nat} (hd : Nat.lt Nat.zero d) (k : Nat) :
    Nat.le (e.add (rest d (d.add e) k))
      ((d.mul (fixedRateSlack d (d.add e) k)).add (rest d (d.add e) k.succ)) :=
  let t := d.add e
  let F := meanFloor d t
  have whole : ∀ k : Nat, Eq ((d.mul (F k)).add (rest d t k)) (k.mul t) := fun k =>
    Nat.div_add_mod (k.mul t) d
  have grow := (meanFloor_succ (b := Nat.zero) (t := t) hd (Eq.subst
    (motive := fun m => Nat.le m t) (Nat.one_mul d).symm (Nat.le_add_right d e)) k).left
  slack_cost ((congrArg (fun m : Nat => m.add (rest d t k.succ))
      ((Nat.mul_add d (F k) (fixedRateSlack d t k).succ).symm.trans
        (congrArg d.mul grow.symm))).trans
    ((whole k.succ).trans ((Nat.succ_mul k t).trans
      (congrArg (fun m : Nat => m.add t) (whole k).symm))))

private theorem rest_periodic (d t : Nat) : PeriodicFrom (rest d t) Nat.zero d := fun k _ =>
  (congrArg (fun n : Nat => n.mod d) (Nat.add_mul k d t)).trans
    (Nat.add_mul_mod_self_left (k.mul t) d t)

private theorem count_periodic (d steps : Nat) :
    PeriodicFrom (fun k => (steps.add k).mod d) Nat.zero d := fun k _ =>
  (congrArg (fun n : Nat => n.mod d) (Nat.add_assoc steps k d).symm).trans
    (Nat.add_mod_right (steps.add k) d)

/-- **Threshold of the exact gap.** Let `d` divide both periods. For the mean `(d + extra) / d`
the exact gap is at least the smaller of `extra` and the bound of the observations, and it never
exceeds this bound. -/
theorem fixed_rate_clock_gap_saturates_at_fractional_threshold
    (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) (d : Nat)
    (hd : Nat.lt Nat.zero d) (pDiv : Arithmetic.Dvd d p) (qDiv : Arithmetic.Dvd d q)
    (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let only := WeightedOriginEdge p q hp hq observed
    Exists (fun bound => And (WeightedWalk only (commonOriginPhase p q hp finish) bound
        (commonOriginPhase p q hp start))
      (And (∀ n, WeightedWalk only (commonOriginPhase p q hp finish) n
          (commonOriginPhase p q hp start) → Nat.le bound n)
        (∀ extra : Nat,
          let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
            (fixedRateSlack d (d.add extra))
          Exists (fun exactGap => And (WeightedWalk edge start exactGap finish)
            (And (∀ n, WeightedWalk edge start n finish → Nat.le exactGap n)
              (And (Nat.le (Nat.min extra bound) exactGap) (Nat.le exactGap bound))))))) :=
  let only := WeightedOriginEdge p q hp hq observed
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  let origin := commonOriginPhase p q hp start
  (origin_least hp hq observed tick).elim (fun bound h => Exists.intro bound
    (And.intro h.left (And.intro h.right (fun extra =>
      let t := d.add extra
      let slack := fixedRateSlack d t
      let edge := RateLimitedEdge p q hp hq observed slack slack
      let left := phaseValue (p := p) (q := q) (rest d t) (rest d t)
      let turn := fun steps => phaseValue (p := p) (q := q)
        (fun k => (steps.add k).mod d) (fun k => (steps.add k).mod d)
      have every : ∀ {f : Nat → Nat} {e : Nat}, PeriodicFrom f Nat.zero d →
          Arithmetic.Dvd d e → PeriodicFrom f Nat.zero e := fun h divides =>
        h.multiple (Nat.le_refl Nat.zero) divides
      have restP := every (rest_periodic d t) pDiv
      have restQ := every (rest_periodic d t) qDiv
      let Account := fun (n : Nat) (y : Phase p q) => Exists (fun steps : Nat =>
        And (Nat.le ((steps.mul extra).add (left y)) ((d.mul n).add (left start)))
          (And (Eq (turn steps y) (turn Nat.zero start))
            (Or (Nat.lt Nat.zero steps)
              (WeightedWalk only origin n (commonOriginPhase p q hp y)))))
      have account : ∀ {n y}, WeightedWalk edge start n y → Account n y := fun path =>
        WeightedWalk.rec (motive := fun n y _ => Account n y)
          (Exists.intro Nat.zero (And.intro
            (Nat.le_of_eq (congrArg (fun m : Nat => m.add (left start)) (Nat.zero_mul extra)))
            (And.intro rfl (Or.inr WeightedWalk.nil))))
          (fun {n _ _ w} _ link ih => ih.elim (fun steps ih =>
            (edge_kind hp hq observed slack link).elim
              (fun free => Exists.intro steps (And.intro
                (Eq.subst (motive := fun m : Nat => Nat.le ((steps.mul extra).add m)
                    ((d.mul (n.add w)).add (left start))) (free.right _ restP restQ)
                  (Nat.le_trans ih.left (Nat.add_le_add_right
                    (Nat.mul_le_mul_left d (Nat.le_add_right n w)) (left start))))
                (And.intro ((free.right _ (every (count_periodic d steps) pDiv)
                    (every (count_periodic d steps) qDiv)).symm.trans ih.right.left)
                  (ih.right.right.elim Or.inl (fun walk => Or.inr (free.left _ _ walk))))))
              (fun ring => ring.elim (fun k hk =>
                have values := hk.right _ restP restQ
                have before := hk.right _ (every (count_periodic d steps) pDiv)
                  (every (count_periodic d steps) qDiv)
                have after := hk.right _ (every (count_periodic d steps.succ) pDiv)
                  (every (count_periodic d steps.succ) qDiv)
                have cost := add_cost
                  (Eq.subst (motive := fun m : Nat => Nat.le ((steps.mul extra).add m)
                    ((d.mul n).add (left start))) values.left ih.left)
                  (rest_step (e := extra) hd k)
                Exists.intro steps.succ (And.intro
                  (Eq.mpr (Eq.map₂ (fun a b : Nat => Nat.le a (b.add (left start)))
                    (Eq.map₂ Nat.add (Nat.succ_mul steps extra) values.right)
                    ((congrArg (fun w : Nat => d.mul (n.add w)) hk.left).trans
                      (Nat.mul_add d n (slack k)))) cost)
                  (And.intro
                    (after.right.trans ((congrArg (fun m : Nat => m.mod d)
                      (Nat.succ_add steps k)).trans (before.left.symm.trans ih.right.left)))
                    (Or.inl (Nat.succ_pos steps)))))))) path
      have lower : ∀ n, WeightedWalk edge start n finish → Nat.le (Nat.min extra bound) n :=
        fun n path => (account path).elim (fun steps found => found.right.right.elim
          (fun some =>
            have same : Eq (left finish) (left start) :=
              (phaseValue_left hp _ restP tick).trans (phaseValue_right hq _ restQ tick).symm
            have paid : Nat.le (steps.mul extra) (d.mul n) := Nat.le_of_add_le_add_right
              (Eq.subst (motive := fun m : Nat => Nat.le ((steps.mul extra).add m)
                ((d.mul n).add (left start))) same found.left)
            have around : Eq ((steps.add tick).mod d) (tick.mod d) :=
              (phaseValue_left hp _ (every (count_periodic d steps) pDiv) tick).symm.trans
                (found.right.left.trans
                  ((phaseValue_right hq _ (every (count_periodic d Nat.zero) qDiv) tick).trans
                    (congrArg (fun m : Nat => m.mod d) (Nat.zero_add tick))))
            have divides : Arithmetic.Dvd d steps := Nat.dvd_iff_mod_eq_zero.mpr
              ((congrArg (fun m : Nat => m.mod d) (Nat.add_sub_cancel steps tick).symm).trans
                (Nat.sub_mod_eq_zero_of_mod_eq around))
            divides.elim (fun rounds hr =>
              have positive : Nat.lt Nat.zero rounds := Nat.pos_of_ne_zero (fun zero =>
                Nat.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero)
                  (hr.trans (congrArg d.mul zero)) some))
              Nat.le_trans (Nat.min_le_left extra bound) (Nat.le_trans
                (Nat.le_mul_of_pos_left extra positive)
                (Nat.le_of_mul_le_mul_left (Eq.subst (motive := fun m : Nat => Nat.le m (d.mul n))
                  ((congrArg (fun m : Nat => m.mul extra) hr).trans
                    (Nat.mul_assoc d rounds extra)) paid) hd))))
          (fun walk => Nat.le_trans (Nat.min_le_right extra bound)
            (h.right n (walk.reverse (origin_symm hp hq observed)))))
      have upper := lift_back hp hq observed slack h.left
      (exists_least_walk samePhase (allPhases p q) mem_allPhases
        (rateLimited_improve hp hq observed slack slack) upper).elim (fun dist best =>
          Exists.intro (dist finish) (And.intro best.right.right.left
            (And.intro best.right.right.right (And.intro
              (lower _ best.right.right.left) (best.right.right.right _ upper)))))))))

end Omega.Computability.ArchivePeriod
