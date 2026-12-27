/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.CountedWalks
public import OmegaInit.Data.Nat.MinMax
import all OmegaInit.Core
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Clocks with a prescribed mean are bounded by the observations alone once the mean is large. The
bound of the observations is the least weight of a walk in the graph of observed pairs with one
vertex for both initial phases. A walk with an edge between neighbouring phases costs at least the
mean excess, which gives a sufficient mean in the first two statements below. The last statement
describes the exact threshold when the denominator of the mean divides both periods.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.ImprovingEdge (Improvable improve_family or_both)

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

/-- Observed pairs can be read in both directions. -/
theorem weightedOrigin_symm (x y : Phase p q) (w : Nat)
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
      (fun _ hk => weightedOrigin_symm hp hq cap _ _ _ (origin_forward hp hq cap hk))
      d)).elim Or.inl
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
  connected_of_window (weightedOrigin_symm hp hq cap) hp hq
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

/-- Every phase is kept, or it is the right initial phase and becomes the left one. -/
theorem commonOriginPhase_cases (v : Phase p q) : Or (Eq (commonOriginPhase p q hp v) v)
    (And (Eq v (rightAt p q hq Nat.zero))
      (Eq (commonOriginPhase p q hp v) (leftAt p q hp Nat.zero))) :=
  Sum.rec (motive := fun v => Or (Eq (commonOriginPhase p q hp v) v)
      (And (Eq v (rightAt p q hq Nat.zero))
        (Eq (commonOriginPhase p q hp v) (leftAt p q hp Nat.zero)))) (fun _ => Or.inl rfl)
    (fun j => (@Decidable.em _ (Nat.decEq j.val Nat.zero)).elim
      (fun h => Or.inr (And.intro
        (congrArg Sum.inr (Fin.eq_of_val_eq (h.trans (Nat.zero_mod q).symm))) (ite_eq_left h)))
      (fun h => Or.inl (ite_eq_right h))) v

/-! ### Between the two graphs -/

private theorem origin_links (v : Phase p q) :
    let edge := ObservationOnlyEdge p q hp hq cap
    And (WeightedWalk edge v Nat.zero (commonOriginPhase p q hp v))
      (WeightedWalk edge (commonOriginPhase p q hp v) Nat.zero v) :=
  let edge := ObservationOnlyEdge p q hp hq cap
  let Goal := fun v w : Phase p q =>
    And (WeightedWalk edge v Nat.zero w) (WeightedWalk edge w Nat.zero v)
  (commonOriginPhase_cases hp hq v).elim
    (fun same => Eq.subst (motive := Goal v) same.symm
      (And.intro WeightedWalk.nil WeightedWalk.nil))
    (fun moved => Eq.mpr (Eq.map₂ Goal moved.left moved.right) (And.intro
      (WeightedWalk.single (Or.inr (Or.inr (And.intro rfl (And.intro rfl rfl)))))
      (WeightedWalk.single (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl)))))))

/-- A walk of observations stays one of the same weight when the initial phases are joined. -/
theorem observationOnly_to_origin {x y : Phase p q} {n : Nat}
    (path : WeightedWalk (ObservationOnlyEdge p q hp hq cap) x n y) :
    WeightedWalk (WeightedOriginEdge p q hp hq cap) (commonOriginPhase p q hp x) n
      (commonOriginPhase p q hp y) :=
  let c := commonOriginPhase p q hp
  let edge := WeightedOriginEdge p q hp hq cap
  have joined : Eq (c (leftAt p q hp Nat.zero)) (c (rightAt p q hq Nat.zero)) :=
    (origin_right hp hq).symm
  WeightedWalk.rec (motive := fun n y _ => WeightedWalk edge (c x) n (c y)) WeightedWalk.nil
    (fun {n x' y' _} _ link ih =>
      have stay : ∀ {w}, Eq (c x') (c y') → Eq w Nat.zero →
          WeightedWalk edge (c x) (n.add w) (c y') := fun same none =>
        Eq.mp (Eq.map₂ (fun (w : Nat) v => WeightedWalk edge (c x) (n.add w) v) none.symm same) ih
      link.elim
        (fun h => h.elim (fun k h => ih.snoc (Exists.intro k (And.intro h.left (And.intro
          h.right.left (h.right.right.elim
            (fun e => Or.inl (And.intro (congrArg c e.left) (congrArg c e.right)))
            (fun e => Or.inr (And.intro (congrArg c e.left) (congrArg c e.right)))))))))
        (fun h => h.elim
          (fun e => stay ((congrArg c e.left).trans (joined.trans (congrArg c e.right.left).symm))
            e.right.right)
          (fun e => stay ((congrArg c e.left).trans
            (joined.symm.trans (congrArg c e.right.left).symm)) e.right.right))) path

/-- A walk between joined phases gives a walk of observations of the same weight. -/
theorem origin_to_observationOnly {x y : Phase p q} {n : Nat}
    (path : WeightedWalk (WeightedOriginEdge p q hp hq cap) (commonOriginPhase p q hp x) n
      (commonOriginPhase p q hp y)) : WeightedWalk (ObservationOnlyEdge p q hp hq cap) x n y :=
  let c := commonOriginPhase p q hp
  let edge := ObservationOnlyEdge p q hp hq cap
  have around : ∀ {u v w}, WeightedWalk edge u w v → WeightedWalk edge (c u) w (c v) :=
    fun {u v w} walk => Eq.subst (motive := fun w => WeightedWalk edge (c u) w (c v))
      (Nat.zero_add w) (((origin_links hp hq cap u).right.append walk).append
        (origin_links hp hq cap v).left)
  have inner : ∀ {v}, WeightedWalk (WeightedOriginEdge p q hp hq cap) (c x) n v →
      WeightedWalk edge (c x) n v := fun walk =>
    WeightedWalk.rec (motive := fun n v _ => WeightedWalk edge (c x) n v) WeightedWalk.nil
      (fun {_ a b _} _ link ih => ih.append (link.elim (fun k h =>
        have pair : edge (leftAt p q hp k) (rightAt p q hq k) (cap k) := Or.inl
          (Exists.intro k (And.intro h.left (And.intro rfl (Or.inl (And.intro rfl rfl)))))
        Eq.subst (motive := fun w => WeightedWalk edge a w b) h.right.left.symm
          (h.right.right.elim
            (fun e => Eq.mpr (Eq.map₂ (fun a b => WeightedWalk edge a (cap k) b) e.left e.right)
              (around (WeightedWalk.single pair)))
            (fun e => Eq.mpr (Eq.map₂ (fun a b => WeightedWalk edge a (cap k) b) e.right e.left)
              (around (WeightedWalk.single
                (observationOnly_symm hp hq cap _ _ _ pair)))))))) walk
  Eq.subst (motive := fun w => WeightedWalk edge x w y) (Nat.zero_add n)
    (((origin_links hp hq cap x).left.append (inner path)).append (origin_links hp hq cap y).right)

/-- The two graphs of observations give the same bound. -/
private theorem same_bound {tick bound : Nat}
    (h : And (WeightedWalk (WeightedOriginEdge p q hp hq cap)
        (commonOriginPhase p q hp (leftAt p q hp tick)) bound
        (commonOriginPhase p q hp (rightAt p q hq tick)))
      (∀ n, WeightedWalk (WeightedOriginEdge p q hp hq cap)
        (commonOriginPhase p q hp (leftAt p q hp tick)) n
        (commonOriginPhase p q hp (rightAt p q hq tick)) → Nat.le bound n)) :
    let only := ObservationOnlyEdge p q hp hq cap
    And (WeightedWalk only (rightAt p q hq tick) bound (leftAt p q hp tick))
      (∀ n, WeightedWalk only (rightAt p q hq tick) n (leftAt p q hp tick) → Nat.le bound n) :=
  have symm := weightedOrigin_symm hp hq cap
  And.intro (origin_to_observationOnly hp hq cap (h.left.reverse symm))
    (fun n path => h.right n ((observationOnly_to_origin hp hq cap path).reverse symm))

end Origin

/-! ### A large mean -/

/-- **A sufficient mean.** The least weight `bound` of a walk of observed pairs between the phases
of a tick is also the least weight for a prescribed mean `t / d` if this mean is at least
`bound + 1`. When `d` divides both periods this least weight is the exact gap, by
`fixed_rate_clock_gap_exact`. A smaller mean may suffice as well. -/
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
  let only := ObservationOnlyEdge p q hp hq observed
  let start := rightAt p q hq tick
  (origin_least hp hq observed tick).elim (fun bound h => Exists.intro bound
    (And.intro h.left (And.intro h.right (fun d t hd rate =>
      let slack := fixedRateSlack d t
      let limited := RateLimitedEdge p q hp hq observed slack slack
      have alone := same_bound hp hq observed h
      have split : ∀ {n y}, WeightedWalk limited start n y →
          Or (Nat.le bound n) (WeightedWalk only start n y) :=
        fun path => WeightedWalk.rec (motive := fun n y _ =>
            Or (Nat.le bound n) (WeightedWalk only start n y))
          (Or.inr WeightedWalk.nil)
          (fun {n _ _ w} _ link ih => ih.elim
            (fun large => Or.inl (Nat.le_trans large (Nat.le_add_right n w)))
            (fun walk =>
              have step : ∀ k, Eq w (slack k) → Nat.le bound (n.add w) := fun k hw =>
                Nat.le_trans (Eq.subst (motive := Nat.le bound) hw.symm
                  (meanFloor_succ hd rate k).right) (Nat.le_add_left w n)
              link.elim (fun h => Or.inr (walk.snoc (Or.inl h)))
                (fun h => h.elim (fun h => Or.inr (walk.snoc (Or.inr (Or.inl h))))
                  (fun h => h.elim (fun h => Or.inr (walk.snoc (Or.inr (Or.inr h))))
                    (fun h => Or.inl (h.elim
                      (fun h => h.elim (fun k h => step k h.right.right.right))
                      (fun h => h.elim (fun k h => step k h.right.right.right)))))))) path
      And.intro (observationOnly_lift hp hq observed slack slack alone.left)
        (fun n path => (split path).elim (fun large => large) (alone.right n))))))

/-! ### Periods divisible by the denominator -/

private theorem blocks_pos {p q d : Nat} (hp : Nat.lt Nat.zero p) (pDiv : Arithmetic.Dvd d p)
    (qDiv : Arithmetic.Dvd d q) : Nat.lt Nat.zero ((Nat.gcd p q).div d) :=
  Nat.pos_of_ne_zero (fun none => Nat.ne_of_gt (Nat.gcd_pos_of_pos_left q hp)
    ((Nat.div_mul_cancel (Nat.dvd_gcd pDiv qDiv)).symm.trans
      ((congrArg (fun n : Nat => n.mul d) none).trans (Nat.zero_mul d))))

/-- **Bounds for the exact gap.** Let `d` divide both periods. For the mean `(d + extra) / d`
the exact gap is at least the smaller of `extra` and the bound of the observations, and it never
exceeds this bound. So `extra` at least this bound is sufficient for equality;
`fixed_rate_clock_gap_threshold_exact` describes the least such `extra`. -/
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
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  (origin_least hp hq observed tick).elim (fun bound h => Exists.intro bound
    (And.intro h.left (And.intro h.right (fun extra =>
      let slack := fixedRateSlack d (d.add extra)
      let edge := RateLimitedEdge p q hp hq observed slack slack
      have alone := same_bound hp hq observed h
      have blocks : Nat.lt Nat.zero ((Nat.gcd p q).div d) :=
        blocks_pos hp pDiv qDiv
      have lower : ∀ n, WeightedWalk edge start n finish → Nat.le (Nat.min extra bound) n :=
        fun _ path =>
          (fixed_rate_walk_lower hp hq hd pDiv qDiv observed extra tick alone.right path).elim
            (Nat.le_trans (Nat.min_le_right extra bound))
            (fun h => Nat.le_trans (Nat.min_le_left extra bound)
              (Nat.le_trans (Nat.le_mul_of_pos_left extra blocks) h))
      have upper := observationOnly_lift hp hq observed slack slack alone.left
      (exists_least_walk samePhase (allPhases p q) mem_allPhases
        (rateLimited_improve hp hq observed slack slack) upper).elim (fun dist best =>
          Exists.intro (dist finish) (And.intro best.right.right.left
            (And.intro best.right.right.right (And.intro
              (lower _ best.right.right.left) (best.right.right.right _ upper)))))))))

private theorem least_or_none {P : Nat → Prop} (decide : ∀ e, Or (P e) (Not (P e))) (m : Nat) :
    Or (∀ e, Nat.lt e m → Not (P e))
      (Exists (fun t => And (P t) (∀ e, Nat.lt e t → Not (P e)))) :=
  Nat.rec (motive := fun m => Or (∀ e, Nat.lt e m → Not (P e))
      (Exists (fun t => And (P t) (∀ e, Nat.lt e t → Not (P e)))))
    (Or.inl (fun e h => False.elim (Nat.not_lt_zero e h)))
    (fun m ih => ih.elim
      (fun none => (decide m).elim (fun h => Or.inr (Exists.intro m (And.intro h none)))
        (fun h => Or.inl (fun e he => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he)).elim (none e)
          (fun same => Eq.subst (motive := fun e => Not (P e)) same.symm h))))
      Or.inr) m

/-- **The exact threshold.** Let `d` divide both periods, and let `bound` be the least cost of the
observations between the phases of a tick. There is a least excess `threshold` such that the mean
`(d + extra) / d` gives the gap `bound` exactly when `threshold ≤ extra`. This happens exactly
when every walk with `gcd p q * rounds` steps between neighbouring phases, weighted with
`(gcd p q / d) * extra` for each round, costs at least `bound`. In particular
`bound ≤ (gcd p q / d) * extra` is sufficient. -/
theorem fixed_rate_clock_gap_threshold_exact
    (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) (d : Nat)
    (hd : Nat.lt Nat.zero d) (pDiv : Arithmetic.Dvd d p) (qDiv : Arithmetic.Dvd d q)
    (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let only := ObservationOnlyEdge p q hp hq observed
    let blocks := (Nat.gcd p q).div d
    Exists (fun bound => Exists (fun threshold =>
      And (WeightedWalk only start bound finish)
      (And (∀ n, WeightedWalk only start n finish → Nat.le bound n)
      (And (∀ extra, Nat.le bound (blocks.mul extra) → Nat.le threshold extra)
        (∀ extra,
          let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
            (fixedRateSlack d (d.add extra))
          And (Iff (Nat.le threshold extra) (And (WeightedWalk edge start bound finish)
              (∀ n, WeightedWalk edge start n finish → Nat.le bound n)))
            (Iff (Nat.le threshold extra) (∀ rounds cost, CountedWalk only (RingEdge p q hp hq)
              start ((Nat.gcd p q).mul rounds) cost finish →
                Nat.le bound (cost.add ((blocks.mul rounds).mul extra))))))))) :=
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  let only := ObservationOnlyEdge p q hp hq observed
  let blocks := (Nat.gcd p q).div d
  let edge := fun extra => RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
    (fixedRateSlack d (d.add extra))
  (origin_least hp hq observed tick).elim (fun bound h =>
    have alone := same_bound hp hq observed h
    let P := fun extra => ∀ n, WeightedWalk (edge extra) start n finish → Nat.le bound n
    let Q := fun extra : Nat => ∀ rounds cost, CountedWalk only (RingEdge p q hp hq) start
      ((Nat.gcd p q).mul rounds) cost finish →
        Nat.le bound (cost.add ((blocks.mul rounds).mul extra))
    have weights := fixed_rate_walk_iff_counted hp hq hd pDiv qDiv observed
    have criterion : ∀ extra, Iff (P extra) (Q extra) := fun extra => Iff.intro
      (fun h rounds cost path => h _ ((weights extra tick _).mpr
        (Exists.intro rounds (Exists.intro cost (And.intro path rfl)))))
      (fun h n path => ((weights extra tick n).mp path).elim (fun rounds found =>
        found.elim (fun cost found =>
          Eq.subst (motive := Nat.le bound) found.right.symm (h rounds cost found.left))))
    have grows : ∀ {e e'}, Nat.le e e' → P e → P e' := fun {e e'} le h =>
      (criterion e').mpr (fun rounds cost path => Nat.le_trans ((criterion e).mp h rounds cost path)
        (Nat.add_le_add_left (Nat.mul_le_mul_left (blocks.mul rounds) le) cost))
    have present : ∀ extra, WeightedWalk (edge extra) start bound finish := fun _ =>
      observationOnly_lift hp hq observed _ _ alone.left
    have decide : ∀ extra, Or (P extra) (Not (P extra)) := fun extra =>
      (exists_least_walk samePhase (allPhases p q) mem_allPhases
        (rateLimited_improve hp hq observed _ _) (present extra)).elim (fun dist best =>
          (Nat.lt_or_ge (dist finish) bound).elim
            (fun small => Or.inr (fun h => Nat.lt_irrefl _
              (Nat.lt_of_lt_of_le small (h _ best.right.right.left))))
            (fun large => Or.inl (fun n path =>
              Nat.le_trans large (best.right.right.right n path))))
    have sufficient : ∀ extra, Nat.le bound (blocks.mul extra) → P extra :=
      fun extra enough _ path =>
      (fixed_rate_walk_lower hp hq hd pDiv qDiv observed extra tick alone.right path).elim
        (fun h => h) (Nat.le_trans enough)
    have positive : Nat.lt Nat.zero blocks :=
      blocks_pos hp pDiv qDiv
    have found : Exists (fun t => And (P t) (∀ e, Nat.lt e t → Not (P e))) :=
      (least_or_none decide bound.succ).elim
        (fun none => False.elim (none bound (Nat.lt_succ_self bound)
          (sufficient bound (Nat.le_mul_of_pos_left bound positive))))
        (fun some => some)
    found.elim (fun threshold least =>
      have exact_ : ∀ extra, Iff (Nat.le threshold extra) (P extra) := fun extra => Iff.intro
        (fun le => grows le least.left) (fun h => (Nat.lt_or_ge extra threshold).elim
          (fun small => False.elim (least.right extra small h)) (fun large => large))
      Exists.intro bound (Exists.intro threshold (And.intro alone.left (And.intro alone.right
        (And.intro (fun extra enough => (exact_ extra).mpr (sufficient extra enough))
          (fun extra => And.intro
            (Iff.intro (fun le => And.intro (present extra) ((exact_ extra).mp le))
              (fun h => (exact_ extra).mpr h.right))
            ((exact_ extra).trans (criterion extra)))))))))

end Omega.Computability.ArchivePeriod
