/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchivePeriod.Threshold
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import all OmegaMath.Computability.ArchiveClockFractionalMean
public import OmegaMath.Computability.ArchiveClockGapGrowth
public import OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockObservationThreshold

/-! Omega original.

Swapping the clocks exchanges the two directed bounds. Their maximum
controls the absolute gap, and the larger of the two critical numerators
gives the first mean at which both directions reach the observation bound.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private theorem rateLimitedEdge_swap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observations left right : Nat → Nat) {a b : Phase p q} {weight : Nat}
    (edge : RateLimitedEdge p q hp hq observations left right a b weight) :
    RateLimitedEdge q p hq hp observations right left a.swap b.swap weight := by
  rcases edge with observation | originLR | originRL | leftStep | rightStep
  · obtain ⟨tick, known, rfl, direction⟩ := observation
    have within : tick < q + p - q.gcd p := by simpa [Nat.add_comm, Nat.gcd_comm] using known
    rcases direction with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨tick, within, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨tick, within, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := originLR
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · obtain ⟨rfl, rfl, rfl⟩ := originRL
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨k, known, rfl, rfl, rfl⟩ := leftStep
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, known, rfl, rfl, rfl⟩)))
  · obtain ⟨k, known, rfl, rfl, rfl⟩ := rightStep
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, known, rfl, rfl, rfl⟩)))

private theorem weightedRateLimited_swap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (obs left right : Nat → Nat) {a b : Phase p q} {weight : Nat}
    (walk : WeightedWalk (RateLimitedEdge p q hp hq obs left right) a weight b) :
    WeightedWalk (RateLimitedEdge q p hq hp obs right left) a.swap weight b.swap :=
  walk.mapVertices Sum.swap (fun _ _ _ => rateLimitedEdge_swap p q hp hq obs left right)

/-- The maximum of the two exact directed gaps has the same uniform bound
on its growth as either directed gap. -/
theorem rationalGap_excess_sharp_upper_both (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d e shift : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (obs : Nat → Nat) (tick rlLow rlHigh lrLow lrHigh : Nat) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let edge (extra : Nat) := RateLimitedEdge p q hp hq obs
      (fixedRateSlack d (d + extra)) (fixedRateSlack d (d + extra))
    let g := p.gcd q
    let increase := (((p + q - 2) / g) * g / d) * shift
    WeightedWalk (edge e) a rlLow b →
    (∀ w, WeightedWalk (edge (e + shift)) a w b → rlHigh ≤ w) →
    WeightedWalk (edge e) b lrLow a →
    (∀ w, WeightedWalk (edge (e + shift)) b w a → lrHigh ≤ w) →
    max rlHigh lrHigh ≤ max rlLow lrLow + increase := by
  dsimp only
  intro rlPath rlMin lrPath lrMin
  have forward := rationalGap_excess_sharp_upper p q hp hq d e shift hd pd qd obs
    tick rlLow rlHigh rlPath rlMin
  have backward := rationalGap_excess_sharp_upper q p hq hp d e shift hd qd pd obs
    tick lrLow lrHigh (weightedRateLimited_swap p q hp hq obs _ _ lrPath)
    (fun w path => lrMin w (weightedRateLimited_swap q p hq hp obs _ _ path))
  have aligned : lrHigh ≤ lrLow + ((p + q - 2) / p.gcd q * p.gcd q / d) * shift := by
    simpa only [Nat.gcd_comm q p, Nat.add_comm q p] using backward
  exact Nat.max_le.mpr ⟨Nat.le_trans forward (Nat.add_le_add_right (Nat.le_max_left _ _) _),
    Nat.le_trans aligned (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩

private theorem observationOnly_swap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (obs : Nat → Nat) {a b : Phase p q} {w : Nat}
    (link : ObservationOnlyEdge p q hp hq obs a b w) :
    ObservationOnlyEdge q p hq hp obs a.swap b.swap w := by
  rcases link with ⟨k, early, rfl, direction⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have within : k < q + p - q.gcd p := by simpa [Nat.add_comm, Nat.gcd_comm] using early
    rcases direction with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨k, within, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨k, within, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem observationOnly_symm (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (obs : Nat → Nat) {a b : Phase p q} {w : Nat}
    (link : ObservationOnlyEdge p q hp hq obs a b w) :
    ObservationOnlyEdge p q hp hq obs b a w := by
  rcases link with ⟨k, early, rfl, direction⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨k, early, rfl, direction.symm⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem observationRationalThreshold_bound (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (obs : Nat → Nat) (tick bound extra : Nat)
    (found : observationRationalThreshold p q hp hq d obs tick = some (bound, extra)) :
    let edge := ObservationOnlyEdge p q hp hq (fun k => d * obs k)
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    WeightedWalk edge a (d * bound) b ∧ (∀ w, WeightedWalk edge a w b → d * bound ≤ w) := by
  dsimp only
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let cap := fun k => d * obs k
  let cost := observationDistance p q hp hq cap
  have spec := observationDistance_exact p q hp hq cap a b
  change (cost a b).map _ = _ at found
  obtain ⟨weight, stored, equal⟩ := Option.map_eq_some_iff.mp found
  have path := spec.1 weight stored
  obtain ⟨raw, rfl⟩ := scaledObservationWeight_dvd p q hp hq d obs path
  have boundEq := congrArg Prod.fst equal
  dsimp only at boundEq
  rw [Nat.mul_div_cancel_left _ hd] at boundEq
  subst raw
  exact ⟨path, fun w route => by
    obtain ⟨best, computed, lower⟩ := spec.2 w route
    change cost a b = some best at computed
    rw [stored] at computed
    simpa only [Option.some.inj computed] using lower⟩

/-- Running the threshold computation with the clocks in both orders gives
one observation bound and the two critical excess numerators. Both directions
reach that bound precisely at and above the larger numerator. -/
theorem observationRationalThreshold_both_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q) (obs : Nat → Nat) (tick : Nat) :
    ∃ bound toLeft toRight,
      observationRationalThreshold p q hp hq d obs tick = some (bound, toLeft) ∧
      observationRationalThreshold q p hq hp d obs tick = some (bound, toRight) ∧
      ∀ extra,
        let a := rightAt p q hq tick
        let b := leftAt p q hp tick
        let slack := fixedRateSlack d (d + extra)
        let edge := RateLimitedEdge p q hp hq obs slack slack
        let shortest (x y : Phase p q) :=
          WeightedWalk edge x bound y ∧ ∀ w, WeightedWalk edge x w y → bound ≤ w
        max toLeft toRight ≤ extra ↔ shortest a b ∧ shortest b a := by
  obtain ⟨u, toLeft, leftFound, leftSpec⟩ := observationRationalThreshold_exact p q hp hq d hd pd qd obs tick
  obtain ⟨v, toRight, rightFound, rightSpec⟩ := observationRationalThreshold_exact q p hq hp d hd qd pd obs tick
  let cap := fun k => d * obs k
  have leftBound := observationRationalThreshold_bound p q hp hq d hd obs tick u toLeft leftFound
  have rightBound := observationRationalThreshold_bound q p hq hp d hd obs tick v toRight rightFound
  have costEq : u = v := by
    have leftSymm (a b : Phase p q) (w : Nat) := @observationOnly_symm p q hp hq cap a b w
    have rightSymm (a b : Phase q p) (w : Nat) := @observationOnly_symm q p hq hp cap a b w
    have toSwapped := (leftBound.1.flipDirection leftSymm)
      |>.mapVertices Sum.swap (fun a b w => @observationOnly_swap p q hp hq cap a b w)
    have fromSwapped := (rightBound.1.flipDirection rightSymm)
      |>.mapVertices Sum.swap (fun a b w => @observationOnly_swap q p hq hp cap a b w)
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (leftBound.2 _ fromSwapped) hd)
      (Nat.le_of_mul_le_mul_left (rightBound.2 _ toSwapped) hd)
  subst v
  refine ⟨u, toLeft, toRight, leftFound, rightFound, ?_⟩
  intro extra
  have leftExact := leftSpec extra
  have rightExact := rightSpec extra
  dsimp only at leftExact rightExact
  dsimp only
  rw [Nat.max_le, leftExact, rightExact]
  constructor
  · rintro ⟨left, right, least⟩
    exact ⟨left, weightedRateLimited_swap q p hq hp obs _ _ right,
      fun w path => least w (weightedRateLimited_swap p q hp hq obs _ _ path)⟩
  · rintro ⟨left, right, least⟩
    exact ⟨left, weightedRateLimited_swap p q hp hq obs _ _ right,
      fun w path => least w (weightedRateLimited_swap q p hq hp obs _ _ path)⟩

private theorem strict_walk_iff {V : Type} {edge : V → V → Nat → Prop}
    {a b : V} {n : Nat} : ArchivePeriod.WeightedWalk edge a n b ↔ WeightedWalk edge a n b := by
  constructor
  · intro path
    induction path with
    | nil => exact .nil
    | snoc _ link ih => exact .snoc ih link
  · intro path
    induction path with
    | nil => exact .nil
    | snoc _ link ih => exact .snoc ih link

/-- The finite relaxation and the scaled distance table return the same pair. Compare
their least costs at a common sufficient excess, then compare the two first excesses. -/
theorem observationRationalThreshold_eq_strict (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q) (obs : Nat → Nat) (tick : Nat) :
    observationRationalThreshold p q hp hq d obs tick =
      ArchivePeriod.observationRationalThreshold p q hp hq d obs tick := by
  obtain ⟨u,s,left,hs⟩ := observationRationalThreshold_exact p q hp hq d hd pd qd obs tick
  obtain ⟨v,t,right,_,_,_,ht⟩ :=
    ArchivePeriod.observationRationalThreshold_exact p q hp hq d hd pd qd obs tick
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let edge (e : Nat) := RateLimitedEdge p q hp hq obs
    (fixedRateSlack d (d + e)) (fixedRateSlack d (d + e))
  have other (e : Nat) : t ≤ e ↔ WeightedWalk (edge e) a v b ∧
      ∀ n, WeightedWalk (edge e) a n b → v ≤ n := by
    refine (ht e).1.trans ⟨?_, ?_⟩
    · exact fun h => ⟨strict_walk_iff.mp h.1, fun n path => h.2 n (strict_walk_iff.mpr path)⟩
    · exact fun h => ⟨strict_walk_iff.mpr h.1, fun n path => h.2 n (strict_walk_iff.mp path)⟩
  have l := (hs _).mp (Nat.le_max_left s t)
  have r := (other _).mp (Nat.le_max_right s t)
  have same : u = v := Nat.le_antisymm (l.2 _ r.1) (r.2 _ l.1)
  subst v
  have equal := Nat.le_antisymm ((hs t).mpr ((other t).mp (Nat.le_refl _)))
    ((other s).mpr ((hs s).mp (Nat.le_refl _)))
  rw [left, right, equal]

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
