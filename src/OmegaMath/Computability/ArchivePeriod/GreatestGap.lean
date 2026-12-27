/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.FixedRateSaturation
import all OmegaInit.Core
import all OmegaInit.Prelude
import OmegaInit.Data.Int.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The greatest signed gap of two clocks with a common mean charge, in both directions. The two
directions have the same bound from the observations. Each has its own least mean from which this
bound is reached.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.FiniteOrbit (orbit)

/-- Two clocks that run on the same action, with positive charges, the periods `p` and `q` and the
mean charge `t / d`. At every step `k` below `p + q - gcd p q` their accumulated charges differ by
at most `observed k`. -/
def AdmissibleClocks {S : Type} (p q d t : Nat) (observed : Nat → Nat) (step : S → S)
    (charge : S → Int) (l r : S) : Prop :=
  And (∀ state, Int.lt Int.zero (charge state))
    (And (Eq (orbit step l p) l) (And (Eq (orbit step r q) r)
    (And (Eq (clockPrefixCharge step charge l p) (Int.ofNat ((p.mul t).div d)))
    (And (Eq (clockPrefixCharge step charge r q) (Int.ofNat ((q.mul t).div d)))
      (∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
        Nat.le (clockPrefixGap step charge l r k).natAbs (observed k))))))

/-- The number `value` is the greatest difference, at the given step, of the accumulated charge of
the clock with period `p` and that of the clock with period `q`, over all admissible clocks. -/
def IsGreatestGap (p q d t : Nat) (observed : Nat → Nat) (tick : Nat) (value : Int) : Prop :=
  And (∀ (S : Type) (step : S → S) (charge : S → Int) (l r : S),
      AdmissibleClocks p q d t observed step charge l r →
      (clockPrefixGap step charge l r tick).le value)
    (Exists (fun S : Type => Exists (fun step : S → S => Exists (fun charge : S → Int =>
      Exists (fun l : S => Exists (fun r : S =>
        And (AdmissibleClocks p q d t observed step charge l r)
          (Eq (clockPrefixGap step charge l r tick) value)))))))

section Least
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) {d t : Nat}
  (hd : Nat.lt Nat.zero d) (rate : Nat.le d t) (pDiv : Arithmetic.Dvd d p)
  (qDiv : Arithmetic.Dvd d q) (observed : Nat → Nat) (tick : Nat)

include hd rate pDiv qDiv

/-- The greatest gap exists and is the least weight of a walk from the right to the left phase. -/
theorem exists_greatest_gap : Exists (fun cost : Nat =>
    And (IsGreatestGap p q d t observed tick (Int.ofNat cost))
      (And (WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d t)
          (fixedRateSlack d t)) (rightAt p q hq tick) cost (leftAt p q hp tick))
        (∀ n, WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d t)
          (fixedRateSlack d t)) (rightAt p q hq tick) n (leftAt p q hp tick) →
            Nat.le cost n))) :=
  have both := fun S : Type => fixed_rate_clock_gap_exact (S := S) p q hp hq d t hd rate pDiv qDiv
    observed tick
  (both (TwoCycleStates p q)).elim (fun cost h => Exists.intro cost (And.intro
    (And.intro
      (fun S step charge l r a => (both S).elim (fun _ g => Int.le_trans
        (g.right.right.left step charge l r a.left a.right.left a.right.right.left
          a.right.right.right.left a.right.right.right.right.left
          a.right.right.right.right.right)
        (Int.ofNat_le.mpr (g.right.left cost h.left))))
      (h.right.right.right.elim (fun step h => h.elim (fun charge h => h.elim (fun l h =>
        h.elim (fun r h => Exists.intro (TwoCycleStates p q) (Exists.intro step
          (Exists.intro charge (Exists.intro l (Exists.intro r (And.intro
            (And.intro h.left (And.intro h.right.left (And.intro h.right.right.left
              (And.intro h.right.right.right.left (And.intro h.right.right.right.right.left
                h.right.right.right.right.right.left)))))
            h.right.right.right.right.right.right)))))))))))
    (And.intro h.left h.right.left)))

omit hd rate pDiv qDiv in
/-- There is at most one greatest gap. -/
theorem IsGreatestGap.unique {a b : Int} (h : IsGreatestGap p q d t observed tick a)
    (g : IsGreatestGap p q d t observed tick b) : Eq a b :=
  have below : ∀ {a b : Int}, IsGreatestGap p q d t observed tick a →
      IsGreatestGap p q d t observed tick b → a.le b := fun {_ b} h g =>
    h.right.elim (fun S h => h.elim (fun step h => h.elim (fun charge h => h.elim (fun l h =>
      h.elim (fun r h => Eq.subst (motive := fun z : Int => z.le b) h.right
        (g.left S step charge l r h.left))))))
  Int.le_antisymm (below h g) (below g h)

/-- A number is the greatest gap exactly when it is the least weight of a walk. -/
theorem greatest_gap_iff (bound : Nat) : Iff (IsGreatestGap p q d t observed tick
      (Int.ofNat bound))
    (And (WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d t)
        (fixedRateSlack d t)) (rightAt p q hq tick) bound (leftAt p q hp tick))
      (∀ n, WeightedWalk (RateLimitedEdge p q hp hq observed (fixedRateSlack d t)
        (fixedRateSlack d t)) (rightAt p q hq tick) n (leftAt p q hp tick) →
          Nat.le bound n)) :=
  let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
  let Least := fun cost : Nat => And (WeightedWalk edge (rightAt p q hq tick) cost
      (leftAt p q hp tick))
    (∀ n, WeightedWalk edge (rightAt p q hq tick) n (leftAt p q hp tick) → Nat.le cost n)
  (exists_greatest_gap hp hq hd rate pDiv qDiv observed tick).elim (fun _ h => Iff.intro
    (fun g => Eq.subst (motive := Least)
      (Int.ofNat_inj.mp (IsGreatestGap.unique observed tick h.left g)) h.right)
    (fun g => Eq.subst (motive := fun n => IsGreatestGap p q d t observed tick (Int.ofNat n))
      (Nat.le_antisymm (h.right.right _ g.left) (g.right _ h.right.left)) h.left))

end Least

section Exchange
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) (observed : Nat → Nat)

/-- The two cycles exchange their names. -/
private def exchange (v : Phase p q) : Phase q p :=
  Sum.rec (motive := fun _ => Phase q p) Sum.inr Sum.inl v

/-- A walk of observations from the right to the left phase, read backwards in the graph with the
exchanged cycles. -/
private theorem exchange_walk {tick n : Nat}
    (path : WeightedWalk (ObservationOnlyEdge p q hp hq observed) (rightAt p q hq tick) n
      (leftAt p q hp tick)) :
    WeightedWalk (ObservationOnlyEdge q p hq hp observed) (rightAt q p hp tick) n
      (leftAt q p hq tick) :=
  let edge := ObservationOnlyEdge q p hq hp observed
  have size : Eq ((p.add q).sub (Nat.gcd p q)) ((q.add p).sub (Nat.gcd q p)) :=
    Eq.map₂ Nat.sub (Nat.add_comm p q) (Nat.gcd_comm p q)
  have there : WeightedWalk edge (exchange (rightAt p q hq tick)) n
      (exchange (leftAt p q hp tick)) :=
    WeightedWalk.rec (motive := fun n y _ =>
        WeightedWalk edge (exchange (rightAt p q hq tick)) n (exchange y)) WeightedWalk.nil
      (fun _ link ih => ih.snoc (link.elim
        (fun h => Or.inl (h.elim (fun k h => Exists.intro k (And.intro
          (Eq.subst (motive := Nat.lt k) size h.left) (And.intro h.right.left
            (h.right.right.elim
              (fun e => Or.inr (And.intro (congrArg exchange e.right) (congrArg exchange e.left)))
              (fun e => Or.inl (And.intro (congrArg exchange e.right)
                (congrArg exchange e.left)))))))))
        (fun h => Or.inr (h.elim
          (fun e => Or.inr (And.intro (congrArg exchange e.left)
            (And.intro (congrArg exchange e.right.left) e.right.right)))
          (fun e => Or.inl (And.intro (congrArg exchange e.left)
            (And.intro (congrArg exchange e.right.left) e.right.right))))))) path
  there.reverse (observationOnly_symm hq hp observed)

/-- Clocks remain admissible when they exchange their names. -/
private theorem admissible_exchange {S : Type} {d t : Nat} {step : S → S} {charge : S → Int}
    {l r : S} (h : AdmissibleClocks p q d t observed step charge l r) :
    AdmissibleClocks q p d t observed step charge r l :=
  And.intro h.left (And.intro h.right.right.left (And.intro h.right.left
    (And.intro h.right.right.right.right.left (And.intro h.right.right.right.left
      (fun k hk => Eq.subst (motive := fun n : Nat => Nat.le n (observed k))
        ((Int.natAbs_neg _).symm.trans (congrArg Int.natAbs (Int.neg_sub _ _)))
        (h.right.right.right.right.right k (Eq.subst (motive := Nat.lt k)
          (Eq.map₂ Nat.sub (Nat.add_comm q p) (Nat.gcd_comm q p)) hk)))))))

private theorem natAbs_le_of_both {a b : Int} {n : Nat} (h : (a.sub b).le (Int.ofNat n))
    (g : (b.sub a).le (Int.ofNat n)) : Nat.le (a.sub b).natAbs n :=
  have add : ∀ {a b : Int}, (a.sub b).le (Int.ofNat n) → a.le (b.add (Int.ofNat n)) :=
    fun {a b} h => Eq.mp (Eq.map₂ (fun x y : Int => x.le y) (Int.sub_add_cancel a b)
      (Int.add_comm (Int.ofNat n) b)) (Int.add_le_add_right h b)
  natAbs_sub_le_iff.mpr (And.intro (add h) (add g))

end Exchange

/-- **The greatest gaps of two clocks in both directions.** Let `d` divide both periods. The
observations up to the step `p + q - gcd p q - 1` give one bound for the gap at the given step,
the least cost of a walk of observations between the two phases. For the mean charge
`(d + extra) / d` no gap exceeds this bound in either direction. The greatest value of the first
clock minus the second equals the bound exactly when `toLeft ≤ extra`, and the greatest value of
the second clock minus the first equals it exactly when `toRight ≤ extra`. Both hold when
`bound ≤ (gcd p q / d) * extra`; this is sufficient, and the thresholds can be smaller. -/
theorem clock_gap_thresholds_both_directions (p q : Nat) (hp : Nat.lt Nat.zero p)
    (hq : Nat.lt Nat.zero q) (d : Nat) (hd : Nat.lt Nat.zero d) (pDiv : Arithmetic.Dvd d p)
    (qDiv : Arithmetic.Dvd d q) (observed : Nat → Nat) (tick : Nat) :
    let only := ObservationOnlyEdge p q hp hq observed
    Exists (fun bound : Nat => Exists (fun toLeft : Nat => Exists (fun toRight : Nat =>
      And (WeightedWalk only (rightAt p q hq tick) bound (leftAt p q hp tick))
      (And (∀ n, WeightedWalk only (rightAt p q hq tick) n (leftAt p q hp tick) →
        Nat.le bound n)
      (And (∀ extra, Nat.le bound (((Nat.gcd p q).div d).mul extra) →
        And (Nat.le toLeft extra) (Nat.le toRight extra))
      (∀ extra, let t := d.add extra
        And (∀ (S : Type) (step : S → S) (charge : S → Int) (l r : S),
          AdmissibleClocks p q d t observed step charge l r →
          Nat.le (clockPrefixGap step charge l r tick).natAbs bound)
        (And (Iff (Nat.le toLeft extra) (IsGreatestGap p q d t observed tick (Int.ofNat bound)))
          (Iff (Nat.le toRight extra)
            (IsGreatestGap q p d t observed tick (Int.ofNat bound)))))))))) :=
  (fixed_rate_clock_gap_threshold_exact p q hp hq d hd pDiv qDiv observed tick).elim
    (fun bound h => h.elim (fun toLeft h =>
      (fixed_rate_clock_gap_threshold_exact q p hq hp d hd qDiv pDiv observed tick).elim
        (fun other g => g.elim (fun toRight g =>
          have same : Eq other bound := Nat.le_antisymm
            (g.right.left _ (exchange_walk hp hq observed h.left))
            (h.right.left _ (exchange_walk hq hp observed g.left))
          have small : ∀ {a b : Nat} (ha : Nat.lt Nat.zero a) (hb : Nat.lt Nat.zero b)
              (_ : Arithmetic.Dvd d a) (_ : Arithmetic.Dvd d b)
              (_ : WeightedWalk (ObservationOnlyEdge a b ha hb observed) (rightAt a b hb tick)
                bound (leftAt a b ha tick)) (extra : Nat) (S : Type) (step : S → S)
              (charge : S → Int) (l r : S),
              AdmissibleClocks a b d (d.add extra) observed step charge l r →
              (clockPrefixGap step charge l r tick).le (Int.ofNat bound) :=
            fun ha hb da db path extra S step charge l r clocks =>
              (exists_greatest_gap ha hb hd (Nat.le_add_right d extra) da db observed tick).elim
                (fun _ found => Int.le_trans (found.left.left S step charge l r clocks)
                  (Int.ofNat_le.mpr (found.right.right _
                    (observationOnly_lift ha hb observed _ _ path))))
          Exists.intro bound (Exists.intro toLeft (Exists.intro toRight
            (And.intro h.left (And.intro h.right.left (And.intro
              (fun extra enough => And.intro (h.right.right.left extra enough)
                (g.right.right.left extra (Eq.mpr (Eq.map₂ (fun c m : Nat =>
                  Nat.le c ((m.div d).mul extra)) same (Nat.gcd_comm q p)) enough)))
              (fun extra => And.intro
                (fun S step charge l r clocks =>
                  have forward := small hp hq pDiv qDiv h.left extra S step charge l r clocks
                  have backward := small hq hp qDiv pDiv (exchange_walk hp hq observed h.left)
                    extra S step charge r l (admissible_exchange observed clocks)
                  natAbs_le_of_both forward backward)
                (And.intro
                  ((h.right.right.right extra).left.trans (greatest_gap_iff hp hq hd
                    (Nat.le_add_right d extra) pDiv qDiv observed tick bound).symm)
                  (Eq.subst (motive := fun c : Nat => Iff (Nat.le toRight extra)
                      (IsGreatestGap q p d (d.add extra) observed tick (Int.ofNat c))) same
                    ((g.right.right.right extra).left.trans (greatest_gap_iff hq hp hd
                      (Nat.le_add_right d extra) qDiv pDiv observed tick
                        other).symm)))))))))))))

end Omega.Computability.ArchivePeriod
