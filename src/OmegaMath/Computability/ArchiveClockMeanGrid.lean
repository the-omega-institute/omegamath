/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservationGap
import all OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockFractionalMean
import Init.Omega

/-! Omega original.

Changing the representation of a rational mean preserves the gap. A threshold
on a coarser denominator grid comes from rounding the finer threshold upward.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private theorem fixedRateSlack_scale (d extra factor : Nat) (positive : 0 < factor) :
    fixedRateSlack (factor*d) (factor*d + factor*extra) = fixedRateSlack d (d+extra) := by
  funext phase
  unfold fixedRateSlack fractionalPulse fractionalFloor
  rw [← Nat.mul_add]
  simp only [Nat.mul_left_comm _ factor, Nat.mul_div_mul_left _ _ positive]

/-- If a finer grid multiplies the denominator by `factor`, divide its
threshold numerator by `factor` and round up to recover the coarser threshold. -/
theorem observationRationalThreshold_denominator (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d factor : Nat) (hd : 0 < d) (hf : 0 < factor)
    (pd : factor*d ∣ p) (qd : factor*d ∣ q) (obs : Nat → Nat) (tick : Nat) :
    ∃ bound fine,
      observationRationalThreshold p q hp hq (factor*d) obs tick = some (bound, fine) ∧
      observationRationalThreshold p q hp hq d obs tick = some (bound, (fine+factor-1)/factor) := by
  have coarseDiv : d ∣ factor*d := Nat.dvd_mul_left _ _
  obtain ⟨coarseBound, coarse, coFound, coSpec⟩ :=
    observationRationalThreshold_exact p q hp hq d hd (Nat.dvd_trans coarseDiv pd)
      (Nat.dvd_trans coarseDiv qd) obs tick
  obtain ⟨fineBound, fine, fineFound, fineSpec⟩ :=
    observationRationalThreshold_exact p q hp hq (factor*d) (Nat.mul_pos hf hd) pd qd obs tick
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let shortest (extra bound : Nat) :=
    let slack := fixedRateSlack d (d+extra)
    let edge := RateLimitedEdge p q hp hq obs slack slack
    WeightedWalk edge a bound b ∧ ∀ w, WeightedWalk edge a w b → bound ≤ w
  have coarseExact (extra : Nat) : coarse ≤ extra ↔ shortest extra coarseBound := coSpec extra
  have fineExact (extra : Nat) : fine ≤ factor*extra ↔ shortest extra fineBound := by
    have atMean := fineSpec (factor*extra)
    dsimp only at atMean
    rw [fixedRateSlack_scale d extra factor hf] at atMean
    exact atMean
  have sameBound : fineBound = coarseBound := by
    let point := coarse + fine
    have large : fine ≤ factor * point := by
      have mult := Nat.mul_le_mul_right point (show 1 ≤ factor by omega)
      rw [Nat.one_mul] at mult
      exact Nat.le_trans (Nat.le_add_left fine coarse) mult
    have c := (coarseExact point).1 (by dsimp [point]; omega)
    have f := (fineExact point).1 large
    exact Nat.le_antisymm (f.2 _ c.1) (c.2 _ f.1)
  subst fineBound
  have equivalent (extra : Nat) :
      coarse ≤ extra ↔ (fine + factor - 1) / factor ≤ extra := by
    have ceiling := requiredNumeratorExcess_le_iff fine 0 factor extra hf
    have limit : fine ≤ factor*extra ↔ (fine + factor - 1) / factor ≤ extra := by
      simpa only [requiredNumeratorExcess, Nat.sub_zero] using ceiling.symm
    exact (coarseExact extra).trans ((fineExact extra).symm.trans limit)
  have result := Nat.le_antisymm ((equivalent _).2 (Nat.le_refl _)) ((equivalent _).1 (Nat.le_refl _))
  exact ⟨coarseBound, fine, fineFound, result ▸ coFound⟩

/-- Scaling the excess numerator and denominator together preserves the exact gap. -/
theorem observationRationalGap_scale (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d factor extra : Nat) (hd : 0 < d) (hf : 0 < factor)
    (pd : factor*d ∣ p) (qd : factor*d ∣ q) (obs : Nat → Nat) (tick : Nat) :
    observationRationalGap p q hp hq (factor*d) (factor*extra) obs tick =
      observationRationalGap p q hp hq d extra obs tick := by
  have coarseDiv : d ∣ factor*d := Nat.dvd_mul_left _ _
  obtain ⟨fine, fineFound, finePath, fineLeast⟩ :=
    observationRationalGap_exact p q hp hq (factor*d) (factor*extra)
      (Nat.mul_pos hf hd) pd qd obs tick
  obtain ⟨coarse, coarseFound, coarsePath, coarseLeast⟩ :=
    observationRationalGap_exact p q hp hq d extra hd (Nat.dvd_trans coarseDiv pd)
      (Nat.dvd_trans coarseDiv qd) obs tick
  rw [fixedRateSlack_scale d extra factor hf] at finePath fineLeast
  rw [fineFound, coarseFound, Nat.le_antisymm (fineLeast _ coarsePath) (coarseLeast _ finePath)]

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
