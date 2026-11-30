/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import Init.Omega

/-! Omega original.

A complete state list bounds the first repeat of a deterministic orbit.
The search returns a valid entry and positive period from that repeat.
-/

public section

namespace Omega.Computability.ArchiveOrbitReturn

open Omega.Computability.ArchiveTables
variable {S : Type}

@[expose] def probe [DecidableEq S] (next : S → S) : Nat → Nat → S → List (Nat × S) → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, tick, state, seen =>
    match seen.find? (fun record => decide (record.2 = state)) with
    | some record => some (record.1, tick - record.1)
    | none => probe next fuel (tick + 1) (next state) ((tick, state) :: seen)

private theorem probe_sound [DecidableEq S] (next : S → S) (start : S) :
    ∀ fuel tick seen entry period,
      (∀ record ∈ seen, record.1 < tick ∧ clockOrbit next start record.1 = record.2) →
      probe next fuel tick (clockOrbit next start tick) seen = some (entry, period) →
      0 < period ∧ clockOrbit next start (entry + period) = clockOrbit next start entry
  | 0, _, _, _, _, _, impossible => by cases impossible
  | fuel + 1, tick, seen, entry, period, valid, result => by
    cases search : seen.find? (fun record => decide (record.2 = clockOrbit next start tick)) with
    | some record =>
      have previous := valid record (List.mem_of_find?_eq_some search)
      have equal : record.2 = clockOrbit next start tick := of_decide_eq_true
        (List.find?_some (p := fun (item : Nat × S) => decide (item.2 = clockOrbit next start tick)) search)
      rw [probe, search] at result
      have indices : (record.1, tick - record.1) = (entry, period) := Option.some.inj result
      obtain rfl : record.1 = entry := congrArg Prod.fst indices
      obtain rfl : tick - record.1 = period := congrArg Prod.snd indices
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_of_le (Nat.le_of_lt previous.1), previous.2, equal]
    | none =>
      rw [probe, search] at result
      apply probe_sound next start fuel (tick + 1) ((tick, clockOrbit next start tick) :: seen) entry period
      · intro record member
        rcases List.mem_cons.mp member with equal | prior
        · subst record
          exact ⟨Nat.lt_succ_self _, rfl⟩
        · have former := valid record prior
          exact ⟨Nat.lt_trans former.1 (Nat.lt_succ_self _), former.2⟩
      · exact result

private theorem probe_no_repeat_capacity [DecidableEq S] (next : S → S) (states : List S)
    (complete : ∀ s, s ∈ states) :
    ∀ fuel tick current seen, (seen.map Prod.snd).Nodup →
      probe next fuel tick current seen = none →
      fuel + seen.length ≤ states.length
  | 0, _, _, seen, nodup, _ => by
    have fit := nodup.length_le_of_subset (fun _ _ => complete _)
    simpa using fit
  | fuel + 1, tick, current, seen, nodup, result => by
    cases search : seen.find? (fun record => decide (record.2 = current)) with
    | some record => simp [probe, search] at result
    | none =>
      rw [probe, search] at result
      have fresh : current ∉ seen.map Prod.snd := by
        intro repeated
        obtain ⟨record, member, equal⟩ := List.mem_map.mp repeated
        exact (List.find?_eq_none.mp search record member) (decide_eq_true equal)
      have extended : (((tick, current) :: seen).map Prod.snd).Nodup :=
        List.nodup_cons.mpr ⟨fresh, nodup⟩
      have fit := probe_no_repeat_capacity next states complete fuel (tick + 1) (next current)
        ((tick, current) :: seen) extended result
      simp only [List.length_cons] at fit
      omega

@[expose] def orbitReturn [DecidableEq S] (next : S → S) (states : List S) (start : S) :
    Option (Nat × Nat) :=
  probe next (states.length + 1) 0 start []

theorem orbitReturn_exists [DecidableEq S] (next : S → S) (states : List S)
    (complete : ∀ s, s ∈ states) (start : S) :
    ∃ entry period, orbitReturn next states start = some (entry, period) ∧
      0 < period ∧ clockOrbit next start (entry + period) = clockOrbit next start entry := by
  cases result : orbitReturn next states start with
  | none =>
    have impossible := probe_no_repeat_capacity next states complete (states.length + 1) 0 start []
      (by simp) result
    simp only [List.length_nil, Nat.add_zero] at impossible
    omega
  | some found =>
    obtain ⟨entry, period⟩ := found
    have proof := probe_sound next start (states.length + 1) 0 [] entry period
      (by simp) result
    exact ⟨entry, period, rfl, proof⟩

/-- Find individual returns and combine them at the later entry. -/
@[expose] def jointOrbitReturn [DecidableEq S] (next : S → S) (states : List S)
    (left right : S) : Option (Nat × Nat) := do
  let (leftEntry, leftPeriod) ← orbitReturn next states left
  let (rightEntry, rightPeriod) ← orbitReturn next states right
  return (max leftEntry rightEntry, Nat.lcm leftPeriod rightPeriod)

theorem jointOrbitReturn_exists [DecidableEq S] (next : S → S) (states : List S)
    (complete : ∀ s, s ∈ states) (left right : S) :
    ∃ entry period, jointOrbitReturn next states left right = some (entry, period) ∧
      0 < period ∧
      clockOrbit next left (entry + period) = clockOrbit next left entry ∧
      clockOrbit next right (entry + period) = clockOrbit next right entry := by
  obtain ⟨leftEntry, leftPeriod, leftFound, leftPositive, leftReturn⟩ :=
    orbitReturn_exists next states complete left
  obtain ⟨rightEntry, rightPeriod, rightFound, rightPositive, rightReturn⟩ :=
    orbitReturn_exists next states complete right
  refine ⟨max leftEntry rightEntry, Nat.lcm leftPeriod rightPeriod, ?_,
    Nat.lcm_pos leftPositive rightPositive, ?_, ?_⟩
  · simp [jointOrbitReturn, leftFound, rightFound]
  · exact clockOrbit_period_at_dvd next left leftEntry leftPeriod _ _ leftReturn
      (Nat.le_max_left _ _) (Nat.dvd_lcm_left _ _)
  · exact clockOrbit_period_at_dvd next right rightEntry rightPeriod _ _ rightReturn
      (Nat.le_max_right _ _) (Nat.dvd_lcm_right _ _)

end Omega.Computability.ArchiveOrbitReturn
