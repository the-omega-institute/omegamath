/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockObservationThreshold
import all OmegaMath.Computability.ArchiveClockGapGrowth
import Init.Omega

/-! Omega original.

An observation-only gap of `C` is attainable once the excess numerator
covers `C` at the rate of one common-period-divisor block. Charging only
observation edges incident to a selected noninitial phase makes the bound sharp.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

/-- The observation bound is attainable once the excess numerator covers it
at the rate `gcd(p,q) / d`. -/
theorem rationalGap_saturation_at_gcd_rate (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra bound : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (obs : Nat → Nat) (tick : Nat)
    (observation : WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d * obs k))
      (rightAt p q hq tick) (d * bound) (leftAt p q hp tick))
    (minimum : ∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d * obs k))
      (rightAt p q hq tick) n (leftAt p q hp tick) → d * bound ≤ n)
    (enough : bound ≤ (p.gcd q / d) * extra) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let slack := fixedRateSlack d (d + extra)
    let edge := RateLimitedEdge p q hp hq obs slack slack
    WeightedWalk edge start bound finish ∧ ∀ n, WeightedWalk edge start n finish → bound ≤ n := by
  exact (rational_rate_clock_gap_saturation_iff p q hp hq obs d extra bound hd pd qd tick
    observation minimum).2 (by
      intro base blocks walk positive _
      have stepDiv := query_step_count_gcd p q hp hq (fun k => d * obs k) tick walk
      obtain ⟨repeatCount, repetitions⟩ := stepDiv
      have countFactor := Nat.div_mul_cancel (Nat.dvd_gcd pd qd)
      have scaled : d * blocks = d * ((p.gcd q / d) * repeatCount) := by
        rw [repetitions, ← Nat.mul_assoc, Nat.mul_comm d (p.gcd q / d), countFactor]
      have blockFactor := (Nat.mul_right_inj (Nat.ne_of_gt hd)).mp scaled
      have ratioBound : p.gcd q / d ≤ blocks := Nat.le_of_dvd positive ⟨repeatCount, blockFactor⟩
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans enough (Nat.mul_le_mul_right extra ratioBound)))

private def markerPrice {V : Type} [DecidableEq V] (marker : V) (price : Nat) (a b : V) : Nat :=
  if (a = marker) ↔ (b = marker) then 0 else price

private theorem markerPrice_symm {V : Type} [DecidableEq V] (marker : V) (price : Nat)
    (a b : V) : markerPrice marker price a b = markerPrice marker price b a := by
  by_cases left : a = marker <;> by_cases right : b = marker <;> simp [markerPrice, left, right]

private theorem simpleMarkerExact {V : Type} [DecidableEq V] {edge : V → V → Nat → Prop}
    (marker : V) (price : Nat)
    (edgePrice : ∀ a b w, edge a b w → w = markerPrice marker price a b)
    {start : V} (startOff : start ≠ marker)
    {w : Nat} {seen : List V} (route : SimpleWeightedWalk edge start w marker seen) : w = price := by
  have noMarker {finish : V} {weight : Nat} {visited : List V}
      (path : SimpleWeightedWalk edge start weight finish visited) (off : marker ∉ visited) :
      weight = 0 := by
    induction path with
    | nil => rfl
    | @snoc n a b w visited path step fresh prior =>
      have previous : marker ∉ visited := fun bad => off (List.mem_cons_of_mem _ bad)
      have aOff : a ≠ marker := by
        intro equal
        exact previous (equal ▸ path.finish_mem)
      have bOff : b ≠ marker := by
        intro equal
        exact off (equal ▸ List.mem_cons_self)
      rw [prior previous, edgePrice _ _ _ step]
      simp [markerPrice, aOff, bOff]
  cases route with
  | nil => exact (startOff rfl).elim
  | @snoc n a _ w seen path step fresh =>
    have prior := noMarker path fresh
    have prevOff : a ≠ marker := by
      intro equal
      exact fresh (equal ▸ path.finish_mem)
    rw [prior, edgePrice _ _ _ step]
    simp [markerPrice, prevOff]

private theorem markerEdge_minimum {V : Type} [DecidableEq V] {edge : V → V → Nat → Prop}
    (marker other : V) (price : Nat) (different : other ≠ marker)
    (edgePrice : ∀ a b w, edge a b w → w = markerPrice marker price a b)
    (reachable : ∃ w, WeightedWalk edge other w marker) :
    WeightedWalk edge other price marker ∧ (∀ w, WeightedWalk edge other w marker → price ≤ w) := by
  constructor
  · obtain ⟨w, path⟩ := reachable
    obtain ⟨cost, _, simple, _⟩ := path.removeCycles
    have exactPrice := simpleMarkerExact marker price edgePrice different simple
    subst cost
    have forget {a b : V} {n : Nat} {seen : List V} (trace : SimpleWeightedWalk edge a n b seen) :
        WeightedWalk edge a n b := by
      induction trace with
      | nil => exact .nil
      | snoc _ link _ previous => exact .snoc previous link
    exact forget simple
  · intro w path
    obtain ⟨cost, _, simple, cheap⟩ := path.removeCycles
    have exactPrice := simpleMarkerExact marker price edgePrice different simple
    exact exactPrice ▸ cheap

private theorem observationMarker_minimum (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (marker : Phase p q) (price tick : Nat)
    (leftOff : leftAt p q hp 0 ≠ marker) (rightOff : rightAt p q hq 0 ≠ marker)
    (queryMarker : marker = leftAt p q hp tick ∨ marker = rightAt p q hq tick) :
    let cap := fun k => markerPrice marker price (leftAt p q hp k) (rightAt p q hq k)
    let edge := ObservationOnlyEdge p q hp hq cap
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    WeightedWalk edge a price b ∧ ∀ w, WeightedWalk edge a w b → price ≤ w := by
  dsimp only
  let cap := fun k => markerPrice marker price (leftAt p q hp k) (rightAt p q hq k)
  let edge := ObservationOnlyEdge p q hp hq cap
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  have different : a ≠ b := by
    intro equal
    have impossible : false = true := congrArg Sum.isLeft equal
    exact Bool.noConfusion impossible
  have symm (x y : Phase p q) (w : Nat) (link : edge x y w) : edge y x w := by
    rcases link with ⟨k, early, rfl, direction⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨k, early, rfl, direction.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have cost (x y : Phase p q) (w : Nat) (link : edge x y w) :
      w = markerPrice marker price x y := by
    rcases link with ⟨k, _, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · exact markerPrice_symm _ _ _ _
    · simp [markerPrice, leftOff, rightOff]
    · simp [markerPrice, leftOff, rightOff]
  obtain ⟨_, observedPath⟩ := observedPhase_pair_connected p q hp hq tick
  have reaches : ∃ w, WeightedWalk edge a w b :=
    observation_walk_reverse_weighted p q hp hq cap observedPath
  rcases queryMarker with isLeft | isRight
  · subst marker
    exact markerEdge_minimum b a price different cost reaches
  · subst marker
    obtain ⟨w, walk⟩ := reaches
    have reversed : ∃ w, WeightedWalk edge b w a := ⟨w, walk.flipDirection symm⟩
    obtain ⟨path, minimum⟩ := markerEdge_minimum a b price (Ne.symm different) cost reversed
    exact ⟨path.flipDirection symm, fun w walk => minimum w (walk.flipDirection symm)⟩

private theorem uniformRingDown {V : Type} (edge : V → V → Nat → Prop)
    (phase : Nat → V) (period price : Nat)
    (step : ∀ k < period, edge (phase (k + 1)) (phase k) price)
    (finish count : Nat) (fits : finish + count ≤ period) :
    WeightedWalk edge (phase (finish + count)) (count * price) (phase finish) := by
  induction count with
  | zero => simpa only [Nat.add_zero, Nat.zero_mul] using
      (WeightedWalk.nil : WeightedWalk edge (phase finish) 0 (phase finish))
  | succ count previous =>
    have one : WeightedWalk edge (phase ((finish + count) + 1)) price (phase (finish + count)) := by
      simpa only [Nat.zero_add] using WeightedWalk.snoc WeightedWalk.nil
        (step (finish + count) (by omega))
    have lower := previous (by omega)
    rw [Nat.add_succ, Nat.succ_mul, Nat.add_comm (count * price) price]
    exact one.append lower

private theorem originRoute_weight (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (cap : Nat → Nat) (extra tick : Nat) :
    WeightedWalk (RateLimitedEdge p q hp hq cap (fun _ => extra) (fun _ => extra))
      (rightAt p q hq tick) ((tick % q + (p - tick % p) % p) * extra)
      (leftAt p q hp tick) := by
  let edge := RateLimitedEdge p q hp hq cap (fun _ => extra) (fun _ => extra)
  have leftStep (k : Nat) (hk : k < p) :
      edge (leftAt p q hp (k + 1)) (leftAt p q hp k) extra :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl, rfl, rfl⟩)))
  have rightStep (k : Nat) (hk : k < q) :
      edge (rightAt p q hq (k + 1)) (rightAt p q hq k) extra :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl, rfl, rfl⟩)))
  have inbound := uniformRingDown edge (rightAt p q hq) q extra rightStep 0 (tick % q)
    (by simpa only [Nat.zero_add] using Nat.le_of_lt (Nat.mod_lt tick hq))
  have rightAtMod : rightAt p q hq (0 + tick % q) = rightAt p q hq tick := by simp [rightAt]
  rw [rightAtMod] at inbound
  have originLink : edge (rightAt p q hq 0) (leftAt p q hp 0) 0 :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  let r := tick % p
  have rSmall : r < p := Nat.mod_lt _ hp
  have leftAtMod : leftAt p q hp r = leftAt p q hp tick := by simp [r, leftAt]
  have outbound : WeightedWalk edge (leftAt p q hp 0) (((p - r) % p) * extra)
      (leftAt p q hp tick) := by
    rw [← leftAtMod]
    by_cases rZero : r = 0
    · simp [rZero]
      exact .nil
    have short : p - r < p := by omega
    rw [Nat.mod_eq_of_lt short]
    have leg := uniformRingDown edge (leftAt p q hp) p extra leftStep r (p - r) (by omega)
    rw [Nat.add_sub_of_le (Nat.le_of_lt rSmall)] at leg
    simpa [leftAt] using leg
  rw [Nat.add_mul]
  simpa only [Nat.add_zero] using (WeightedWalk.snoc inbound originLink).append outbound

private theorem tick_uses_one_gcd_block (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (nontrivial : 2 < p + q) :
    ∃ tick, tick % q + (p - tick % p) % p = p.gcd q ∧ (tick % p ≠ 0 ∨ tick % q ≠ 0) := by
  by_cases small : p = 1
  · subst p
    have qLarge : 1 < q := by omega
    refine ⟨1, ?_, Or.inr ?_⟩ <;> simp [Nat.mod_eq_of_lt qLarge]
  let g := Nat.gcd p q
  let i : Fin p := ⟨p - 1, by omega⟩
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have gp := Nat.gcd_le_left q hp
  have gq := Nat.gcd_le_right p hq
  let j : Fin q := ⟨g - 1, by omega⟩
  have same : i.val % g = j.val % g := by
    have div := Nat.dvd_sub (Nat.gcd_dvd_left p q) (Nat.dvd_refl g)
    change (p - 1) % g = (g - 1) % g
    have split : p - 1 = (g - 1) + (p - g) := by omega
    rw [split, ← Nat.add_mod_mod (g - 1) (p - g) g, Nat.mod_eq_zero_of_dvd div, Nat.add_zero]
  obtain ⟨tick, left, right⟩ := exists_tick_of_common_residue p q hp hq i j same
  refine ⟨tick, ?_, Or.inl ?_⟩
  · rw [left, right]
    change (g - 1) + (p - (p - 1)) % p = g
    have leftLength : p - (p - 1) = 1 := by omega
    rw [leftLength, Nat.mod_eq_of_lt (show 1 < p by omega)]
    omega
  · rw [left]
    change p - 1 ≠ 0
    omega

/-- Except for two one-step periods, every observation bound occurs at a tick
where saturation requires exactly the inequality `bound ≤ (gcd(p,q) / d) * extra`. -/
theorem rationalGap_gcd_saturation_sharp (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (nontrivial : 2 < p + q) (d : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (bound : Nat) :
    ∃ (obs : Nat → Nat) (tick : Nat),
      let start := rightAt p q hq tick
      let finish := leftAt p q hp tick
      let observed := ObservationOnlyEdge p q hp hq (fun k => d * obs k)
      WeightedWalk observed start (d * bound) finish ∧
      (∀ w, WeightedWalk observed start w finish → d * bound ≤ w) ∧
      ∀ extra, let slack := fixedRateSlack d (d + extra)
        let edge := RateLimitedEdge p q hp hq obs slack slack
        (WeightedWalk edge start bound finish ∧ ∀ w, WeightedWalk edge start w finish → bound ≤ w) ↔
        bound ≤ (p.gcd q / d) * extra := by
  obtain ⟨tick, stepCount, residue⟩ := tick_uses_one_gcd_block p q hp hq nontrivial
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  have markerExists : ∃ marker : Phase p q,
      leftAt p q hp 0 ≠ marker ∧ rightAt p q hq 0 ≠ marker ∧
        (marker = finish ∨ marker = start) := by
    rcases residue with left | right
    · refine ⟨finish, ?_, ?_, Or.inl rfl⟩
      · intro equal
        have eq : 0 = tick % p :=
          congrArg (fun x : Phase p q => Sum.elim Fin.val Fin.val x) equal
        exact left eq.symm
      · intro equal
        have clash : false = true := congrArg Sum.isLeft equal
        exact Bool.noConfusion clash
    · refine ⟨start, ?_, ?_, Or.inr rfl⟩
      · intro equal
        have clash : true = false := congrArg Sum.isLeft equal
        exact Bool.noConfusion clash
      · intro equal
        have eq : 0 = tick % q :=
          congrArg (fun x : Phase p q => Sum.elim Fin.val Fin.val x) equal
        exact right eq.symm
  obtain ⟨marker, leftOff, rightOff, query⟩ := markerExists
  let obs := fun k => markerPrice marker bound (leftAt p q hp k) (rightAt p q hq k)
  have scale : (fun k => d * obs k) =
      fun k => markerPrice marker (d * bound) (leftAt p q hp k) (rightAt p q hq k) := by
    funext k
    unfold obs markerPrice
    split <;> simp
  have exactObs := observationMarker_minimum p q hp hq marker (d * bound) tick leftOff rightOff query
  dsimp only at exactObs
  rw [← scale] at exactObs
  refine ⟨obs, tick, exactObs.1, exactObs.2, ?_⟩
  intro extra
  constructor
  · intro saturation
    have origin := originRoute_weight p q hp hq (fun k => d * obs k) extra tick
    rw [stepCount] at origin
    obtain ⟨cost, raw, price⟩ := (rational_clock_walk_scaled p q hp hq d extra hd pd qd obs tick).2 _ origin
    have factor : d * ((p.gcd q / d) * extra) = p.gcd q * extra := by
      rw [← Nat.mul_assoc, Nat.mul_comm d (p.gcd q / d), Nat.div_mul_cancel (Nat.dvd_gcd pd qd)]
    rw [← factor] at price
    have costEq := (Nat.mul_right_inj (Nat.ne_of_gt hd)).mp price
    exact costEq.symm ▸ saturation.2 cost raw
  · exact rationalGap_saturation_at_gcd_rate p q hp hq d extra bound hd pd qd obs tick
      exactObs.1 exactObs.2

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
