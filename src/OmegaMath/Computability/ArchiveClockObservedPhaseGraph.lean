/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockExactCycleCutoff
import all OmegaMath.Computability.ArchiveClockExactCycleCutoff
import Init.Omega

/-! Omega original.

The observed phase pairs of two periodic trajectories form a bipartite
graph. Each pair of future phases has a shortest observed walk. Its length
determines the largest gap compatible with the observed error bound.
-/

public section

namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

/-- The left and right cycle phases form distinct vertices. -/
abbrev Phase (p q : Nat) := Sum (Fin p) (Fin q)

/-- Left phase at the given tick. -/
def leftAt (p q : Nat) (hp : 0 < p) (k : Nat) : Phase p q :=
  .inl ⟨k % p, Nat.mod_lt k hp⟩

/-- Right phase at the given tick. -/
def rightAt (p q : Nat) (hq : 0 < q) (k : Nat) : Phase p q :=
  .inr ⟨k % q, Nat.mod_lt k hq⟩

/-- An undirected edge joins phases compared within the Fine–Wilf window. -/
def ObservedEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (x y : Phase p q) : Prop :=
  ∃ k, k < p + q - Nat.gcd p q ∧
    ((x = leftAt p q hp k ∧ y = rightAt p q hq k) ∨
     (y = leftAt p q hp k ∧ x = rightAt p q hq k))

private theorem observedEdge_symm (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (x y : Phase p q) :
    ObservedEdge p q hp hq x y → ObservedEdge p q hp hq y x := by
  rintro ⟨k, hk, left | right⟩
  · exact ⟨k, hk, Or.inr left⟩
  · exact ⟨k, hk, Or.inl right⟩

/-- A walk records its number of observed edges. -/
inductive Walk {V : Type} (edge : V → V → Prop) (start : V) : Nat → V → Prop
| nil : Walk edge start 0 start
| snoc : Walk edge start n x → edge x y → Walk edge start (n+1) y

private theorem observedPhase_pair_connected (p q : Nat) (hp : 0 < p) (hq : 0 < q) (k : Nat) :
    ∃ n, Walk (ObservedEdge p q hp hq) (leftAt p q hp k) n (rightAt p q hq k) := by
  classical
  let reachable (v : Phase p q) := ∃ n, Walk (ObservedEdge p q hp hq) (leftAt p q hp k) n v
  let mark (v : Phase p q) : Bool := if reachable v then true else false
  let f (i : Nat) := mark (leftAt p q hp i)
  let g (i : Nat) := mark (rightAt p q hq i)
  have marked (x y : Phase p q) (edge : ObservedEdge p q hp hq x y) :
      mark x = mark y := by
    have same : reachable x ↔ reachable y := by
      constructor
      · rintro ⟨n, path⟩
        exact ⟨n+1, .snoc path edge⟩
      · rintro ⟨n, path⟩
        exact ⟨n+1, .snoc path (observedEdge_symm p q hp hq x y edge)⟩
    simp only [mark, same]
  have fp (i : Nat) : f (i+p) = f i := by simp [f, leftAt, Nat.add_mod_right]
  have gp (i : Nat) : g (i+q) = g i := by simp [g, rightAt, Nat.add_mod_right]
  have early (i : Nat) (hi : i < p+q-Nat.gcd p q) : f i = g i :=
    marked _ _ ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
  have agree := periodicSequences_agree_of_prefix f g p q hp hq fp gp early k
  have start : reachable (leftAt p q hp k) := ⟨0, .nil⟩
  have right : reachable (rightAt p q hq k) := by
    simpa [f, g, mark, start] using agree.symm
  exact right

/-- The phase index modulo a common divisor of the two periods. -/
def phaseResidue {p q : Nat} (d : Nat) (phase : Phase p q) : Nat :=
  Sum.elim (fun i => i.val % d) (fun j => j.val % d) phase

private theorem observe_preserves_residue (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (pDiv : d ∣ p) (qDiv : d ∣ q) (a b : Phase p q)
    (edge : ObservedEdge p q hp hq a b) : phaseResidue d a = phaseResidue d b := by
  have same (k : Nat) : phaseResidue d (leftAt p q hp k) = phaseResidue d (rightAt p q hq k) := by
    change (k%p)%d = (k%q)%d
    rw [Nat.mod_mod_of_dvd k pDiv, Nat.mod_mod_of_dvd k qDiv]
  obtain ⟨k, _, direction | direction⟩ := edge
  · obtain ⟨rfl, rfl⟩ := direction
    exact same k
  · obtain ⟨rfl, rfl⟩ := direction
    exact (same k).symm

/-- The connected components of the complete observation graph are exactly
the residue classes modulo the greatest common divisor of the periods. -/
theorem observation_components_iff (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (start finish : Phase p q) :
    (∃ n, Walk (ObservedEdge p q hp hq) start n finish) ↔
      phaseResidue (Nat.gcd p q) start = phaseResidue (Nat.gcd p q) finish := by
  let d := Nat.gcd p q
  have dp : d ∣ p := Nat.gcd_dvd_left p q
  have dq : d ∣ q := Nat.gcd_dvd_right p q
  constructor
  · rintro ⟨n, route⟩
    induction route with
    | nil => rfl
    | snoc _ edge prior =>
      exact prior.trans (observe_preserves_residue p q hp hq d dp dq _ _ edge)
  · classical
    intro same
    let reachable (vertex : Phase p q) := ∃ n, Walk (ObservedEdge p q hp hq) start n vertex
    let mark (vertex : Phase p q) : Bool := if reachable vertex then true else false
    let f (k : Nat) := mark (leftAt p q hp k)
    let g (k : Nat) := mark (rightAt p q hq k)
    have periodP (k : Nat) : f (k+p) = f k := by simp [f,leftAt,Nat.add_mod_right]
    have periodQ (k : Nat) : g (k+q) = g k := by simp [g,rightAt,Nat.add_mod_right]
    have early (k : Nat) (known : k < p+q-d) : f k = g k := by
      have forward : reachable (leftAt p q hp k) → reachable (rightAt p q hq k) := by
        rintro ⟨n, route⟩
        exact ⟨n+1, .snoc route ⟨k,known,Or.inl ⟨rfl,rfl⟩⟩⟩
      have back : reachable (rightAt p q hq k) → reachable (leftAt p q hp k) := by
        rintro ⟨n, route⟩
        exact ⟨n+1, .snoc route ⟨k,known,Or.inr ⟨rfl,rfl⟩⟩⟩
      simp only [f,g,mark,show reachable (leftAt p q hp k) ↔ reachable (rightAt p q hq k) from ⟨forward,back⟩]
    have equal (k : Nat) : f k = g k :=
      periodicSequences_agree_of_prefix f g p q hp hq periodP periodQ early k
    have alsoQ (k : Nat) : f (k+q) = f k := by rw [equal, periodQ, ← equal]
    have modF (k : Nat) : f k = f (k%d) := by
      have periodic := periodicWithin_gcd f (k+p+q+1) p q hp hq (by omega)
        (fun i _ => periodP i) (fun i _ => alsoQ i)
      exact periodicWithin_eq_mod f (k+p+q+1) d (Nat.gcd_pos_of_pos_left q hp) periodic k (by omega)
    have marked (vertex : Phase p q) : mark vertex = f (phaseResidue d vertex) := by
      cases vertex with
      | inl i =>
        have atPhase : leftAt p q hp i.val = .inl i := by
          simp [leftAt,Nat.mod_eq_of_lt i.isLt]
        change mark (.inl i) = f (i.val%d)
        rw [← atPhase]
        change f i.val = f (i.val%d)
        exact modF i.val
      | inr j =>
        have atPhase : rightAt p q hq j.val = .inr j := by
          simp [rightAt,Nat.mod_eq_of_lt j.isLt]
        change mark (.inr j) = f (j.val%d)
        rw [← atPhase]
        change g j.val = f (j.val%d)
        rw [← equal]
        exact modF j.val
    have connected : mark start = mark finish := by rw [marked, marked, same]
    have startYes : reachable start := ⟨0,.nil⟩
    simpa [mark,startYes] using connected.symm

private theorem phaseWalk_gap_le {V : Type} (edge : V → V → Prop) (value : V → Int)
    (cap : Nat) (bounded : ∀ x y, edge x y → (value x - value y).natAbs ≤ cap)
    (start finish : V) (n : Nat) (path : Walk edge start n finish) :
    (value start - value finish).natAbs ≤ n*cap := by
  induction path with
  | nil => simp
  | @snoc n x y path next ih =>
    have equality : value start - value y = (value start - value x) + (value x - value y) := by omega
    rw [equality, Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (bounded x y next))

private theorem leastWitness (P : Nat → Prop) (w : Nat) (holds : P w) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  induction w using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ m, m < k ∧ P m
    · obtain ⟨m, hm, evidence⟩ := earlier
      exact ih m hm evidence
    · exact ⟨k, holds, fun m hm => Nat.le_of_not_gt (fun small => earlier ⟨m, small, hm⟩)⟩

/-- The shortest observed walk gives the exact maximal gap allowed by
constraints on the observed edges. Distance from the first vertex supplies
a saturating integer labeling. -/
private theorem gap_eq_shortest_walk {V : Type} (edge : V → V → Prop)
    (symm : ∀ x y, edge x y → edge y x) (start finish : V) (cap : Nat)
    (reachableFinish : ∃ n, Walk edge start n finish) :
    ∃ n, Walk edge start n finish ∧ (∀ m, Walk edge start m finish → n ≤ m) ∧
      (∀ value : V → Int,
        (∀ x y, edge x y → (value x - value y).natAbs ≤ cap) →
        (value start - value finish).natAbs ≤ n*cap) ∧
      (∃ value : V → Int,
        (∀ x y, edge x y → (value x - value y).natAbs ≤ cap) ∧
        (value start - value finish).natAbs = n*cap) := by
  classical
  let reachable (v : V) := ∃ n, Walk edge start n v
  have existsShortest (v : V) (live : reachable v) :
      ∃ n, Walk edge start n v ∧ ∀ m, Walk edge start m v → n ≤ m := by
    obtain ⟨n, path⟩ := live
    exact leastWitness _ n path
  let distance (v : V) : Nat :=
    if live : reachable v then Classical.choose (existsShortest v live) else 0
  have shortest (v : V) (live : reachable v) :
      Walk edge start (distance v) v ∧ ∀ m, Walk edge start m v → distance v ≤ m := by
    simpa only [distance, dite_eq_left live] using Classical.choose_spec (existsShortest v live)
  have startLive : reachable start := ⟨0, .nil⟩
  have startZero : distance start = 0 := Nat.eq_zero_of_le_zero
    ((shortest start startLive).2 0 .nil)
  have phaseAdjacent (x y : V) (link : edge x y) :
      ((↑(distance x) : Int) - ↑(distance y)).natAbs ≤ 1 := by
    by_cases xLive : reachable x
    · have xPath := (shortest x xLive).1
      have extended : Walk edge start (distance x + 1) y := .snoc xPath link
      have yLive : reachable y := ⟨distance x + 1, extended⟩
      have yClose := (shortest y yLive).2 _ extended
      have back : Walk edge start (distance y + 1) x :=
        .snoc (shortest y yLive).1 (symm x y link)
      have xClose := (shortest x xLive).2 _ back
      omega
    · have yUnreachable : ¬ reachable y := by
        rintro ⟨n, path⟩
        exact xLive ⟨n+1, .snoc path (symm x y link)⟩
      simp [distance, xLive, yUnreachable]
  have finishBest := shortest finish reachableFinish
  refine ⟨distance finish, finishBest.1, finishBest.2, ?_, ?_⟩
  · intro value bounded
    exact phaseWalk_gap_le edge value cap bounded start finish _ finishBest.1
  · let value (v : V) := (↑(distance v) : Int) * (↑cap : Int)
    refine ⟨value, ?_, ?_⟩
    · intro x y link
      dsimp only [value]
      rw [← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have h := Nat.mul_le_mul_right cap (phaseAdjacent x y link)
      simpa only [Nat.one_mul] using h
    · simp [value, startZero, Int.natAbs_mul]

/-- For a future tick, its shortest observed phase walk gives both a
bound and a saturating pair of periodic corrections. -/
theorem observedPhase_exact_periodic_gap (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (tick cap : Nat) :
    ∃ n, Walk (ObservedEdge p q hp hq) (leftAt p q hp tick) n (rightAt p q hq tick) ∧
      (∀ m, Walk (ObservedEdge p q hp hq) (leftAt p q hp tick) m (rightAt p q hq tick) → n ≤ m) ∧
      (∀ f g : Nat → Int,
        (∀ k, f (k+p) = f k) → (∀ k, g (k+q) = g k) →
        (∀ k, k < p+q-Nat.gcd p q → (f k-g k).natAbs ≤ cap) →
        (f tick-g tick).natAbs ≤ n*cap) ∧
      (∃ f g : Nat → Int,
        (∀ k, f (k+p) = f k) ∧ (∀ k, g (k+q) = g k) ∧
        (∀ k, k < p+q-Nat.gcd p q → (f k-g k).natAbs ≤ cap) ∧
        (f tick-g tick).natAbs = n*cap) := by
  obtain ⟨n, path, shortest, upper, value, edges, maximum⟩ :=
    gap_eq_shortest_walk (ObservedEdge p q hp hq) (observedEdge_symm p q hp hq)
      (leftAt p q hp tick) (rightAt p q hq tick) cap (observedPhase_pair_connected p q hp hq tick)
  refine ⟨n, path, shortest, ?_, ?_⟩
  · intro f g fPeriod gPeriod tested
    let vertexValue : Phase p q → Int :=
      Sum.elim (fun i => f i.val) (fun j => g j.val)
    have left (k : Nat) : vertexValue (leftAt p q hp k) = f k := by
      exact (periodicWithin_eq_mod f (k+1) p hp (fun i _ => fPeriod i) k (by omega)).symm
    have right (k : Nat) : vertexValue (rightAt p q hq k) = g k := by
      exact (periodicWithin_eq_mod g (k+1) q hq (fun i _ => gPeriod i) k (by omega)).symm
    have bounded (x y : Phase p q) (link : ObservedEdge p q hp hq x y) :
        (vertexValue x - vertexValue y).natAbs ≤ cap := by
      obtain ⟨k, early, direction | direction⟩ := link
      · obtain ⟨rfl, rfl⟩ := direction
        simpa only [left, right] using tested k early
      · obtain ⟨rfl, rfl⟩ := direction
        rw [left, right, ← Int.natAbs_neg, Int.neg_sub]
        exact tested k early
    simpa only [left, right] using upper vertexValue bounded
  · let f (k : Nat) := value (leftAt p q hp k)
    let g (k : Nat) := value (rightAt p q hq k)
    refine ⟨f, g, ?_, ?_, ?_, maximum⟩
    · intro k
      simp [f, leftAt, Nat.add_mod_right]
    · intro k
      simp [g, rightAt, Nat.add_mod_right]
    · intro k hk
      exact edges _ _ ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
