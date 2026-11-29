/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockFractionalMean
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import all OmegaMath.Computability.ArchiveClockFractionalMean
import all OmegaMath.Computability.ArchiveClockScaledTwoThree
import all OmegaMath.Computability.ArchiveClockOneActionPeriod
import all OmegaMath.Computability.ArchiveClockExactCycleCutoff
import Init.Data.List.FinRange
import Init.Data.List.Nat.Count
import Init.Data.List.MinMax
import Init.Data.Vector.Lemmas
import Init.Omega

/-! Omega original.

Fix the common mean charge of two positive integer clocks. Each adjacent
phase pair contributes a directed constraint from the minimum step charge.
Together with the observed tolerances, these constraints give the exact
signed future gap by a minimum-weight directed walk.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private theorem directedWalk_gap_le {V : Type} {edge : V → V → Nat → Prop}
    (value : V → Int) (localBound : ∀ x y w, edge x y w → value y - value x ≤ (w : Int))
    {start finish : V} {n : Nat} (path : WeightedWalk edge start n finish) :
    value finish - value start ≤ (n : Int) := by
  induction path with
  | nil => omega
  | @snoc n x y w _ link ih =>
    have next := localBound x y w link
    rw [← Int.ofNat_add_ofNat]
    omega

theorem exact_directed_gap {V : Type} (edge : V → V → Nat → Prop) (start finish : V)
    (connected : ∀ target, ∃ cost, WeightedWalk edge start cost target) :
    ∃ minCost, WeightedWalk edge start minCost finish ∧
      (∀ cost, WeightedWalk edge start cost finish → minCost ≤ cost) ∧
      (∀ value : V → Int, (∀ x y w, edge x y w → value y - value x ≤ (w : Int)) →
        value finish - value start ≤ (minCost : Int)) ∧
      (∃ value : V → Int, (∀ x y w, edge x y w → value y - value x ≤ (w : Int)) ∧
        value finish - value start = (minCost : Int)) := by
  classical
  have optimal (x : V) :
      ∃ best, WeightedWalk edge start best x ∧
        ∀ cost, WeightedWalk edge start cost x → best ≤ cost := by
    obtain ⟨witness, path⟩ := connected x
    exact leastWitness _ witness path
  let dist (x : V) := Classical.choose (optimal x)
  have best (x : V) : WeightedWalk edge start (dist x) x ∧
      ∀ cost, WeightedWalk edge start cost x → dist x ≤ cost :=
    Classical.choose_spec (optimal x)
  have startZero : dist start = 0 := Nat.eq_zero_of_le_zero ((best start).2 0 .nil)
  refine ⟨dist finish, (best finish).1, (best finish).2, ?_, ?_⟩
  · intro value bounded
    exact directedWalk_gap_le value bounded (best finish).1
  · refine ⟨fun x => (dist x : Int), ?_, ?_⟩
    · intro x y w link
      have extended : WeightedWalk edge start (dist x + w) y := .snoc (best x).1 link
      have yClose := (best y).2 _ extended
      change (dist y : Int) - (dist x : Int) ≤ (w : Int)
      omega
    · change (dist finish : Int) - (dist start : Int) = (dist finish : Int)
      rw [startZero]
      omega

private theorem WeightedWalk.append {V : Type} {edge : V → V → Nat → Prop}
    {x y z : V} {n m : Nat}
    (first : WeightedWalk edge x n y) (last : WeightedWalk edge y m z) :
    WeightedWalk edge x (n + m) z := by
  induction last with
  | nil => exact first
  | @snoc m y z w path link ih =>
    rw [← Nat.add_assoc]
    exact .snoc ih link

private theorem ring_walk_down {V : Type} (edge : V → V → Nat → Prop)
    (phase : Nat → V) (p : Nat)
    (back : ∀ k < p, ∃ cost, edge (phase (k+1)) (phase k) cost)
    (j n : Nat) (fits : j + n ≤ p) : ∃ cost, WeightedWalk edge (phase (j+n)) cost (phase j) := by
  induction n with
  | zero => exact ⟨0, .nil⟩
  | succ n ih =>
    obtain ⟨cost, remainder⟩ := ih (by omega)
    obtain ⟨w, link⟩ := back (j+n) (by omega)
    have first : WeightedWalk edge (phase ((j+n)+1)) w (phase (j+n)) := by
      simpa only [Nat.zero_add] using WeightedWalk.snoc WeightedWalk.nil link
    exact ⟨w + cost, first.append remainder⟩

private theorem ring_walk_any {V : Type} (edge : V → V → Nat → Prop)
    (phase : Nat → V) (p : Nat)
    (closes : phase p = phase 0)
    (back : ∀ k < p, ∃ cost, edge (phase (k+1)) (phase k) cost)
    (i j : Nat) (insideI : i ≤ p) (insideJ : j ≤ p) :
    ∃ cost, WeightedWalk edge (phase i) cost (phase j) := by
  obtain ⟨toZero, first⟩ := ring_walk_down edge phase p back 0 i (by omega)
  obtain ⟨toTarget, last⟩ := ring_walk_down edge phase p back j (p-j) (by omega)
  rw [show j + (p-j) = p by omega, closes] at last
  have toOrigin : WeightedWalk edge (phase i) toZero (phase 0) := by
    simpa only [Nat.zero_add] using first
  exact ⟨toZero + toTarget, toOrigin.append last⟩

def RateLimitedEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed leftSlack rightSlack : Nat → Nat) (x y : Phase p q) (w : Nat) : Prop :=
  (∃ k, k < p + q - Nat.gcd p q ∧ w = observed k ∧
    ((x = leftAt p q hp k ∧ y = rightAt p q hq k) ∨
      (y = leftAt p q hp k ∧ x = rightAt p q hq k))) ∨
  (x = leftAt p q hp 0 ∧ y = rightAt p q hq 0 ∧ w = 0) ∨
  (x = rightAt p q hq 0 ∧ y = leftAt p q hp 0 ∧ w = 0) ∨
  (∃ k, k < p ∧ x = leftAt p q hp (k+1) ∧ y = leftAt p q hp k ∧ w = leftSlack k) ∨
  (∃ k, k < q ∧ x = rightAt p q hq (k+1) ∧ y = rightAt p q hq k ∧ w = rightSlack k)

private theorem rateLimited_reachable (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed leftSlack rightSlack : Nat → Nat) (x y : Phase p q) :
    ∃ w, WeightedWalk (RateLimitedEdge p q hp hq observed leftSlack rightSlack) x w y := by
  let link := RateLimitedEdge p q hp hq observed leftSlack rightSlack
  have leftClose : leftAt p q hp p = leftAt p q hp 0 := by simp [leftAt]
  have rightClose : rightAt p q hq q = rightAt p q hq 0 := by simp [rightAt]
  have leftLink (k : Nat) (inside : k < p) :
      ∃ w, link (leftAt p q hp (k+1)) (leftAt p q hp k) w :=
    ⟨leftSlack k, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, inside, rfl, rfl, rfl⟩)))⟩
  have rightLink (k : Nat) (inside : k < q) :
      ∃ w, link (rightAt p q hq (k+1)) (rightAt p q hq k) w :=
    ⟨rightSlack k, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, inside, rfl, rfl, rfl⟩)))⟩
  have leftAny := ring_walk_any link (leftAt p q hp) p leftClose leftLink
  have rightAny := ring_walk_any link (rightAt p q hq) q rightClose rightLink
  have leftToRight : link (leftAt p q hp 0) (rightAt p q hq 0) 0 :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have rightToLeft : link (rightAt p q hq 0) (leftAt p q hp 0) 0 :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  have fromLeft : WeightedWalk link (leftAt p q hp 0) 0 (rightAt p q hq 0) :=
    .snoc .nil leftToRight
  have fromRight : WeightedWalk link (rightAt p q hq 0) 0 (leftAt p q hp 0) :=
    .snoc .nil rightToLeft
  have viewLeft (i : Fin p) : leftAt p q hp i.val = .inl i := by
    simp [leftAt, Nat.mod_eq_of_lt i.isLt]
  have viewRight (i : Fin q) : rightAt p q hq i.val = .inr i := by
    simp [rightAt, Nat.mod_eq_of_lt i.isLt]
  cases x with
  | inl i =>
    rw [← viewLeft i]
    cases y with
    | inl j =>
      rw [← viewLeft j]
      exact leftAny i.val j.val (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt)
    | inr j =>
      rw [← viewRight j]
      obtain ⟨m, first⟩ := leftAny i.val 0 (Nat.le_of_lt i.isLt) (Nat.zero_le _)
      obtain ⟨n, last⟩ := rightAny 0 j.val (Nat.zero_le _) (Nat.le_of_lt j.isLt)
      exact ⟨m + 0 + n, (first.append fromLeft).append last⟩
  | inr i =>
    rw [← viewRight i]
    cases y with
    | inl j =>
      rw [← viewLeft j]
      obtain ⟨m, first⟩ := rightAny i.val 0 (Nat.le_of_lt i.isLt) (Nat.zero_le _)
      obtain ⟨n, last⟩ := leftAny 0 j.val (Nat.zero_le _) (Nat.le_of_lt j.isLt)
      exact ⟨m + 0 + n, (first.append fromRight).append last⟩
    | inr j =>
      rw [← viewRight j]
      exact rightAny i.val j.val (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt)

def RateLimitedCorrections (p q : Nat) (observed leftSlack rightSlack : Nat → Nat)
    (f g : Nat → Int) : Prop :=
  f 0 = g 0 ∧
  (∀ k, f (k + p) = f k) ∧ (∀ k, g (k + q) = g k) ∧
  (∀ k, k < p + q - Nat.gcd p q → (f k - g k).natAbs ≤ observed k) ∧
  (∀ k < p, f k - f (k + 1) ≤ (leftSlack k : Int)) ∧
  ∀ k < q, g k - g (k + 1) ≤ (rightSlack k : Int)

def phaseCorrection {p q : Nat} (f g : Nat → Int) : Phase p q → Int :=
  Sum.elim (fun i => f i.val) (fun j => g j.val)

/-- A directed phase edge may impose a one-sided charge constraint. The
shortest directed walk gives the exact signed correction at any phase pair. -/
theorem rate_limited_corrections_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed leftSlack rightSlack : Nat → Nat) (start finish : Phase p q) :
    let edge := RateLimitedEdge p q hp hq observed leftSlack rightSlack
    ∃ cost, WeightedWalk edge start cost finish ∧
      (∀ n, WeightedWalk edge start n finish → cost ≤ n) ∧
      (∀ f g, RateLimitedCorrections p q observed leftSlack rightSlack f g →
        phaseCorrection f g finish - phaseCorrection f g start ≤ (cost : Int)) ∧
      (∃ f g, f 0 = 0 ∧ g 0 = 0 ∧
        RateLimitedCorrections p q observed leftSlack rightSlack f g ∧
        phaseCorrection f g finish - phaseCorrection f g start = (cost : Int)) := by
  let edge := RateLimitedEdge p q hp hq observed leftSlack rightSlack
  obtain ⟨cost, route, minimal, upper, labels, labelBound, attained⟩ :=
    exact_directed_gap edge start finish (rateLimited_reachable p q hp hq observed leftSlack rightSlack start)
  refine ⟨cost, route, minimal, ?_, ?_⟩
  · intro f g admissible
    obtain ⟨origin, leftPeriod, rightPeriod, tested, leftBound, rightBound⟩ := admissible
    have left (k : Nat) : phaseCorrection f g (leftAt p q hp k) = f k :=
      (periodicWithin_eq_mod f (k+1) p hp (fun i _ => leftPeriod i) k (by omega)).symm
    have right (k : Nat) : phaseCorrection f g (rightAt p q hq k) = g k :=
      (periodicWithin_eq_mod g (k+1) q hq (fun i _ => rightPeriod i) k (by omega)).symm
    refine upper (phaseCorrection f g) ?_
    intro x y w link
    rcases link with observedLink | first | second | leftLink | rightLink
    · obtain ⟨k, early, rfl, xy | yx⟩ := observedLink
      · obtain ⟨rfl, rfl⟩ := xy
        rw [left, right]
        have bound := tested k early
        omega
      · obtain ⟨rfl, rfl⟩ := yx
        rw [left, right]
        have bound := tested k early
        omega
    · obtain ⟨rfl, rfl, rfl⟩ := first
      rw [left, right, origin]
      omega
    · obtain ⟨rfl, rfl, rfl⟩ := second
      rw [left, right, origin]
      omega
    · obtain ⟨k, early, rfl, rfl, rfl⟩ := leftLink
      simpa only [left] using leftBound k early
    · obtain ⟨k, early, rfl, rfl, rfl⟩ := rightLink
      simpa only [right] using rightBound k early
  · let leftOrigin := leftAt p q hp 0
    let rightOrigin := rightAt p q hq 0
    let base := labels leftOrigin
    let f (k : Nat) := labels (leftAt p q hp k) - base
    let g (k : Nat) := labels (rightAt p q hq k) - base
    have origin : labels rightOrigin = labels leftOrigin := by
      have first := labelBound leftOrigin rightOrigin 0 (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
      have second := labelBound rightOrigin leftOrigin 0 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
      omega
    have fZero : f 0 = 0 := by simp [f, base, leftOrigin]
    have gZero : g 0 = 0 := by change labels rightOrigin - labels leftOrigin = 0; omega
    refine ⟨f, g, fZero, gZero, ⟨fZero.trans gZero.symm, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k
      simp [f, leftAt, Nat.add_mod_right]
    · intro k
      simp [g, rightAt, Nat.add_mod_right]
    · intro k early
      have first := labelBound (leftAt p q hp k) (rightAt p q hq k) (observed k)
        (Or.inl ⟨k, early, rfl, Or.inl ⟨rfl,rfl⟩⟩)
      have second := labelBound (rightAt p q hq k) (leftAt p q hp k) (observed k)
        (Or.inl ⟨k, early, rfl, Or.inr ⟨rfl,rfl⟩⟩)
      dsimp only [f, g]
      omega
    · intro k early
      have bound := labelBound (leftAt p q hp (k+1)) (leftAt p q hp k) (leftSlack k)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, early, rfl,rfl,rfl⟩))))
      dsimp only [f]
      omega
    · intro k early
      have bound := labelBound (rightAt p q hq (k+1)) (rightAt p q hq k) (rightSlack k)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, early, rfl,rfl,rfl⟩))))
      dsimp only [g]
      omega
    · have view (x : Phase p q) : phaseCorrection f g x = labels x - base := by
        cases x with
        | inl i => simp [phaseCorrection, f, leftAt, Nat.mod_eq_of_lt i.isLt]
        | inr j => simp [phaseCorrection, g, rightAt, Nat.mod_eq_of_lt j.isLt]
      rw [view, view]
      omega

private theorem fractionalPulse_at_least_one (d t k : Nat) (hd : 0 < d) (rate : d ≤ t) :
    1 ≤ fractionalPulse d t k := by
  have multiplicative : k*t + d ≤ (k+1)*t := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have floors := Nat.div_le_div_right (c := d) multiplicative
  rw [Nat.add_div_right _ hd] at floors
  simp only [fractionalPulse, fractionalFloor]
  omega

def fixedRateSlack (d t k : Nat) : Nat := (fractionalPulse d t k - 1).toNat

private theorem fixedRateSlack_exact (d t k : Nat) (hd : 0 < d) (rate : d ≤ t) :
    (fixedRateSlack d t k : Int) = fractionalPulse d t k - 1 := by
  apply Int.toNat_of_nonneg
  have positive := fractionalPulse_at_least_one d t k hd rate
  omega

private def ShiftedEdge {V : Type} (fixed growingEdge : V → V → Nat → Prop) (offset : Nat)
    (a b : V) (weight : Nat) : Prop :=
  fixed a b weight ∨ ∃ base, growingEdge a b base ∧ weight = base + offset

/-- A walk with its baseline weight and number of shifted step edges. -/
inductive CountedWalk {V : Type} (fixed growingEdge : V → V → Nat → Prop)
    (start : V) : Nat → Nat → V → Prop
  | nil : CountedWalk fixed growingEdge start 0 0 start
  | constant {w k : Nat} {a b : V} {cost : Nat} :
      CountedWalk fixed growingEdge start w k a → fixed a b cost →
        CountedWalk fixed growingEdge start (w + cost) k b
  | growing {w k : Nat} {a b : V} {cost : Nat} :
      CountedWalk fixed growingEdge start w k a → growingEdge a b cost →
        CountedWalk fixed growingEdge start (w + cost) (k + 1) b

private theorem CountedWalk.evaluate {V : Type} {fixed growingEdge : V → V → Nat → Prop}
    {start finish : V} {w k : Nat} (path : CountedWalk fixed growingEdge start w k finish)
    (offset : Nat) : WeightedWalk (ShiftedEdge fixed growingEdge offset) start (w + k * offset) finish := by
  induction path with
  | nil => simpa only [Nat.zero_mul, Nat.zero_add] using
      (WeightedWalk.nil : WeightedWalk (ShiftedEdge fixed growingEdge offset) start 0 start)
  | @constant w k a b c _ edge previous =>
    rw [show w + c + k * offset = w + k * offset + c by omega]
    exact .snoc previous (Or.inl edge)
  | @growing w k a b c _ edge previous =>
    rw [Nat.add_mul, Nat.one_mul, show w + c + (k * offset + offset) =
          (w + k * offset) + (c + offset) by omega]
    exact .snoc previous (Or.inr ⟨c, edge, rfl⟩)

private theorem walks_with_fixed_origin {V : Type} {fixed growingEdge : V → V → Nat → Prop}
    {start finish : V} {w : Nat} (path : CountedWalk fixed growingEdge start w 0 finish) :
    WeightedWalk fixed start w finish := by
  generalize countEq : (0 : Nat) = k at path
  induction path with
  | nil => exact .nil
  | constant _ edge previous => exact .snoc (previous countEq) edge
  | growing => omega

private theorem CountedWalk.followFixed {V : Type} {fixed step : V → V → Nat → Prop}
    {start x y : V} {cost count extra : Nat}
    (initial : CountedWalk fixed step start cost count x)
    (tail : WeightedWalk fixed x extra y) :
    CountedWalk fixed step start (cost+extra) count y := by
  induction tail with
  | nil => simpa only [Nat.add_zero] using initial
  | @snoc n x y w _ edge prior =>
    rw [← Nat.add_assoc]
    exact .constant prior edge

private theorem CountedWalk.noStep_iff {V : Type} {fixed step : V → V → Nat → Prop}
    {x y : V} {cost : Nat} :
    CountedWalk fixed step x cost 0 y ↔ WeightedWalk fixed x cost y := by
  constructor
  · intro walk
    generalize countEq : (0 : Nat) = k at walk
    induction walk with
    | nil => exact .nil
    | constant _ edge prior => exact .snoc (prior countEq) edge
    | growing => omega
  · intro walk
    simpa only [Nat.zero_add] using (CountedWalk.nil (fixed := fixed) (growingEdge := step)
      (start := x)).followFixed walk

private theorem CountedWalk.lastStep_iff {V : Type} {fixed step : V → V → Nat → Prop}
    {start finish : V} {cost count : Nat} :
    CountedWalk fixed step start cost (count+1) finish ↔
      ∃ a b prefixCost stepCost finalCost,
        CountedWalk fixed step start prefixCost count a ∧ step a b stepCost ∧
        WeightedWalk fixed b finalCost finish ∧ cost = prefixCost + stepCost + finalCost := by
  constructor
  · intro walk
    generalize countEq : count+1 = k at walk
    induction walk with
    | nil => omega
    | @constant w k a b c _ edge prior =>
      obtain ⟨v, z, initial, changeCost, tail, pre, stepEdge, after, price⟩ := prior countEq
      exact ⟨v, z, initial, changeCost, tail+c, pre, stepEdge, .snoc after edge, by omega⟩
    | @growing w k a b c previous edge _ =>
      have countExact : k = count := by omega
      subst k
      exact ⟨a,b,w,c,0,previous,edge,.nil,by simp⟩
  · rintro ⟨a,b,startCost,stepCost,finalCost,initial,stepEdge,tail,rfl⟩
    exact (CountedWalk.growing initial stepEdge).followFixed tail

/-- An attained minimum, or no value when no feasible weight exists. -/
def ExactMinimum (fits : Nat → Prop) (found : Option Nat) : Prop :=
  (∀ price, found = some price → fits price) ∧
  ∀ price, fits price → ∃ best, found = some best ∧ best ≤ price

private theorem listMin_exact {fits : Nat → Prop} (values : List Nat)
    (valid : ∀ w, w ∈ values → fits w)
    (representative : ∀ w, fits w → ∃ v, v ∈ values ∧ v ≤ w) : ExactMinimum fits values.min? := by
  constructor
  · intro w h
    exact valid w (List.min?_eq_some_iff.mp h).1
  · intro w fitsW
    obtain ⟨v, belongs, bound⟩ := representative w fitsW
    cases h : values.min? with
    | none =>
      have empty := List.min?_eq_none_iff.mp h
      simp [empty] at belongs
    | some least =>
      exact ⟨least, rfl, Nat.le_trans ((List.min?_eq_some_iff.mp h).2 v belongs) bound⟩

private def countedWalkCandidate {V : Type} (initial tail : V → Option Nat)
    (arc : V × V × Nat) : Option Nat :=
  (initial arc.1).bind fun w => (tail arc.2.1).map fun v => w + arc.2.2 + v

private def countedWalkLayer {V : Type} (arcs : List (V × V × Nat))
    (initial tail : V → Option Nat) : Option Nat :=
  (arcs.filterMap (countedWalkCandidate initial tail)).min?

private theorem countedWalkLayer_exact {V : Type} {fixed step : V → V → Nat → Prop}
    (arcs : List (V × V × Nat)) (enumerates : ∀ a b w, (a, b, w) ∈ arcs ↔ step a b w)
    (start finish : V) (count : Nat) (initial tail : V → Option Nat)
    (initialExact : ∀ a, ExactMinimum (fun w => CountedWalk fixed step start w count a) (initial a))
    (tailExact : ∀ b, ExactMinimum (fun w => WeightedWalk fixed b w finish) (tail b)) :
    ExactMinimum (fun w => CountedWalk fixed step start w (count+1) finish)
      (countedWalkLayer arcs initial tail) := by
  apply listMin_exact
  · intro w belongs
    obtain ⟨⟨a,b,c⟩, arc, evaluates⟩ := List.mem_filterMap.mp belongs
    obtain ⟨u, costBefore, after⟩ := Option.bind_eq_some_iff.mp evaluates
    obtain ⟨v, costAfter, rfl⟩ := Option.map_eq_some_iff.mp after
    exact CountedWalk.lastStep_iff.mpr
      ⟨a,b,u,c,v,(initialExact a).1 _ costBefore,(enumerates a b c).1 arc,
        (tailExact b).1 _ costAfter,rfl⟩
  · intro w route
    obtain ⟨a,b,c,u,v,initialPath,stepEdge,tailPath,rfl⟩ := CountedWalk.lastStep_iff.mp route
    obtain ⟨c', costBefore, boundedBefore⟩ := (initialExact a).2 _ initialPath
    obtain ⟨v', costAfter, boundedAfter⟩ := (tailExact b).2 _ tailPath
    refine ⟨c'+u+v', List.mem_filterMap.mpr ⟨(a,b,u), (enumerates a b u).2 stepEdge, ?_⟩, by omega⟩
    simp [countedWalkCandidate, costBefore, costAfter]

private def reachableStepCosts {V : Type} (arcs : List (V × V × Nat))
    (initial : V → Option Nat) : List (V × Nat) :=
  arcs.filterMap fun (source, target, cost) =>
    (initial source).map fun initialCost => (target, initialCost + cost)

private def layerFromReachableSteps {V : Type} (steps : List (V × Nat))
    (tail : V → Option Nat) : Option Nat :=
  (steps.filterMap fun (target, price) => (tail target).map fun rest => price + rest).min?

private theorem layerFromReachableSteps_eq {V : Type} (arcs : List (V × V × Nat))
    (initial tail : V → Option Nat) :
    layerFromReachableSteps (reachableStepCosts arcs initial) tail =
      countedWalkLayer arcs initial tail := by
  unfold layerFromReachableSteps reachableStepCosts countedWalkLayer
  rw [List.filterMap_filterMap]
  congr 2
  funext arc
  rcases arc with ⟨source, target, cost⟩
  change ((initial source).map fun price => (target, price + cost)).bind _ =
    (initial source).bind fun price => (tail target).map fun rest => price + cost + rest
  cases initial source <;> rfl

private def nextCountedLayer {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (observationCosts : Fin n → Fin n → Option Nat) (previous : Vector (Option Nat) n) :
    Vector (Option Nat) n :=
  let steps := reachableStepCosts arcs fun a => previous[a.val]
  Vector.ofFn fun finish => layerFromReachableSteps steps (fun b => observationCosts b finish)

/-- Compute minimum weights with exactly the requested number of directed
cycle edges, materializing one finite layer before evaluating the next. -/
def countedWalkLayerTable {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (observationCosts : Fin n → Fin n → Option Nat) (start : Fin n) :
    Nat → Vector (Option Nat) n
  | 0 => Vector.ofFn (observationCosts start)
  | k+1 =>
    let previous := countedWalkLayerTable arcs observationCosts start k
    nextCountedLayer arcs observationCosts previous

/-- The table is exact when its arc list and observation distances are exact. -/
theorem countedWalkLayerTable_exact {n : Nat} {fixed step : Fin n → Fin n → Nat → Prop}
    (arcs : List (Fin n × Fin n × Nat)) (enumerates : ∀ a b w, (a,b,w) ∈ arcs ↔ step a b w)
    (observationCosts : Fin n → Fin n → Option Nat)
    (observationExact : ∀ a b, ExactMinimum (fun w => WeightedWalk fixed a w b) (observationCosts a b))
    (start finish : Fin n) (count : Nat) :
    ExactMinimum (fun w => CountedWalk fixed step start w count finish)
      (countedWalkLayerTable arcs observationCosts start count)[finish.val] := by
  induction count generalizing finish with
  | zero =>
    simp only [countedWalkLayerTable, Vector.getElem_ofFn]
    obtain ⟨valid, minimum⟩ := observationExact start finish
    exact ⟨fun w h => CountedWalk.noStep_iff.mpr (valid w h),
      fun w route => minimum w (CountedWalk.noStep_iff.mp route)⟩
  | succ k prior =>
    simp only [countedWalkLayerTable, nextCountedLayer, Vector.getElem_ofFn, layerFromReachableSteps_eq]
    exact countedWalkLayer_exact arcs enumerates start finish k _ _ prior
      (fun b => observationExact b finish)

private theorem fractionalFloor_shift (d t m k : Nat) (hd : 0 < d) :
    fractionalFloor d (t + d*m) k = fractionalFloor d t k + (↑(k*m) : Int) := by
  unfold fractionalFloor
  rw [Nat.mul_add, Nat.mul_left_comm k d, Nat.add_mul_div_left _ _ hd, ← Int.ofNat_add_ofNat]

private theorem fixedRateSlack_shift (d t m k : Nat) (hd : 0 < d) (rate : d ≤ t) :
    fixedRateSlack d (t+d*m) k = fixedRateSlack d t k + m := by
  have highRate : d ≤ t + d*m := by omega
  have before := fixedRateSlack_exact d t k hd rate
  have after := fixedRateSlack_exact d (t+d*m) k hd highRate
  unfold fractionalPulse at before after
  rw [fractionalFloor_shift d t m (k+1) hd, fractionalFloor_shift d t m k hd, Nat.add_mul,
    Nat.one_mul, ← Int.ofNat_add_ofNat] at after
  omega

/-- The observed phase edges and the zero-cost links between the initial phases. -/
def ObservationOnlyEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed : Nat → Nat) (x y : Phase p q) (weight : Nat) : Prop :=
  (∃ k, k < p + q - Nat.gcd p q ∧ weight = observed k ∧
    ((x = leftAt p q hp k ∧ y = rightAt p q hq k) ∨
      (y = leftAt p q hp k ∧ x = rightAt p q hq k))) ∨
  (x = leftAt p q hp 0 ∧ y = rightAt p q hq 0 ∧ weight = 0) ∨
  (x = rightAt p q hq 0 ∧ y = leftAt p q hp 0 ∧ weight = 0)

/-- The directed constraints imposed by a positive step at the baseline mean. -/
def BaselineStepEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d t : Nat) (x y : Phase p q) (weight : Nat) : Prop :=
  (∃ k, k < p ∧ x = leftAt p q hp (k+1) ∧ y = leftAt p q hp k ∧
    weight = fixedRateSlack d t k) ∨
  (∃ k, k < q ∧ x = rightAt p q hq (k+1) ∧ y = rightAt p q hq k ∧
    weight = fixedRateSlack d t k)

private theorem rateLimited_eq_shifted (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed : Nat → Nat) (d t m : Nat) (hd : 0 < d) (rate : d ≤ t) :
    RateLimitedEdge p q hp hq observed (fixedRateSlack d (t+d*m)) (fixedRateSlack d (t+d*m)) =
      ShiftedEdge (ObservationOnlyEdge p q hp hq observed) (BaselineStepEdge p q hp hq d t) m := by
  funext x y w
  apply propext
  constructor
  · rintro (obs | forward | backward | left | right)
    · exact Or.inl (Or.inl obs)
    · exact Or.inl (Or.inr (Or.inl forward))
    · exact Or.inl (Or.inr (Or.inr backward))
    · obtain ⟨k, inside, source, target, rfl⟩ := left
      exact Or.inr ⟨_, Or.inl ⟨k, inside, source, target, rfl⟩, fixedRateSlack_shift d t m k hd rate⟩
    · obtain ⟨k, inside, source, target, rfl⟩ := right
      exact Or.inr ⟨_, Or.inr ⟨k, inside, source, target, rfl⟩, fixedRateSlack_shift d t m k hd rate⟩
  · rintro ((obs | forward | backward) | ⟨base, (left | right), rfl⟩)
    · exact Or.inl obs
    · exact Or.inr (Or.inl forward)
    · exact Or.inr (Or.inr (Or.inl backward))
    · obtain ⟨k, inside, source, target, rfl⟩ := left
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, inside, source, target,
        (fixedRateSlack_shift d t m k hd rate).symm⟩)))
    · obtain ⟨k, inside, source, target, rfl⟩ := right
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, inside, source, target,
        (fixedRateSlack_shift d t m k hd rate).symm⟩)))

private inductive SimpleWeightedWalk {V : Type} (edge : V → V → Nat → Prop)
    (start : V) : Nat → V → List V → Prop
  | nil : SimpleWeightedWalk edge start 0 start [start]
  | snoc {n : Nat} {a b : V} {w : Nat} {seen : List V} :
      SimpleWeightedWalk edge start n a seen → edge a b w → b ∉ seen →
        SimpleWeightedWalk edge start (n+w) b (b :: seen)

private theorem SimpleWeightedWalk.distinct {V : Type} {edge : V → V → Nat → Prop}
    {start finish : V} {n : Nat} {seen : List V}
    (path : SimpleWeightedWalk edge start n finish seen) : seen.Nodup := by
  induction path with
  | nil => exact by simp
  | snoc _ _ fresh previous => exact List.nodup_cons.mpr ⟨fresh, previous⟩

private theorem SimpleWeightedWalk.prefixAt {V : Type} {edge : V → V → Nat → Prop}
    {start finish v : V} {n : Nat} {seen : List V}
    (path : SimpleWeightedWalk edge start n finish seen) (onPath : v ∈ seen) :
    ∃ w shorter, SimpleWeightedWalk edge start w v shorter ∧ w ≤ n := by
  induction path with
  | nil =>
    have same : v = start := List.mem_singleton.mp onPath
    subst v
    exact ⟨0, [start], .nil, Nat.le_refl _⟩
  | @snoc n a b w seen priorPath tail fresh previous =>
    rcases List.mem_cons.mp onPath with rfl | earlier
    · exact ⟨n+w, v :: seen, .snoc priorPath tail fresh, Nat.le_refl _⟩
    · obtain ⟨weight, shorter, result, bound⟩ := previous earlier
      exact ⟨weight, shorter, result, by omega⟩

private theorem WeightedWalk.removeCycles {V : Type} [DecidableEq V] {edge : V → V → Nat → Prop}
    {start finish : V} {n : Nat} (path : WeightedWalk edge start n finish) :
    ∃ w seen, SimpleWeightedWalk edge start w finish seen ∧ w ≤ n := by
  induction path with
  | nil => exact ⟨0, [start], .nil, Nat.le_refl _⟩
  | @snoc n a b w path edge previous =>
    obtain ⟨c, seen, simple, bound⟩ := previous
    by_cases present : b ∈ seen
    · obtain ⟨weight, shorter, earlierPath, prefixBound⟩ := simple.prefixAt present
      exact ⟨weight, shorter, earlierPath, by omega⟩
    · exact ⟨c+w, b :: seen, .snoc simple edge present, by omega⟩

private theorem SimpleWeightedWalk.counted {V : Type} {edge fixed growing : V → V → Nat → Prop}
    {start finish : V} {n offset : Nat} {seen : List V}
    (path : SimpleWeightedWalk edge start n finish seen)
    (labels : ∀ a b w, edge a b w → fixed a b w ∨
      ∃ price, growing a b price ∧ w = price + offset) :
    ∃ w k, CountedWalk fixed growing start w k finish ∧ n = w+k*offset ∧ k < seen.length := by
  induction path with
  | nil => exact ⟨0, 0, .nil, by simp, by simp⟩
  | @snoc n a b w seen _ link _ previous =>
    obtain ⟨cost, count, prior, price, countBound⟩ := previous
    rcases labels a b w link with stays | changes
    · exact ⟨cost+w, count, .constant prior stays, by omega, by simp; omega⟩
    · obtain ⟨base, growingLink, rfl⟩ := changes
      exact ⟨cost+base, count+1, .growing prior growingLink,
        by rw [Nat.add_mul, Nat.one_mul]; omega, by simpa using countBound⟩

private theorem WeightedWalk.exists_short_counted {V : Type} [DecidableEq V]
    {edge fixed growing : V → V → Nat → Prop} {start finish : V} {n offset : Nat}
    (path : WeightedWalk edge start n finish) (cover : List V) (covers : ∀ x, x ∈ cover)
    (labels : ∀ a b w, edge a b w → fixed a b w ∨
      ∃ price, growing a b price ∧ w = price + offset) :
    ∃ w k, CountedWalk fixed growing start w k finish ∧ w+k*offset ≤ n ∧ k < cover.length := by
  obtain ⟨shortWeight, seen, simple, bound⟩ := path.removeCycles
  obtain ⟨base, count, trail, rfl, short⟩ := simple.counted labels
  have bounded := simple.distinct.length_le_of_subset (fun v _ => covers v)
  exact ⟨base, count, trail, bound, by omega⟩

/-- Increasing the common mean by an integer `m` adds `m` to each
directed step constraint. The observation-only shortest weight is attained
exactly when all the competing walks satisfy the displayed inequality.
Only walks with fewer shifted edges than phases need to be considered. -/
theorem fixed_rate_clock_gap_saturation_iff (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed : Nat → Nat) (d t m bound : Nat) (hd : 0 < d) (rate : d ≤ t)
    (start finish : Phase p q)
    (shortest : WeightedWalk (ObservationOnlyEdge p q hp hq observed) start bound finish)
    (minimal : ∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq observed) start n finish → bound ≤ n) :
    let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d (t+d*m)) (fixedRateSlack d (t+d*m))
    (WeightedWalk edge start bound finish ∧
      ∀ n, WeightedWalk edge start n finish → bound ≤ n) ↔
      ∀ w k, CountedWalk (ObservationOnlyEdge p q hp hq observed) (BaselineStepEdge p q hp hq d t)
        start w k finish → 0 < k → k < p+q → bound - w ≤ k*m := by
  dsimp only
  rw [rateLimited_eq_shifted p q hp hq observed d t m hd rate]
  constructor
  · intro ⟨_, lower⟩ w k walk _ _
    have result := lower _ (walk.evaluate m)
    omega
  · intro short
    refine ⟨?_, ?_⟩
    · clear minimal short
      induction shortest with
      | nil => exact .nil
      | snoc _ edge previous => exact .snoc previous (Or.inl edge)
    intro n trail
    let cover : List (Phase p q) :=
      (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr
    have covers (x : Phase p q) : x ∈ cover := by
      cases x with
      | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    have length : cover.length = p+q := by simp [cover]
    obtain ⟨cost, shifts, route, weight, few⟩ :=
      trail.exists_short_counted cover covers (fun _ _ _ h => h)
    rw [length] at few
    have limit : bound ≤ cost + shifts*m := by
      by_cases positive : 0 < shifts
      · have constraint := short cost shifts route positive few
        omega
      · have zero : shifts = 0 := by omega
        subst shifts
        simpa only [Nat.zero_mul, Nat.add_zero] using minimal cost (walks_with_fixed_origin route)
    omega

private theorem periodic_pulse_with_divisor (d t period : Nat) (hd : 0 < d)
    (divides : d ∣ period) (k : Nat) :
    fractionalPulse d t (k % period) = fractionalPulse d t k := by
  have remainder := period_reduces_to_remainder (fractionalPulse d t) d
    (fun j => fractionalPulse_periodic d t j hd)
  rw [remainder (k % period), remainder k, Nat.mod_mod_of_dvd k divides]

private def meanRemainder (d t k : Nat) : Int := (↑((k*t)%d) : Int)

private theorem meanRemainder_mod (d t period k : Nat) (divides : d ∣ period) :
    meanRemainder d t (k%period) = meanRemainder d t k := by
  unfold meanRemainder
  rw [Nat.mul_mod (k%period) t d, Nat.mod_mod_of_dvd k divides, ← Nat.mul_mod k t d]

private theorem scaled_slack (d extra k : Nat) (hd : 0 < d) :
    (extra : Int) = (d : Int) * (fixedRateSlack d (d+extra) k : Int) +
      meanRemainder d (d+extra) (k+1) - meanRemainder d (d+extra) k := by
  let t := d+extra
  have block (j : Nat) :
      meanRemainder d t j + (d : Int) * fractionalFloor d t j = (↑(j*t) : Int) := by
    simp only [meanRemainder, fractionalFloor, Int.ofNat_mul_ofNat, Int.ofNat_add_ofNat]
    rw [Nat.mod_add_div]
  have now := block k
  have next := block (k+1)
  rw [Nat.add_mul, Nat.one_mul, ← Int.ofNat_add_ofNat] at next
  rw [fixedRateSlack_exact d (d+extra) k hd (by omega)]
  change (extra : Int) = (d : Int) * (fractionalPulse d t k - 1) +
    meanRemainder d t (k+1) - meanRemainder d t k
  simp only [fractionalPulse, Int.mul_sub, Int.mul_one]
  have total : (t : Int) = (d : Int) + (extra : Int) := by
    simp [t]
  omega

private theorem scaled_clock_edges (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (x y : Phase p q) :
    let rem := phaseCorrection (meanRemainder d (d+extra)) (meanRemainder d (d+extra))
    let raw := RateLimitedEdge p q hp hq observed (fixedRateSlack d (d+extra)) (fixedRateSlack d (d+extra))
    let scaled := RateLimitedEdge p q hp hq (fun k => d*observed k) (fun _ => extra) (fun _ => extra)
    (∀ w, raw x y w → ∃ z, scaled x y z ∧ (z : Int) = (d : Int)*(w : Int) + rem x-rem y) ∧
    (∀ z, scaled x y z → ∃ w, raw x y w ∧ (z : Int) = (d : Int)*(w : Int) + rem x-rem y) := by
  let rem : Phase p q → Int := phaseCorrection (meanRemainder d (d+extra)) (meanRemainder d (d+extra))
  have left (k : Nat) : rem (leftAt p q hp k) = meanRemainder d (d+extra) k :=
    meanRemainder_mod d (d+extra) p k pDiv
  have right (k : Nat) : rem (rightAt p q hq k) = meanRemainder d (d+extra) k :=
    meanRemainder_mod d (d+extra) q k qDiv
  have obsSame (k : Nat)
      (direction : (x = leftAt p q hp k ∧ y = rightAt p q hq k) ∨
        (y = leftAt p q hp k ∧ x = rightAt p q hq k)) : rem x = rem y := by
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := direction
    · rw [left, right]
    · rw [left, right]
  dsimp only [rem] at left right obsSame
  dsimp only
  constructor
  · rintro w (obs | lr | rl | ls | rs)
    · obtain ⟨k, early, rfl, direction⟩ := obs
      refine ⟨d*observed k, Or.inl ⟨k, early, rfl, direction⟩, ?_⟩
      rw [← Int.ofNat_mul_ofNat, obsSame k direction]; omega
    · refine ⟨w, Or.inr (Or.inl lr), ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := lr
      rw [left, right]; simp
    · refine ⟨w, Or.inr (Or.inr (Or.inl rl)), ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := rl
      rw [left, right]; simp
    · obtain ⟨k, early, rfl, rfl, rfl⟩ := ls
      refine ⟨extra, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, early, rfl, rfl, rfl⟩))), ?_⟩
      rw [left, left]; exact scaled_slack d extra k hd
    · obtain ⟨k, early, rfl, rfl, rfl⟩ := rs
      refine ⟨extra, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, early, rfl, rfl, rfl⟩))), ?_⟩
      rw [right, right]; exact scaled_slack d extra k hd
  · rintro z (obs | lr | rl | ls | rs)
    · obtain ⟨k, early, rfl, direction⟩ := obs
      refine ⟨observed k, Or.inl ⟨k, early, rfl, direction⟩, ?_⟩
      rw [← Int.ofNat_mul_ofNat, obsSame k direction]; omega
    · refine ⟨z, Or.inr (Or.inl lr), ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := lr
      rw [left, right]; simp
    · refine ⟨z, Or.inr (Or.inr (Or.inl rl)), ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := rl
      rw [left, right]; simp
    · obtain ⟨k, early, rfl, rfl, rfl⟩ := ls
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, early, rfl, rfl, rfl⟩))), ?_⟩
      rw [left, left]; exact scaled_slack d z k hd
    · obtain ⟨k, early, rfl, rfl, rfl⟩ := rs
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, early, rfl, rfl, rfl⟩))), ?_⟩
      rw [right, right]; exact scaled_slack d z k hd

private theorem scaled_clock_walks (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (start finish : Phase p q) :
    let rem := phaseCorrection (meanRemainder d (d+extra)) (meanRemainder d (d+extra))
    let raw := RateLimitedEdge p q hp hq observed (fixedRateSlack d (d+extra)) (fixedRateSlack d (d+extra))
    let scaled := RateLimitedEdge p q hp hq (fun k => d*observed k) (fun _ => extra) (fun _ => extra)
    (∀ w, WeightedWalk raw start w finish →
      ∃ z, WeightedWalk scaled start z finish ∧ (z : Int) = (d : Int)*(w : Int) + rem start-rem finish) ∧
    (∀ z, WeightedWalk scaled start z finish →
      ∃ w, WeightedWalk raw start w finish ∧ (z : Int) = (d : Int)*(w : Int) + rem start-rem finish) := by
  dsimp only
  constructor
  · intro w walk
    induction walk with
    | nil => exact ⟨0, .nil, by simp⟩
    | @snoc w x y b _ link earlier =>
      obtain ⟨z, initial, price⟩ := earlier
      obtain ⟨a, last, endPrice⟩ := (scaled_clock_edges p q hp hq d extra hd pDiv qDiv observed x y).1 b link
      refine ⟨z+a, .snoc initial last, ?_⟩
      simp only [← Int.ofNat_add_ofNat, Int.mul_add]
      omega
  · intro z walk
    induction walk with
    | nil => exact ⟨0, .nil, by simp⟩
    | @snoc z x y a _ link earlier =>
      obtain ⟨w, initial, price⟩ := earlier
      obtain ⟨b, last, endPrice⟩ := (scaled_clock_edges p q hp hq d extra hd pDiv qDiv observed x y).2 a link
      refine ⟨w+b, .snoc initial last, ?_⟩
      simp only [← Int.ofNat_add_ofNat, Int.mul_add]
      omega

/-- At a same-tick query, scaling the observation allowances by the
common denominator gives uniform cycle edge weights and scales each path weight. -/
theorem rational_clock_walk_scaled (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let slack := fixedRateSlack d (d+extra)
    let raw := RateLimitedEdge p q hp hq observed slack slack
    let scaled := RateLimitedEdge p q hp hq (fun k => d*observed k) (fun _ => extra) (fun _ => extra)
    (∀ cost, WeightedWalk raw start cost finish → WeightedWalk scaled start (d*cost) finish) ∧
    (∀ weight, WeightedWalk scaled start weight finish →
      ∃ cost, WeightedWalk raw start cost finish ∧ weight = d*cost) := by
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  let rem : Phase p q → Int := phaseCorrection (meanRemainder d (d+extra)) (meanRemainder d (d+extra))
  have same : rem start = rem finish :=
    (meanRemainder_mod d (d+extra) q tick qDiv).trans (meanRemainder_mod d (d+extra) p tick pDiv).symm
  have transport := scaled_clock_walks p q hp hq d extra hd pDiv qDiv observed start finish
  dsimp only
  constructor
  · intro cost raw
    obtain ⟨z, scaled, price⟩ := transport.1 _ raw
    change (z : Int) = (d : Int)*(cost : Int) + rem start-rem finish at price
    rw [same, Int.ofNat_mul_ofNat] at price
    have eq : z = d*cost := by omega
    exact eq ▸ scaled
  · intro weight scaled
    obtain ⟨w, raw, price⟩ := transport.2 _ scaled
    change (weight : Int) = (d : Int)*(w : Int) + rem start-rem finish at price
    rw [same, Int.ofNat_mul_ofNat] at price
    exact ⟨w, raw, by omega⟩

/-- Uniform cycle weights compute the fixed rational mean bound after division
by the common denominator. -/
theorem rational_clock_shortest_scaled_iff (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d extra : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick cost : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let slack := fixedRateSlack d (d+extra)
    let IsShortest (edge : Phase p q → Phase p q → Nat → Prop) (weight : Nat) :=
      WeightedWalk edge start weight finish ∧
      ∀ w, WeightedWalk edge start w finish → weight ≤ w
    IsShortest (RateLimitedEdge p q hp hq observed slack slack) cost ↔
      IsShortest (RateLimitedEdge p q hp hq (fun k => d*observed k) (fun _ => extra) (fun _ => extra))
        (d*cost) := by
  obtain ⟨raise, lower⟩ := rational_clock_walk_scaled p q hp hq d extra hd pDiv qDiv observed tick
  dsimp only
  constructor
  · intro ⟨walk, least⟩
    refine ⟨raise _ walk, ?_⟩
    intro w target
    obtain ⟨base, trail, rfl⟩ := lower w target
    exact Nat.mul_le_mul_left d (least _ trail)
  · intro ⟨walk, least⟩
    obtain ⟨base, trail, eq⟩ := lower _ walk
    have same := Nat.eq_of_mul_eq_mul_left hd eq
    subst base
    exact ⟨trail, fun w route => Nat.le_of_mul_le_mul_left (least _ (raise _ route)) hd⟩

private theorem fixed_rate_cycle_witness (p q d t : Nat) (hp : 0 < p) (hq : 0 < q)
    (hd : 0 < d) (rate : d ≤ t) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (f g : Nat → Int) (fZero : f 0 = 0) (gZero : g 0 = 0)
    (fits : RateLimitedCorrections p q observed (fixedRateSlack d t) (fixedRateSlack d t) f g) :
    ∃ (step : TwoCycleStates p q → TwoCycleStates p q)
      (charge : TwoCycleStates p q → Int) (l r : TwoCycleStates p q),
      (∀ state, 0 < charge state) ∧
      clockOrbit step l p = l ∧ clockOrbit step r q = r ∧
      clockPrefixCharge step charge l p = fractionalFloor d t p ∧
      clockPrefixCharge step charge r q = fractionalFloor d t q ∧
      ∀ k, clockPrefixGap step charge l r k = f k - g k := by
  obtain ⟨_, fPeriod, gPeriod, _, fSlack, gSlack⟩ := fits
  have positive (side : Bool) : 0 < cyclePeriod p q side := by
    cases side
    · exact hp
    · exact hq
  let step := cycleStep p q positive
  let l := cycleStart p q positive false
  let r := cycleStart p q positive true
  let potential (state : TwoCycleStates p q) := if state.1 then g state.2.val else f state.2.val
  let charge (state : TwoCycleStates p q) :=
    fractionalPulse d t state.2.val + potential (step state) - potential state
  have lReturn : clockOrbit step l p = l := by
    dsimp only [step, l]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have rReturn : clockOrbit step r q = r := by
    dsimp only [step, r]
    rw [clockOrbit_two_cycles]
    simp [cyclePeriod, cycleStart]
  have leftPotential (k : Nat) : potential (clockOrbit step l k) = f k := by
    dsimp only [step, l]
    rw [clockOrbit_two_cycles]
    exact (period_reduces_to_remainder f p fPeriod k).symm
  have rightPotential (k : Nat) : potential (clockOrbit step r k) = g k := by
    dsimp only [step, r]
    rw [clockOrbit_two_cycles]
    exact (period_reduces_to_remainder g q gPeriod k).symm
  have leftPulse (k : Nat) : fractionalPulse d t (clockOrbit step l k).2.val =
      fractionalPulse d t k := by
    dsimp only [step, l]
    rw [clockOrbit_two_cycles]
    exact periodic_pulse_with_divisor d t p hd pDiv k
  have rightPulse (k : Nat) : fractionalPulse d t (clockOrbit step r k).2.val =
      fractionalPulse d t k := by
    dsimp only [step, r]
    rw [clockOrbit_two_cycles]
    exact periodic_pulse_with_divisor d t q hd qDiv k
  have leftPrefix (k : Nat) : clockPrefixCharge step charge l k = fractionalFloor d t k + f k := by
    induction k with
    | zero => simp [clockPrefixCharge, fractionalFloor, fZero]
    | succ k ih =>
      simp only [clockPrefixCharge, ih]
      change fractionalFloor d t k + f k + (fractionalPulse d t (clockOrbit step l k).2.val +
        potential (clockOrbit step l (k+1)) - potential (clockOrbit step l k)) = _
      rw [leftPulse, leftPotential, leftPotential]
      unfold fractionalPulse
      omega
  have rightPrefix (k : Nat) : clockPrefixCharge step charge r k = fractionalFloor d t k + g k := by
    induction k with
    | zero => simp [clockPrefixCharge, fractionalFloor, gZero]
    | succ k ih =>
      simp only [clockPrefixCharge, ih]
      change fractionalFloor d t k + g k + (fractionalPulse d t (clockOrbit step r k).2.val +
        potential (clockOrbit step r (k+1)) - potential (clockOrbit step r k)) = _
      rw [rightPulse, rightPotential, rightPotential]
      unfold fractionalPulse
      omega
  refine ⟨step, charge, l, r, ?_, lReturn, rReturn, ?_, ?_, ?_⟩
  · rintro ⟨side, phase⟩
    cases side
    · change 0 < fractionalPulse d t phase.val + f ((phase.val+1)%p) - f phase.val
      rw [← period_reduces_to_remainder f p fPeriod]
      have bound := fSlack _ phase.isLt
      rw [fixedRateSlack_exact d t _ hd rate] at bound
      omega
    · change 0 < fractionalPulse d t phase.val + g ((phase.val+1)%q) - g phase.val
      rw [← period_reduces_to_remainder g q gPeriod]
      have bound := gSlack _ phase.isLt
      rw [fixedRateSlack_exact d t _ hd rate] at bound
      omega
  · rw [leftPrefix, show f p = f 0 by simpa only [Nat.zero_add] using fPeriod 0, fZero, Int.add_zero]
  · rw [rightPrefix, show g q = g 0 by simpa only [Nat.zero_add] using gPeriod 0, gZero, Int.add_zero]
  · intro k
    unfold clockPrefixGap
    rw [leftPrefix, rightPrefix]
    omega

private theorem unit_slack (extra k : Nat) : fixedRateSlack 1 (1+extra) k = extra := by
  simp only [fixedRateSlack, fractionalPulse, fractionalFloor, Nat.div_one, Nat.add_mul,
    Nat.one_mul, ← Int.ofNat_add_ofNat]
  omega

private theorem scaled_base_divisible (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (observed : Nat → Nat) {x y : Phase p q} {weight steps : Nat}
    (path : CountedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k))
      (BaselineStepEdge p q hp hq 1 1) x weight steps y) : d ∣ weight := by
  induction path with
  | nil => exact Nat.dvd_zero _
  | constant _ link prior =>
    apply Nat.dvd_add prior
    rcases link with obs | lr | rl
    · obtain ⟨k, _, rfl, _⟩ := obs
      exact Nat.dvd_mul_right d (observed k)
    · obtain ⟨_, _, rfl⟩ := lr
      exact Nat.dvd_zero _
    · obtain ⟨_, _, rfl⟩ := rl
      exact Nat.dvd_zero _
  | growing _ link prior =>
    apply Nat.dvd_add prior
    obtain ⟨k, _, _, _, rfl⟩ | ⟨k, _, _, _, rfl⟩ := link
    · simpa only [unit_slack 0 k] using Nat.dvd_zero d
    · simpa only [unit_slack 0 k] using Nat.dvd_zero d

/-- A same-tick walk uses a multiple of the common denominator in cycle edges. -/
theorem scaled_query_step_count_divisible (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) {weight steps : Nat}
    (path : CountedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k))
      (BaselineStepEdge p q hp hq 1 1) (rightAt p q hq tick) weight steps (leftAt p q hp tick)) :
    d ∣ steps := by
  have route := path.evaluate 1
  rw [Nat.mul_one,
    ← rateLimited_eq_shifted p q hp hq (fun k => d*observed k) 1 1 1 (by omega) (by omega)] at route
  have unit : fixedRateSlack 1 (1+1*1) = fun _ => 1 := funext (unit_slack 1)
  rw [unit] at route
  obtain ⟨cost, _, eq⟩ := (rational_clock_walk_scaled p q hp hq d 1 hd pDiv qDiv observed tick).2 _ route
  have whole : d ∣ weight+steps := ⟨cost, eq⟩
  exact (Nat.dvd_add_iff_right (scaled_base_divisible p q hp hq d observed path)).2 whole

/-- The exact saturation test on the full common-denominator grid. Each
block of `d` directed steps costs one unit of excess numerator. -/
theorem rational_rate_clock_gap_saturation_iff (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed : Nat → Nat) (d extra bound : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q) (tick : Nat)
    (observation : WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k))
      (rightAt p q hq tick) (d*bound) (leftAt p q hp tick))
    (minimum : ∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k))
      (rightAt p q hq tick) n (leftAt p q hp tick) → d*bound ≤ n) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let slack := fixedRateSlack d (d+extra)
    let edge := RateLimitedEdge p q hp hq observed slack slack
    (WeightedWalk edge start bound finish ∧
      ∀ n, WeightedWalk edge start n finish → bound ≤ n) ↔
      ∀ base blocks, CountedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k))
          (BaselineStepEdge p q hp hq 1 1) start (d*base) (d*blocks) finish →
        0 < blocks → d*blocks < p+q → bound - base ≤ blocks*extra := by
  have scaled := rational_clock_shortest_scaled_iff p q hp hq d extra hd pDiv qDiv observed tick bound
  have paper := fixed_rate_clock_gap_saturation_iff p q hp hq (fun k => d*observed k)
    1 1 extra (d*bound) (by omega) (by omega) (rightAt p q hq tick) (leftAt p q hp tick) observation minimum
  have unit : fixedRateSlack 1 (1+1*extra) = fun _ => extra := by
    rw [Nat.one_mul]
    exact funext (unit_slack extra)
  dsimp only at scaled paper ⊢
  rw [scaled]
  rw [unit] at paper
  rw [paper]
  have price (base blocks : Nat) :
      d*bound - d*base ≤ d*blocks*extra ↔ bound - base ≤ blocks*extra := by
    rw [← Nat.mul_sub_left_distrib, Nat.mul_assoc]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h hd, Nat.mul_le_mul_left d⟩
  constructor
  · intro all base blocks route positive few
    have stepsPositive : 0 < d*blocks := Nat.mul_pos hd positive
    exact (price base blocks).1 (all _ _ route stepsPositive few)
  · intro perBlock weight steps route positive few
    obtain ⟨base, rfl⟩ := scaled_base_divisible p q hp hq d observed route
    obtain ⟨blocks, rfl⟩ := scaled_query_step_count_divisible p q hp hq d hd pDiv qDiv observed tick route
    have blockPositive : 0 < blocks := by
      cases blocks with
      | zero => simp at positive
      | succ => omega
    exact (price base blocks).2 (perBlock base blocks route blockPositive few)

private def midpointDefect (d t e k : Nat) : Int :=
  fractionalFloor d t k + fractionalFloor d (t + 2*e) k - 2 * fractionalFloor d (t + e) k

private theorem midpointDefect_period (d t e k p : Nat) (hd : 0 < d) (divides : d ∣ p) :
    midpointDefect d t e (k+p) = midpointDefect d t e k := by
  obtain ⟨m, rfl⟩ := divides
  simp only [midpointDefect, fractionalFloor_add _ _ _ _ hd, Nat.mul_add,
    ← Int.ofNat_add_ofNat]
  rw [show m * (2*e) = 2 * (m*e) by
    rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]]
  omega

private theorem midpointDefect_step (d t e k : Nat) (hd : 0 < d) (rate : d ≤ t) :
    (fixedRateSlack d t k : Int) + (fixedRateSlack d (t+2*e) k : Int) =
      2 * (fixedRateSlack d (t+e) k : Int) + midpointDefect d t e (k+1) - midpointDefect d t e k := by
  rw [fixedRateSlack_exact d t k hd rate, fixedRateSlack_exact d (t+2*e) k hd (by omega),
    fixedRateSlack_exact d (t+e) k hd (by omega)]
  simp only [fractionalPulse, midpointDefect]
  omega

private def MeanEdge (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d t : Nat) (observed : Nat → Nat) :
    Phase p q → Phase p q → Nat → Prop :=
  RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)

private theorem split_mean_edge (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d t e : Nat) (hd : 0 < d) (rate : d ≤ t) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (x y : Phase p q) (weight : Nat)
    (edge : MeanEdge p q hp hq d (t+e) observed x y weight) :
    let defect := phaseCorrection (midpointDefect d t e) (midpointDefect d t e)
    ∃ lo hi, MeanEdge p q hp hq d t observed x y lo ∧
      MeanEdge p q hp hq d (t+2*e) observed x y hi ∧
        (lo : Int) + (hi : Int) = 2*(weight : Int) + defect x - defect y := by
  let defect : Phase p q → Int := phaseCorrection (midpointDefect d t e) (midpointDefect d t e)
  have left (k : Nat) : defect (leftAt p q hp k) = midpointDefect d t e k :=
    (period_reduces_to_remainder _ p (fun j => midpointDefect_period d t e j p hd pDiv) k).symm
  have right (k : Nat) : defect (rightAt p q hq k) = midpointDefect d t e k :=
    (period_reduces_to_remainder _ q (fun j => midpointDefect_period d t e j q hd qDiv) k).symm
  change ∃ lo hi : Nat, _ ∧ _ ∧ (lo : Int) + (hi : Int) = 2*(weight : Int) + defect x - defect y
  rcases edge with obs | lr | rl | lstep | rstep
  · refine ⟨weight, weight, Or.inl obs, Or.inl obs, ?_⟩
    obtain ⟨k, _, _, direction | direction⟩ := obs
    · obtain ⟨rfl,rfl⟩ := direction
      rw [left, right]
      omega
    · obtain ⟨rfl,rfl⟩ := direction
      rw [left, right]
      omega
  · refine ⟨weight, weight, Or.inr (Or.inl lr), Or.inr (Or.inl lr), ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := lr
    rw [left, right]
    omega
  · refine ⟨weight, weight, Or.inr (Or.inr (Or.inl rl)), Or.inr (Or.inr (Or.inl rl)), ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := rl
    rw [left, right]
    omega
  · obtain ⟨k, early, rfl, rfl, rfl⟩ := lstep
    refine ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨k, early, rfl, rfl, rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨k, early, rfl, rfl, rfl⟩))), ?_⟩
    rw [left, left]
    exact midpointDefect_step d t e k hd rate
  · obtain ⟨k, early, rfl, rfl, rfl⟩ := rstep
    refine ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, early, rfl, rfl, rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨k, early, rfl, rfl, rfl⟩))), ?_⟩
    rw [right, right]
    exact midpointDefect_step d t e k hd rate

private theorem split_mean_walk (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d t e : Nat) (hd : 0 < d) (rate : d ≤ t) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) {start finish : Phase p q} {weight : Nat}
    (path : WeightedWalk (MeanEdge p q hp hq d (t+e) observed) start weight finish) :
    let defect := phaseCorrection (midpointDefect d t e) (midpointDefect d t e)
    ∃ lo hi, WeightedWalk (MeanEdge p q hp hq d t observed) start lo finish ∧
      WeightedWalk (MeanEdge p q hp hq d (t+2*e) observed) start hi finish ∧
        (lo : Int) + (hi : Int) = 2*(weight : Int) + defect start - defect finish := by
  dsimp only
  induction path with
  | nil => exact ⟨0, 0, .nil, .nil, by omega⟩
  | @snoc n x y w _ edge previous =>
    obtain ⟨lo, hi, lowWalk, highWalk, weights⟩ := previous
    obtain ⟨le, he, lowEdge, highEdge, weightsEdge⟩ :=
      split_mean_edge p q hp hq d t e hd rate pDiv qDiv observed x y w edge
    exact ⟨lo+le, hi+he, .snoc lowWalk lowEdge, .snoc highWalk highEdge, by omega⟩

/-- For equally spaced numerators at a common admissible denominator, the
exact directed gap is concave. -/
theorem rational_mean_gap_concave (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d t e : Nat) (hd : 0 < d) (rate : d ≤ t) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let Shortest (num cost : Nat) :=
      let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d num) (fixedRateSlack d num)
      WeightedWalk edge start cost finish ∧
      ∀ n, WeightedWalk edge start n finish → cost ≤ n
    ∀ lo mid hi, Shortest t lo → Shortest (t+e) mid → Shortest (t+2*e) hi → lo+hi ≤ 2*mid := by
  dsimp only
  intro lo mid hi low middle high
  obtain ⟨a, b, lowWalk, highWalk, weights⟩ :=
    split_mean_walk p q hp hq d t e hd rate pDiv qDiv observed middle.1
  have left := (period_reduces_to_remainder (midpointDefect d t e) p
    (fun j => midpointDefect_period d t e j p hd pDiv) tick).symm
  have right := (period_reduces_to_remainder (midpointDefect d t e) q
    (fun j => midpointDefect_period d t e j q hd qDiv) tick).symm
  change (a : Int) + (b : Int) = 2 * (mid : Int) +
    midpointDefect d t e (tick%q) - midpointDefect d t e (tick%p) at weights
  rw [left, right] at weights
  have lowBound := low.2 _ lowWalk
  have highBound := high.2 _ highWalk
  omega

private theorem compensated_periodic {S : Type u} (step : S → S) (charge : S → Int) (x : S)
    (d t period : Nat) (hd : 0 < d) (divides : d ∣ period)
    (returns : clockOrbit step x period = x)
    (total : clockPrefixCharge step charge x period = fractionalFloor d t period) (k : Nat) :
    clockPrefixCharge step charge x (k+period) - fractionalFloor d t (k+period) =
      clockPrefixCharge step charge x k - fractionalFloor d t k := by
  have periodDelta := archivePrefix_period_charge step charge x 0 period k
    (by simpa [clockOrbit] using returns)
  simp only [Nat.zero_add, clockPrefixCharge, Int.sub_zero] at periodDelta
  rw [total] at periodDelta
  obtain ⟨factor, periodEq⟩ := divides
  have floor := fractionalFloor_add d t k factor hd
  rw [← periodEq] at floor
  have quotient : fractionalFloor d t period = (↑(factor * t) : Int) := by
    rw [periodEq]
    unfold fractionalFloor
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  rw [← quotient] at floor
  omega

private theorem compensated_step_slack {S : Type u} (step : S → S) (charge : S → Int) (x : S)
    (d t k : Nat) (hd : 0 < d) (rate : d ≤ t) (positive : ∀ state, 0 < charge state) :
    (clockPrefixCharge step charge x k - fractionalFloor d t k) -
      (clockPrefixCharge step charge x (k+1) - fractionalFloor d t (k+1)) ≤
        (fixedRateSlack d t k : Int) := by
  have strict := positive (clockOrbit step x k)
  rw [fixedRateSlack_exact d t k hd rate]
  simp only [clockPrefixCharge, fractionalPulse]
  omega

private def meanLift (d t extra k : Nat) : Int :=
  fractionalFloor d t k + fractionalFloor d extra k - fractionalFloor d (t + extra) k

private theorem meanLift_shift (d t extra k periods : Nat) (hd : 0 < d) :
    meanLift d t extra (k + d * periods) = meanLift d t extra k := by
  simp only [meanLift, fractionalFloor_add _ _ _ _ hd, Nat.mul_add, ← Int.ofNat_add_ofNat]
  omega

private theorem meanLift_respects_steps (d t extra k : Nat) (hd : 0 < d) (rate : d ≤ t)
    (x y : Int) (valid : x - y ≤ (fixedRateSlack d t k : Int)) :
    (x + meanLift d t extra k) - (y + meanLift d t extra (k + 1)) ≤
      (fixedRateSlack d (t+extra) k : Int) := by
  rw [fixedRateSlack_exact d t k hd rate] at valid
  rw [fixedRateSlack_exact d (t+extra) k hd (by omega)]
  have extraNonnegative := fractionalPulse_nonnegative d extra k
  simp only [meanLift, fractionalPulse] at valid extraNonnegative ⊢
  omega

/-- A common extra nonnegative charge schedule preserves all observed gaps. -/
theorem rate_limited_corrections_lift (p q d t extra : Nat) (hd : 0 < d) (rate : d ≤ t)
    (divP : d ∣ p) (divQ : d ∣ q) (observed : Nat → Nat) (f g : Nat → Int)
    (valid : RateLimitedCorrections p q observed (fixedRateSlack d t) (fixedRateSlack d t) f g) :
    ∃ F G, RateLimitedCorrections p q observed (fixedRateSlack d (t+extra))
        (fixedRateSlack d (t+extra)) F G ∧
      ∀ k, F k - G k = f k - g k := by
  obtain ⟨origin, fPeriod, gPeriod, tested, fStep, gStep⟩ := valid
  let lift := meanLift d t extra
  have periodic (period : Nat) (divides : d ∣ period) (k : Nat) :
      lift (k+period) = lift k := by
    obtain ⟨periods, rfl⟩ := divides
    exact meanLift_shift d t extra k periods hd
  refine ⟨fun k => f k + lift k, fun k => g k + lift k, ?_, by intro k; dsimp only; omega⟩
  refine ⟨congrArg (fun x => x + lift 0) origin, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    rw [fPeriod, periodic p divP]
  · intro k
    dsimp only
    rw [gPeriod, periodic q divQ]
  · intro k early
    have result := tested k early
    dsimp only
    omega
  · intro k early
    exact meanLift_respects_steps d t extra k hd rate _ _ (fStep k early)
  · intro k early
    exact meanLift_respects_steps d t extra k hd rate _ _ (gStep k early)

/-- With a common denominator dividing the periods, the exact signed gap bound
is monotone as the numerator of the mean increases. -/
theorem fixed_rate_clock_gap_monotone (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d t extra : Nat) (hd : 0 < d) (rate : d ≤ t) (divP : d ∣ p) (divQ : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let low := RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
    let high := RateLimitedEdge p q hp hq observed (fixedRateSlack d (t+extra)) (fixedRateSlack d (t+extra))
    ∃ a b, WeightedWalk low start a finish ∧
      (∀ n, WeightedWalk low start n finish → a ≤ n) ∧ WeightedWalk high start b finish ∧
      (∀ n, WeightedWalk high start n finish → b ≤ n) ∧ a ≤ b := by
  obtain ⟨a, lowPath, lowLeast, _, f, g, _, _, fits, gap⟩ :=
    rate_limited_corrections_exact p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
      (rightAt p q hq tick) (leftAt p q hp tick)
  obtain ⟨b, highPath, highLeast, upper, _⟩ :=
    rate_limited_corrections_exact p q hp hq observed (fixedRateSlack d (t+extra)) (fixedRateSlack d (t+extra))
      (rightAt p q hq tick) (leftAt p q hp tick)
  obtain ⟨F, G, allFit, sameGap⟩ := rate_limited_corrections_lift p q d t extra hd rate divP divQ observed f g fits
  have left_value (u v : Nat → Int) (period : ∀ k, u (k+p) = u k) :
      phaseCorrection u v (leftAt p q hp tick) = u tick :=
    (period_reduces_to_remainder u p period tick).symm
  have right_value (u v : Nat → Int) (period : ∀ k, v (k+q) = v k) :
      phaseCorrection u v (rightAt p q hq tick) = v tick :=
    (period_reduces_to_remainder v q period tick).symm
  have highGap := upper F G allFit
  rw [left_value _ _ allFit.2.1, right_value _ _ allFit.2.2.1, sameGap] at highGap
  rw [left_value _ _ fits.2.1, right_value _ _ fits.2.2.1] at gap
  rw [gap] at highGap
  exact ⟨a, b, lowPath, lowLeast, highPath, highLeast, by omega⟩

/-- For fixed common mean `t / d ≥ 1`, the shortest directed observation
walk gives the exact signed left-minus-right gap at the query tick. -/
theorem fixed_rate_clock_gap_exact {S : Type u}
    (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d t : Nat) (hd : 0 < d) (rate : d ≤ t) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    ∃ cost, WeightedWalk edge start cost finish ∧
      (∀ n, WeightedWalk edge start n finish → cost ≤ n) ∧
      (∀ (step : S → S) (charge : S → Int) (l r : S),
        (∀ state, 0 < charge state) →
        clockOrbit step l p = l → clockOrbit step r q = r →
        clockPrefixCharge step charge l p = (↑(p * t / d) : Int) →
        clockPrefixCharge step charge r q = (↑(q * t / d) : Int) →
        (∀ k, k < p + q - Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ observed k) →
        clockPrefixGap step charge l r tick ≤ (cost : Int)) ∧
      (∃ (step : TwoCycleStates p q → TwoCycleStates p q)
        (charge : TwoCycleStates p q → Int) (l r : TwoCycleStates p q),
        (∀ state, 0 < charge state) ∧
        clockOrbit step l p = l ∧ clockOrbit step r q = r ∧
        clockPrefixCharge step charge l p = (↑(p * t / d) : Int) ∧
        clockPrefixCharge step charge r q = (↑(q * t / d) : Int) ∧
        (∀ k, k < p + q - Nat.gcd p q → (clockPrefixGap step charge l r k).natAbs ≤ observed k) ∧
        clockPrefixGap step charge l r tick = (cost : Int)) := by
  obtain ⟨cost, route, minimal, upper, f, g, fZero, gZero, fits, attained⟩ :=
    rate_limited_corrections_exact p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
      (rightAt p q hq tick) (leftAt p q hp tick)
  have phase_left (u v : Nat → Int) (periodic : ∀ k, u (k + p) = u k) :
      phaseCorrection u v (leftAt p q hp tick) = u tick :=
    (period_reduces_to_remainder u p periodic tick).symm
  have phase_right (u v : Nat → Int) (periodic : ∀ k, v (k + q) = v k) :
      phaseCorrection u v (rightAt p q hq tick) = v tick :=
    (period_reduces_to_remainder v q periodic tick).symm
  refine ⟨cost, route, minimal, ?_, ?_⟩
  · intro step charge l r positive lBack rBack lTotal rTotal tested
    let get (x : S) (k : Nat) := clockPrefixCharge step charge x k - fractionalFloor d t k
    have lPeriod (k : Nat) : get l (k+p) = get l k :=
      compensated_periodic step charge l d t p hd pDiv lBack lTotal k
    have rPeriod (k : Nat) : get r (k+q) = get r k :=
      compensated_periodic step charge r d t q hd qDiv rBack rTotal k
    have gap (k : Nat) : get l k - get r k = clockPrefixGap step charge l r k := by
      simp only [get, clockPrefixGap]
      omega
    have valid : RateLimitedCorrections p q observed (fixedRateSlack d t) (fixedRateSlack d t)
        (get l) (get r) := by
      refine ⟨by simp [get, clockPrefixCharge], lPeriod, rPeriod, ?_, ?_, ?_⟩
      · intro k short
        rw [gap]
        exact tested k short
      · intro k _
        exact compensated_step_slack step charge l d t k hd rate positive
      · intro k _
        exact compensated_step_slack step charge r d t k hd rate positive
    have bound := upper (get l) (get r) valid
    rwa [phase_left _ _ lPeriod, phase_right _ _ rPeriod, gap] at bound
  · obtain ⟨step, charge, l, r, positive, lBack, rBack, lTotal, rTotal, gap⟩ :=
      fixed_rate_cycle_witness p q d t hp hq hd rate pDiv qDiv observed f g fZero gZero fits
    obtain ⟨_, fPeriod, gPeriod, tested, _, _⟩ := fits
    refine ⟨step, charge, l, r, positive, lBack, rBack, lTotal, rTotal, ?_, ?_⟩
    · intro k short
      rw [gap]
      exact tested k short
    · rw [gap, ← phase_left f g fPeriod, ← phase_right f g gPeriod, attained]


private theorem clamp_gap_le (lo hi x y : Int) :
    ((min hi (max lo x)) - (min hi (max lo y))).natAbs ≤ (x - y).natAbs := by
  omega

private theorem fixedRateSlack_of_mean_bound (d t bound k : Nat) (hd : 0 < d)
    (meanBound : (bound+1)*d ≤ t) : bound ≤ fixedRateSlack d t k := by
  have holds : k*t + (bound+1)*d ≤ (k+1)*t := by
    calc
      _ ≤ k*t + t := Nat.add_le_add_left meanBound _
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have floors := Nat.div_le_div_right (c := d) holds
  rw [Nat.add_mul_div_right _ _ hd] at floors
  simp only [fixedRateSlack, fractionalPulse, fractionalFloor]
  omega

/-- Once the mean exceeds the observation-only bound by at least one, the
positive step costs no longer tighten the exact directed query bound. -/
theorem fixed_rate_clock_gap_saturates (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed : Nat → Nat) (tick : Nat) :
    let edge := WeightedOriginEdge p q hp hq observed
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    ∃ bound, WeightedWalk edge (commonOriginPhase p q hp finish) bound
        (commonOriginPhase p q hp start) ∧
      (∀ n, WeightedWalk edge (commonOriginPhase p q hp finish) n
        (commonOriginPhase p q hp start) → bound ≤ n) ∧
      ∀ (d t : Nat), 0 < d → (bound+1)*d ≤ t →
        let limited := RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
        WeightedWalk limited start bound finish ∧
          (∀ n, WeightedWalk limited start n finish → bound ≤ n) := by
  obtain ⟨bound, route, minimal, unrestricted, f, g, fZero, gZero, fPeriod, gPeriod,
    observedGap, absoluteGap⟩ := weighted_origin_gap_exact p q hp hq tick observed
  refine ⟨bound, route, minimal, ?_⟩
  intro d t hd meanBound
  obtain ⟨cost, limitedRoute, limitedMinimal, limitedUpper, u, v, _, _, uFits, exactCost⟩ :=
    rate_limited_corrections_exact p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t)
      (rightAt p q hq tick) (leftAt p q hp tick)
  have leftPhase (a b : Nat → Int) (periodic : ∀ k, a (k+p) = a k) :
      phaseCorrection a b (leftAt p q hp tick) = a tick :=
    (period_reduces_to_remainder a p periodic tick).symm
  have rightPhase (a b : Nat → Int) (periodic : ∀ k, b (k+q) = b k) :
      phaseCorrection a b (rightAt p q hq tick) = b tick :=
    (period_reduces_to_remainder b q periodic tick).symm
  obtain ⟨origin, uPeriod, vPeriod, uTested, _, _⟩ := uFits
  rw [leftPhase _ _ uPeriod, rightPhase _ _ vPeriod] at exactCost
  have costLe := unrestricted u v origin uPeriod vPeriod uTested
  have attained (a b : Nat → Int) (sameOrigin : a 0 = b 0)
      (aPeriod : ∀ k, a (k+p) = a k) (bPeriod : ∀ k, b (k+q) = b k)
      (tested : ∀ k, k < p+q-Nat.gcd p q → (a k-b k).natAbs ≤ observed k)
      (signedGap : a tick - b tick = (bound : Int)) : bound ≤ cost := by
    let clamp (x : Int) := min (a tick) (max (b tick) x)
    have ordered : b tick ≤ a tick := by omega
    have range (x : Int) : b tick ≤ clamp x ∧ clamp x ≤ a tick := by
      dsimp [clamp]
      omega
    have slack (x y : Int) (k : Nat) :
        clamp x - clamp y ≤ (fixedRateSlack d t k : Int) := by
      have first := (range x).2
      have second := (range y).1
      have stepBound := fixedRateSlack_of_mean_bound d t bound k hd meanBound
      omega
    have fits : RateLimitedCorrections p q observed (fixedRateSlack d t) (fixedRateSlack d t)
        (clamp ∘ a) (clamp ∘ b) :=
      ⟨congrArg clamp sameOrigin, fun k => congrArg clamp (aPeriod k),
        fun k => congrArg clamp (bPeriod k),
        fun k early => Nat.le_trans (clamp_gap_le (b tick) (a tick) (a k) (b k)) (tested k early),
        fun k _ => slack (a k) (a (k+1)) k, fun k _ => slack (b k) (b (k+1)) k⟩
    have upper := limitedUpper _ _ fits
    rw [leftPhase _ _ (fun k => congrArg clamp (aPeriod k)),
      rightPhase _ _ (fun k => congrArg clamp (bPeriod k))] at upper
    change clamp (a tick) - clamp (b tick) ≤ (cost : Int) at upper
    have clampHigh : clamp (a tick) = a tick := by dsimp [clamp]; omega
    have clampLow : clamp (b tick) = b tick := by dsimp [clamp]; omega
    rw [clampHigh, clampLow] at upper
    omega
  have boundLe : bound ≤ cost := by
    by_cases nonnegative : g tick ≤ f tick
    · exact attained f g (fZero.trans gZero.symm) fPeriod gPeriod observedGap (by omega)
    · refine attained (fun k => -f k) (fun k => -g k)
        (by rw [fZero, gZero]) (fun k => congrArg Int.neg (fPeriod k))
        (fun k => congrArg Int.neg (gPeriod k)) ?_ (by omega)
      intro k early
      have test := observedGap k early
      omega
  have equal : cost = bound := by omega
  exact ⟨equal ▸ limitedRoute, equal ▸ limitedMinimal⟩

private theorem concave_nat_sequence_bounds (f : Nat → Nat) (bound cutoff : Nat)
    (concave : ∀ k, f k + f (k+2) ≤ 2 * f (k+1))
    (eventually : ∀ k, cutoff ≤ k → f k = bound) :
    ∀ n, min n bound ≤ f n ∧ f n ≤ bound := by
  have stepMonotone (n : Nat) : f n ≤ f (n+1) := by
    by_cases ordered : f n ≤ f (n+1)
    · exact ordered
    have decreases : f (n+1) < f n := by omega
    have descending (k : Nat) : f (n+k+1) < f (n+k) := by
      induction k with
      | zero => simpa only [Nat.add_zero] using decreases
      | succ k previous =>
        have valid := concave (n+k)
        change f (n + (k+1) + 1) < f (n + (k+1))
        rw [show n + (k+1) + 1 = n+k+2 by omega, show n + (k+1) = n+k+1 by omega]
        omega
    have drop (k : Nat) : f (n+k) + k ≤ f n := by
      induction k with
      | zero => simp
      | succ k previous =>
        have lower := descending k
        change f (n + (k+1)) + (k+1) ≤ f n
        rw [show n + (k+1) = n+k+1 by omega]
        omega
    have impossible := drop (f n + 1)
    omega
  have allMonotone (n m : Nat) (ordered : n ≤ m) : f n ≤ f m := by
    induction ordered with
    | refl => exact Nat.le_refl _
    | step _ previous => exact Nat.le_trans previous (stepMonotone _)
  have upper (n : Nat) : f n ≤ bound := by
    have future := allMonotone n (n+cutoff) (by omega)
    rw [eventually (n+cutoff) (by omega)] at future
    exact future
  have grows (n : Nat) (early : f n < bound) : f n < f (n+1) := by
    by_cases growing : f n < f (n+1)
    · exact growing
    have stops : f (n+1) ≤ f n := by omega
    have nonincrease (k : Nat) : f (n+k+1) ≤ f (n+k) := by
      induction k with
      | zero => simpa only [Nat.add_zero] using stops
      | succ k prior =>
        have valid := concave (n+k)
        change f (n + (k+1) + 1) ≤ f (n + (k+1))
        rw [show n + (k+1) + 1 = n+k+2 by omega, show n + (k+1) = n+k+1 by omega]
        omega
    have stays (k : Nat) : f (n+k) ≤ f n := by
      induction k with
      | zero => simp
      | succ k prior =>
        have later := nonincrease k
        change f (n + (k+1)) ≤ f n
        rw [show n + (k+1) = n+k+1 by omega]
        omega
    have future := stays cutoff
    rw [eventually (n+cutoff) (by omega)] at future
    omega
  intro n
  refine ⟨?_, upper n⟩
  induction n with
  | zero => simp
  | succ n prior =>
    by_cases early : f n < bound
    · have growth := grows n early
      omega
    · have larger := stepMonotone n
      omega

/-- If the observation-only gap is `C`, a mean of `1 + C / d` suffices.
At the intermediate mean `1 + extra / d` the signed bound is at least
`min extra C`. -/
theorem fixed_rate_clock_gap_saturates_at_fractional_threshold
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d : Nat) (hd : 0 < d)
    (pDiv : d ∣ p) (qDiv : d ∣ q) (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let only := WeightedOriginEdge p q hp hq observed
    ∃ bound, WeightedWalk only (commonOriginPhase p q hp finish) bound
        (commonOriginPhase p q hp start) ∧
      (∀ n, WeightedWalk only (commonOriginPhase p q hp finish) n
        (commonOriginPhase p q hp start) → bound ≤ n) ∧
      ∀ extra : Nat,
        let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d (d+extra))
          (fixedRateSlack d (d+extra))
        ∃ exactGap, WeightedWalk edge start exactGap finish ∧
          (∀ n, WeightedWalk edge start n finish → exactGap ≤ n) ∧
          min extra bound ≤ exactGap ∧ exactGap ≤ bound := by
  classical
  obtain ⟨bound, route, minimal, saturate⟩ := fixed_rate_clock_gap_saturates p q hp hq observed tick
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  let edge (extra : Nat) := RateLimitedEdge p q hp hq observed
          (fixedRateSlack d (d+extra)) (fixedRateSlack d (d+extra))
  have optimum (extra : Nat) :
      ∃ n, WeightedWalk (edge extra) start n finish ∧
        ∀ m, WeightedWalk (edge extra) start m finish → n ≤ m := by
    obtain ⟨n, path, least, _⟩ := rate_limited_corrections_exact p q hp hq observed
      (fixedRateSlack d (d+extra)) (fixedRateSlack d (d+extra)) start finish
    exact ⟨n, path, least⟩
  let f (extra : Nat) := Classical.choose (optimum extra)
  have spec (extra : Nat) : WeightedWalk (edge extra) start (f extra) finish ∧
      ∀ m, WeightedWalk (edge extra) start m finish → f extra ≤ m :=
    Classical.choose_spec (optimum extra)
  have concave (extra : Nat) : f extra + f (extra+2) ≤ 2*f (extra+1) := by
    have check := rational_mean_gap_concave p q hp hq d (d+extra) 1 hd (by omega)
      pDiv qDiv observed tick
    exact check _ _ _
      (spec extra)
      (by simpa only [Nat.add_assoc] using spec (extra+1))
      (by simpa only [Nat.mul_one, Nat.add_assoc] using spec (extra+2))
  have eventually (extra : Nat) (enough : (bound+1)*d ≤ extra) : f extra = bound := by
    obtain ⟨path, best⟩ := saturate d (d+extra) hd (by omega)
    exact Nat.le_antisymm ((spec extra).2 _ path) (best _ (spec extra).1)
  refine ⟨bound, route, minimal, fun extra => ⟨f extra, (spec extra).1, (spec extra).2, ?_⟩⟩
  exact concave_nat_sequence_bounds f bound ((bound+1)*d) concave eventually extra

private def requiredNumeratorExcess (observationWeight baselineWeight blocks : Nat) : Nat :=
  (observationWeight - baselineWeight + blocks - 1) / blocks

private theorem requiredNumeratorExcess_le_iff (bound baseline blocks extra : Nat)
    (positive : 0 < blocks) :
    requiredNumeratorExcess bound baseline blocks ≤ extra ↔ bound - baseline ≤ blocks * extra := by
  rw [requiredNumeratorExcess, Nat.div_le_iff_le_mul positive, Nat.mul_comm extra blocks]
  omega

private def meanThresholdExcess (bound : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (baseline, blocks) :: tail =>
    max (requiredNumeratorExcess bound baseline blocks) (meanThresholdExcess bound tail)

private theorem meanThresholdExcess_le_iff (bound extra : Nat) (layers : List (Nat × Nat))
    (positive : ∀ baseline blocks, (baseline, blocks) ∈ layers → 0 < blocks) :
    meanThresholdExcess bound layers ≤ extra ↔
      ∀ baseline blocks, (baseline, blocks) ∈ layers → bound - baseline ≤ blocks * extra := by
  induction layers with
  | nil => simp [meanThresholdExcess]
  | cons entry rest prior =>
    obtain ⟨baseline, blocks⟩ := entry
    have thisPositive := positive baseline blocks (List.mem_cons.mpr (Or.inl rfl))
    have restPositive (b k : Nat) (member : (b,k) ∈ rest) : 0 < k :=
      positive b k (List.mem_cons.mpr (Or.inr member))
    rw [meanThresholdExcess, Nat.max_le, requiredNumeratorExcess_le_iff _ _ _ _ thisPositive, prior restPositive]
    constructor
    · intro ⟨first, others⟩ b k member
      rcases List.mem_cons.mp member with firstPair | inRest
      · cases firstPair
        exact first
      · exact others b k inRest
    · intro all
      exact ⟨all baseline blocks (List.mem_cons.mpr (Or.inl rfl)),
        fun b k member => all b k (List.mem_cons.mpr (Or.inr member))⟩

private def packPhase {p q : Nat} : Phase p q → Fin (p+q) :=
  Sum.elim (Fin.castAdd q) (Fin.natAdd p)

private def unpackPhase {p q : Nat} : Fin (p+q) → Phase p q :=
  Fin.addCases Sum.inl Sum.inr

private theorem unpack_pack_phase {p q : Nat} (phase : Phase p q) :
    unpackPhase (packPhase phase) = phase := by
  cases phase with
  | inl i => exact Fin.addCases_left i
  | inr i => exact Fin.addCases_right i

private theorem pack_unpack_phase {p q : Nat} (index : Fin (p+q)) :
    packPhase (unpackPhase (p := p) (q := q) index) = index := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) index
  · unfold unpackPhase
    rw [Fin.addCases_left]
    rfl
  · unfold unpackPhase
    rw [Fin.addCases_right]
    rfl

private theorem unit_slack_zero (k : Nat) : fixedRateSlack 1 1 k = 0 := by
  simp [fixedRateSlack, fractionalPulse, fractionalFloor]

private def unitCycleArcs (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    List (Fin (p+q) × Fin (p+q) × Nat) :=
  (List.finRange p).map (fun i => (packPhase (leftAt p q hp (i.val+1)), packPhase (leftAt p q hp i.val), 0)) ++
  (List.finRange q).map (fun i => (packPhase (rightAt p q hq (i.val+1)), packPhase (rightAt p q hq i.val), 0))

private theorem unitCycleArcs_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (a b : Fin (p+q)) (weight : Nat) :
    (a,b,weight) ∈ unitCycleArcs p q hp hq ↔
      BaselineStepEdge p q hp hq 1 1 (unpackPhase a) (unpackPhase b) weight := by
  constructor
  · intro entry
    rw [unitCycleArcs, List.mem_append] at entry
    rcases entry with left | right
    · obtain ⟨i, _, h⟩ := List.mem_map.mp left
      cases h
      exact Or.inl ⟨i.val, i.isLt, unpack_pack_phase _, unpack_pack_phase _, (unit_slack_zero _).symm⟩
    · obtain ⟨i, _, h⟩ := List.mem_map.mp right
      cases h
      exact Or.inr ⟨i.val, i.isLt, unpack_pack_phase _, unpack_pack_phase _, (unit_slack_zero _).symm⟩
  · rintro (⟨k, early, fromPhase, toPhase, rfl⟩ | ⟨k, early, fromPhase, toPhase, rfl⟩)
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨⟨k,early⟩, List.mem_finRange _, ?_⟩)
      rw [← fromPhase, ← toPhase, pack_unpack_phase, pack_unpack_phase, unit_slack_zero]
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨⟨k,early⟩, List.mem_finRange _, ?_⟩)
      rw [← fromPhase, ← toPhase, pack_unpack_phase, pack_unpack_phase, unit_slack_zero]

private theorem WeightedWalk.mapVertices {V W : Type} {source : V → V → Nat → Prop}
    {target : W → W → Nat → Prop} (map : V → W)
    (edgeMap : ∀ a b w, source a b w → target (map a) (map b) w)
    {a b : V} {w : Nat} (path : WeightedWalk source a w b) :
    WeightedWalk target (map a) w (map b) := by
  induction path with
  | nil => exact .nil
  | snoc _ step prior => exact .snoc prior (edgeMap _ _ _ step)

private theorem CountedWalk.mapVertices {V W : Type} {fixed step : V → V → Nat → Prop}
    {fixed' step' : W → W → Nat → Prop} (map : V → W)
    (fixedMap : ∀ a b w, fixed a b w → fixed' (map a) (map b) w)
    (stepMap : ∀ a b w, step a b w → step' (map a) (map b) w)
    {a b : V} {w k : Nat} (path : CountedWalk fixed step a w k b) :
    CountedWalk fixed' step' (map a) w k (map b) := by
  induction path with
  | nil => exact .nil
  | constant _ step prior => exact .constant prior (fixedMap _ _ _ step)
  | growing _ step prior => exact .growing prior (stepMap _ _ _ step)

private def scaledCountedWalkCosts (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observationCosts : Phase p q → Phase p q → Option Nat)
    (start finish : Phase p q) (count : Nat) : Option Nat :=
  (countedWalkLayerTable (unitCycleArcs p q hp hq)
    (fun a b => observationCosts (unpackPhase a) (unpackPhase b)) (packPhase start) count)[(packPhase finish).val]

private theorem scaledCountedWalkCosts_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (fixed : Phase p q → Phase p q → Nat → Prop)
    (observationCosts : Phase p q → Phase p q → Option Nat)
    (observationExact : ∀ a b, ExactMinimum (fun w => WeightedWalk fixed a w b) (observationCosts a b))
    (start finish : Phase p q) (count : Nat) :
    ExactMinimum
      (fun w => CountedWalk fixed (BaselineStepEdge p q hp hq 1 1) start w count finish)
      (scaledCountedWalkCosts p q hp hq observationCosts start finish count) := by
  let indexedFixed (a b : Fin (p+q)) (w : Nat) := fixed (unpackPhase a) (unpackPhase b) w
  let indexedStep (a b : Fin (p+q)) (w : Nat) :=
    BaselineStepEdge p q hp hq 1 1 (unpackPhase a) (unpackPhase b) w
  have obs (a b : Fin (p+q)) :
      ExactMinimum (fun w => WeightedWalk indexedFixed a w b)
        (observationCosts (unpackPhase a) (unpackPhase b)) := by
    obtain ⟨valid, least⟩ := observationExact (unpackPhase a) (unpackPhase b)
    constructor
    · intro w found
      have trace := (valid w found).mapVertices packPhase (target := indexedFixed) (by
        intro x y n link
        simpa [indexedFixed, unpack_pack_phase] using link)
      simpa only [pack_unpack_phase] using trace
    · intro w path
      exact least w (path.mapVertices unpackPhase (source := indexedFixed) (fun _ _ _ link => link))
  have evaluated := countedWalkLayerTable_exact
    (fixed := indexedFixed) (step := indexedStep) (unitCycleArcs p q hp hq)
    (unitCycleArcs_exact p q hp hq)
    (fun a b => observationCosts (unpackPhase a) (unpackPhase b)) obs (packPhase start) (packPhase finish) count
  obtain ⟨valid, least⟩ := evaluated
  constructor
  · intro w found
    have trace := (valid w found).mapVertices unpackPhase
      (fixed := indexedFixed) (step := indexedStep)
      (fixed' := fixed) (step' := BaselineStepEdge p q hp hq 1 1)
      (fun _ _ _ link => link) (fun _ _ _ link => link)
    simpa only [unpack_pack_phase] using trace
  · intro w path
    apply least w
    apply path.mapVertices packPhase
    · intro a b cost edge
      simpa [indexedFixed, unpack_pack_phase] using edge
    · intro a b cost edge
      simpa [indexedStep, unpack_pack_phase] using edge

private theorem unscaledCountedWalkCosts_exact
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d : Nat) (hd : 0 < d)
    (observed : Nat → Nat) (observationCosts : Phase p q → Phase p q → Option Nat)
    (observationExact : ∀ a b, ExactMinimum
      (fun w => WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k)) a w b)
      (observationCosts a b))
    (start finish : Phase p q) (blocks : Nat) :
    ExactMinimum (fun w => CountedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k))
      (BaselineStepEdge p q hp hq 1 1) start (d*w) (d*blocks) finish)
      ((scaledCountedWalkCosts p q hp hq observationCosts start finish (d*blocks)).map (· / d)) := by
  obtain ⟨valid, least⟩ := scaledCountedWalkCosts_exact p q hp hq _ observationCosts
    observationExact start finish (d*blocks)
  constructor
  · intro w result
    obtain ⟨raw, found, rfl⟩ := Option.map_eq_some_iff.mp result
    have route := valid raw found
    obtain ⟨base, rfl⟩ := scaled_base_divisible p q hp hq d observed route
    simpa only [Nat.mul_div_cancel_left _ hd] using route
  · intro w route
    obtain ⟨best, found, bound⟩ := least _ route
    have trace := valid _ found
    obtain ⟨base, rfl⟩ := scaled_base_divisible p q hp hq d observed trace
    refine ⟨base, ?_, Nat.le_of_mul_le_mul_left bound hd⟩
    simp only [found, Option.map_some, Nat.mul_div_cancel_left _ hd]

private def advanceLayerTable {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (observationCosts : Fin n → Fin n → Option Nat)
    (table : Vector (Option Nat) n) : Nat → Vector (Option Nat) n
  | 0 => table
  | k+1 =>
    let previous := advanceLayerTable arcs observationCosts table k
    nextCountedLayer arcs observationCosts previous

private theorem advance_countedWalkLayerTable {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (observationCosts : Fin n → Fin n → Option Nat) (start : Fin n) (current advance : Nat) :
    advanceLayerTable arcs observationCosts (countedWalkLayerTable arcs observationCosts start current) advance =
      countedWalkLayerTable arcs observationCosts start (current+advance) := by
  induction advance with
  | zero => rfl
  | succ k prior =>
    rw [show current + (k+1) = (current+k)+1 by omega]
    simp only [advanceLayerTable, prior, countedWalkLayerTable]

private def collectLayerPrices {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (observationCosts : Fin n → Fin n → Option Nat) (finish : Fin n) (d : Nat) :
    Nat → Nat → Vector (Option Nat) n → List (Nat × Nat)
  | 0, _, _ => []
  | rows+1, block, table =>
    let next := advanceLayerTable arcs observationCosts table d
    let rest := collectLayerPrices arcs observationCosts finish d rows (block+1) next
    match next[finish.val] with
    | none => rest
    | some weight => (weight/d,block+1) :: rest

private theorem collectLayerPrices_mem {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (observationCosts : Fin n → Fin n → Option Nat) (start finish : Fin n) (d : Nat)
    (rows current baseline block : Nat) :
    let table := countedWalkLayerTable arcs observationCosts start (d*current)
    let cost := fun k => (countedWalkLayerTable arcs observationCosts start (d*k))[finish.val]
    (baseline,block) ∈ collectLayerPrices arcs observationCosts finish d rows current table ↔
      current < block ∧ block ≤ current+rows ∧ (cost block).map (· / d) = some baseline := by
  dsimp only
  induction rows generalizing current with
  | zero =>
    simp only [collectLayerPrices, List.not_mem_nil, Nat.add_zero, false_iff, not_and]
    exact fun h le _ => absurd le (Nat.not_le_of_gt h)
  | succ rows prior =>
    simp only [collectLayerPrices, advance_countedWalkLayerTable, ← Nat.mul_succ]
    cases e : (countedWalkLayerTable arcs observationCosts start (d*(current+1)))[finish.val] with
    | none =>
      rw [prior (current+1)]
      constructor
      · intro ⟨after, before, found⟩
        exact ⟨by omega, by omega, found⟩
      · intro ⟨after, before, found⟩
        have different : block ≠ current+1 := by
          intro same
          rw [same,e] at found
          cases found
        exact ⟨by omega, by omega, found⟩
    | some weight =>
      rw [List.mem_cons, prior (current+1)]
      constructor
      · rintro (same | ⟨after,before,found⟩)
        · have blockEq := congrArg Prod.snd same
          have costEq := congrArg Prod.fst same
          dsimp only at blockEq costEq
          subst block baseline
          exact ⟨by omega, by omega, by rw [e]; rfl⟩
        · exact ⟨by omega, by omega, found⟩
      · intro ⟨after,before,found⟩
        by_cases same : block = current+1
        · subst block
          rw [e] at found
          have costEq := Option.some.inj found
          exact Or.inl (by simp [costEq])
        · exact Or.inr ⟨by omega, by omega, found⟩

private def maximumLayerPrice {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (dist : Fin n → Fin n → Option Nat) (finish : Fin n) (d bound : Nat) :
    Nat → Nat → Vector (Option Nat) n → Nat → Nat
  | 0, _, _, best => best
  | remaining + 1, block, table, best =>
    if bound ≤ (block + 1) * best then best
    else
      let next := advanceLayerTable arcs dist table d
      let updated := match next[finish.val] with
        | none => best
        | some weight => max best (requiredNumeratorExcess bound (weight / d) (block + 1))
      maximumLayerPrice arcs dist finish d bound remaining (block + 1) next updated

private theorem collectLayerPrices_above {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (dist : Fin n → Fin n → Option Nat) (finish : Fin n) (d : Nat)
    (rows block : Nat) (table : Vector (Option Nat) n) {baseline k : Nat}
    (member : (baseline, k) ∈ collectLayerPrices arcs dist finish d rows block table) :
    block < k := by
  induction rows generalizing block table with
  | zero => simp [collectLayerPrices] at member
  | succ rows previous =>
    simp only [collectLayerPrices] at member
    split at member
    · exact Nat.lt_trans (Nat.lt_succ_self _) (previous _ _ member)
    · rcases List.mem_cons.mp member with same | later
      · cases same
        omega
      · exact Nat.lt_trans (Nat.lt_succ_self _) (previous _ _ later)

private theorem maximumLayerPrice_eq {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (dist : Fin n → Fin n → Option Nat) (finish : Fin n) (d bound : Nat)
    (rows block : Nat) (table : Vector (Option Nat) n) (best : Nat) :
    maximumLayerPrice arcs dist finish d bound rows block table best =
      max best (meanThresholdExcess bound (collectLayerPrices arcs dist finish d rows block table)) := by
  induction rows generalizing block table best with
  | zero => simp [maximumLayerPrice, collectLayerPrices, meanThresholdExcess]
  | succ rows previous =>
    simp only [maximumLayerPrice]
    split
    · rename_i enough
      symm
      apply Nat.max_eq_left
      apply (meanThresholdExcess_le_iff bound best _
        (fun _ k member => Nat.lt_of_le_of_lt (Nat.zero_le block)
          (collectLayerPrices_above arcs dist finish d (rows + 1) block table member))).2
      intro baseline k member
      have before := collectLayerPrices_above arcs dist finish d (rows + 1) block table member
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans enough
        (Nat.mul_le_mul_right best (Nat.succ_le_of_lt before)))
    · simp only [collectLayerPrices]
      cases value : (advanceLayerTable arcs dist table d)[finish.val] with
      | none => simpa only [value] using previous (block + 1) (advanceLayerTable arcs dist table d) best
      | some weight =>
        simp only [meanThresholdExcess]
        rw [previous, Nat.max_assoc]

/-- Compute the least excess numerator on the common-denominator grid.
The supplied observation matrix contains distances multiplied by the denominator. -/
def rationalSaturationExcess (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d : Nat)
    (observationCosts : Phase p q → Phase p q → Option Nat) (tick bound : Nat) : Nat :=
  let start := packPhase (rightAt p q hq tick)
  let finish := packPhase (leftAt p q hp tick)
  let limit := (p+q-1)/d
  let costs := fun a b => observationCosts (unpackPhase a) (unpackPhase b)
  let arcs := unitCycleArcs p q hp hq
  maximumLayerPrice arcs costs finish d bound limit 0 (countedWalkLayerTable arcs costs start 0) 0

/-- With exact observation distances, saturation occurs precisely at and above
the computed excess numerator. -/
theorem rationalSaturationExcess_exact
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (observationCosts : Phase p q → Phase p q → Option Nat)
    (observationExact : ∀ a b, ExactMinimum
      (fun w => WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k)) a w b)
      (observationCosts a b))
    (tick bound extra : Nat)
    (queryObservation : observationCosts (rightAt p q hq tick) (leftAt p q hp tick) = some (d*bound)) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let slack := fixedRateSlack d (d+extra)
    let edge := RateLimitedEdge p q hp hq observed slack slack
    rationalSaturationExcess p q hp hq d observationCosts tick bound ≤ extra ↔
      WeightedWalk edge start bound finish ∧
        ∀ n, WeightedWalk edge start n finish → bound ≤ n := by
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  let Obs := ObservationOnlyEdge p q hp hq (fun k => d*observed k)
  let rows := (p+q-1)/d
  let indexedCosts := fun a b => observationCosts (unpackPhase a) (unpackPhase b)
  let arcs := unitCycleArcs p q hp hq
  let initial := countedWalkLayerTable arcs indexedCosts (packPhase start) 0
  let entries := collectLayerPrices arcs indexedCosts (packPhase finish) d rows 0 initial
  let price (k : Nat) :=
    (scaledCountedWalkCosts p q hp hq observationCosts start finish (d*k)).map (· / d)
  obtain ⟨valid, least⟩ := observationExact start finish
  have shortest : WeightedWalk Obs start (d*bound) finish := valid _ queryObservation
  have best (w : Nat) (route : WeightedWalk Obs start w finish) : d*bound ≤ w := by
    obtain ⟨cost, found, lower⟩ := least w route
    rw [queryObservation] at found
    have equal := Option.some.inj found
    subst cost
    exact lower
  have formula := rational_rate_clock_gap_saturation_iff p q hp hq observed d extra bound hd pDiv qDiv
    tick shortest best
  have costs (blocks : Nat) := unscaledCountedWalkCosts_exact p q hp hq d hd observed observationCosts
    observationExact start finish blocks
  have within (blocks : Nat) : blocks ≤ rows ↔ d*blocks < p+q := by
    change blocks ≤ (p+q-1)/d ↔ _
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm blocks d]
    omega
  have stored (weight blocks : Nat) :
      (weight,blocks) ∈ entries ↔ 0 < blocks ∧ d*blocks < p+q ∧ price blocks = some weight := by
    have layer := collectLayerPrices_mem arcs indexedCosts (packPhase start) (packPhase finish) d
      rows 0 weight blocks
    simpa only [Nat.mul_zero, Nat.zero_add, within blocks, price, scaledCountedWalkCosts, entries, initial] using layer
  dsimp only at formula ⊢
  rw [formula]
  change maximumLayerPrice arcs indexedCosts (packPhase finish) d bound rows 0 initial 0 ≤ extra ↔ _
  rw [maximumLayerPrice_eq, Nat.zero_max]
  change meanThresholdExcess bound entries ≤ extra ↔ _
  rw [meanThresholdExcess_le_iff bound extra entries (fun w k h => ((stored w k).1 h).1)]
  constructor
  · intro all weight blocks path positive fits
    obtain ⟨bestWeight, found, lower⟩ := (costs blocks).2 _ path
    have constraint := all bestWeight blocks ((stored bestWeight blocks).2 ⟨positive,fits,found⟩)
    omega
  · intro constraints weight blocks member
    obtain ⟨positive, fits, found⟩ := (stored weight blocks).1 member
    exact constraints weight blocks ((costs blocks).1 _ found) positive fits

/-- Observations preserve the residue of a phase modulo the common period
divisor, and each directed cycle edge decreases that residue by one. -/
private theorem query_step_count_gcd (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (observed : Nat → Nat) (tick : Nat) {weight count : Nat}
    (walk : CountedWalk (ObservationOnlyEdge p q hp hq observed)
      (BaselineStepEdge p q hp hq 1 1) (rightAt p q hq tick) weight count (leftAt p q hp tick)) :
    Nat.gcd p q ∣ count := by
  let g := Nat.gcd p q
  let index : Phase p q → Nat := Sum.elim Fin.val Fin.val
  have leftResidue (k : Nat) : index (leftAt p q hp k) % g = k % g :=
    Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left p q)
  have rightResidue (k : Nat) : index (rightAt p q hq k) % g = k % g :=
    Nat.mod_mod_of_dvd k (Nat.gcd_dvd_right p q)
  have fixedResidue {a b w} (edge : ObservationOnlyEdge p q hp hq observed a b w) :
      index b % g = index a % g := by
    rcases edge with ⟨k, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    all_goals rw [leftResidue, rightResidue]
  have stepResidue {a b w} (edge : BaselineStepEdge p q hp hq 1 1 a b w) :
      (1 + index b) % g = index a % g := by
    rcases edge with ⟨k, _, rfl, rfl, _⟩ | ⟨k, _, rfl, rfl, _⟩
    · rw [leftResidue, Nat.add_mod_eq_add_mod_left 1 (leftResidue k), Nat.add_comm 1 k]
    · rw [rightResidue, Nat.add_mod_eq_add_mod_left 1 (rightResidue k), Nat.add_comm 1 k]
  have preserves {a b w n} (path : CountedWalk (ObservationOnlyEdge p q hp hq observed)
      (BaselineStepEdge p q hp hq 1 1) a w n b) : (n + index b) % g = index a % g := by
    induction path with
    | nil => simp only [Nat.zero_add]
    | constant _ edge previous =>
      exact (Nat.add_mod_eq_add_mod_left _ (fixedResidue edge)).trans previous
    | growing _ edge previous =>
      rw [Nat.add_assoc, Nat.add_mod_eq_add_mod_left _ (stepResidue edge), previous]
  have residue := preserves walk
  rw [Nat.add_mod_eq_add_mod_left count (leftResidue tick), rightResidue] at residue
  rw [← Nat.add_mod_mod count tick g] at residue
  have balanced := Nat.add_mod_eq_add_mod_left (g - tick % g)
    (residue.trans (Nat.mod_mod tick g).symm)
  have sum : g - tick % g + tick % g = g :=
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt tick (Nat.gcd_pos_of_pos_left q hp)))
  rw [Nat.add_left_comm (g - tick % g) count, sum, Nat.add_mod_right, Nat.mod_self] at balanced
  exact Nat.dvd_of_mod_eq_zero balanced

/-- A numerator increase changes the signed bound by at most the increase
times `(p+q-gcd(p,q))/d`, where `d` divides both periods. -/
theorem rationalGap_excess_lipschitz (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d e shift : Nat) (hd : 0 < d) (pd : d ∣ p) (qd : d ∣ q)
    (obs : Nat → Nat) (tick low high : Nat) :
    let a := rightAt p q hq tick
    let b := leftAt p q hp tick
    let edge (excess : Nat) := RateLimitedEdge p q hp hq obs
      (fixedRateSlack d (d+excess)) (fixedRateSlack d (d+excess))
    WeightedWalk (edge e) a low b →
    (∀ w, WeightedWalk (edge (e+shift)) a w b → high ≤ w) →
    high ≤ low + ((p+q-Nat.gcd p q)/d)*shift := by
  dsimp only
  intro route minimum
  let a := rightAt p q hq tick
  let b := leftAt p q hp tick
  let cap := fun k => d*obs k
  let fixed := ObservationOnlyEdge p q hp hq cap
  let growth := BaselineStepEdge p q hp hq 1 1
  have scaled := (rational_clock_walk_scaled p q hp hq d e hd pd qd obs tick).1 _ route
  have unit (u : Nat) : fixedRateSlack 1 (1+1*u) = (fun _ => u) := by
    rw [Nat.one_mul]
    exact funext (unit_slack u)
  have graph (u : Nat) :
      RateLimitedEdge p q hp hq cap (fun _ => u) (fun _ => u) = ShiftedEdge fixed growth u := by
    have converted := rateLimited_eq_shifted p q hp hq cap 1 1 u (by omega) (by omega)
    rw [unit] at converted
    exact converted
  change WeightedWalk (RateLimitedEdge p q hp hq cap (fun _ => e) (fun _ => e)) a (d*low) b at scaled
  rw [graph] at scaled
  let cover : List (Phase p q) := (List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr
  have covers (x : Phase p q) : x ∈ cover := by
    cases x with
    | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  obtain ⟨base,count,walk,cheap,small⟩ :=
    scaled.exists_short_counted cover covers (fun _ _ _ h => h)
  have divisible := query_step_count_gcd p q hp hq cap tick walk
  have coverSize : cover.length = p+q := by simp [cover]
  rw [coverSize] at small
  have gapMultiple := Nat.dvd_sub (Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q))
    divisible
  have countBound : count ≤ p+q-Nat.gcd p q := by
    have gapBound := Nat.le_of_dvd (Nat.sub_pos_of_lt small) gapMultiple
    omega
  obtain ⟨blocks, rfl⟩ := scaled_query_step_count_divisible p q hp hq d hd pd qd obs tick walk
  have blocksBound : blocks ≤ (p+q-Nat.gcd p q)/d := by
    rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm blocks d]
    exact countBound
  have lift := walk.evaluate (e+shift)
  rw [← graph] at lift
  obtain ⟨up, elevated, price⟩ :=
    (rational_clock_walk_scaled p q hp hq d (e+shift) hd pd qd obs tick).2 _ lift
  have elevatedMin := minimum _ elevated
  have scaledMin := Nat.mul_le_mul_left d elevatedMin
  have stepBound := Nat.mul_le_mul_left d (Nat.mul_le_mul_right shift blocksBound)
  have goal := Nat.le_of_mul_le_mul_left (c := d) (a := high)
    (b := low+((p+q-Nat.gcd p q)/d)*shift)
  apply goal _ hd
  rw [Nat.mul_add]
  rw [Nat.mul_add] at price
  simp only [Nat.mul_assoc] at price cheap
  omega

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
