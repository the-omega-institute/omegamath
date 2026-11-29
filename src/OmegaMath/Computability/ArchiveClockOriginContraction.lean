/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockCommonOrigin
import all OmegaMath.Computability.ArchiveClockCommonOrigin
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import Init.Omega

/-! Omega original.

Identifying the two initial phases contracts one observed edge. A walk in
the contracted graph can be lifted using that edge at most once, even when
the given walk visits the shared vertex repeatedly.
-/

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private abbrev AtOrigin {V : Type} (a b x : V) : Prop := x = a ∨ x = b

private inductive LiftShape {V : Type} (edge : V → V → Prop) (a b first last : V)
    (bound : Nat) : Prop
  | regular {n : Nat} : Walk edge first n last → n ≤ bound → LiftShape edge a b first last bound
  | split {u v : V} {m n : Nat} : AtOrigin a b u → AtOrigin a b v →
      Walk edge first m u → Walk edge v n last → m + n ≤ bound →
      LiftShape edge a b first last bound

private theorem LiftShape.append {V : Type} {edge : V → V → Prop} {a b x y z : V} {bound : Nat}
    (shape : LiftShape edge a b x y bound) (link : edge y z) :
    LiftShape edge a b x z (bound + 1) := by
  cases shape with
  | regular path short => exact .regular (.snoc path link) (by omega)
  | split firstOrigin nextOrigin first last short =>
    exact .split firstOrigin nextOrigin first (.snoc last link) (by omega)

private theorem LiftShape.changeOrigin {V : Type} {edge : V → V → Prop}
    {a b start finish other : V} {bound : Nat}
    (shape : LiftShape edge a b start finish bound)
    (here : AtOrigin a b finish) (there : AtOrigin a b other) :
    LiftShape edge a b start other bound := by
  cases shape with
  | regular path short => exact .split here there path .nil (by omega)
  | split firstOrigin _ first _ short => exact .split firstOrigin there first .nil (by omega)

private theorem LiftShape.join {V : Type} {edge : V → V → Prop} {a b x y : V} {bound : Nat}
    (shape : LiftShape edge a b x y bound) (forward : edge a b) (back : edge b a) :
    ∃ n, Walk edge x n y ∧ n ≤ bound + 1 := by
  have append {u v : V} {m n : Nat} (p : Walk edge u m v) (q : Walk edge v n y) :
      Walk edge u (m+n) y := by
    clear shape forward back
    induction q with
    | nil => exact p
    | snoc _ link ih => exact .snoc ih link
  cases shape with
  | regular path short => exact ⟨_, path, by omega⟩
  | split uOrigin vOrigin first last short =>
    rcases uOrigin with rfl | rfl <;> rcases vOrigin with rfl | rfl
    · exact ⟨_, append first last, by omega⟩
    · exact ⟨_, append (.snoc first forward) last, by omega⟩
    · exact ⟨_, append (.snoc first back) last, by omega⟩
    · exact ⟨_, append first last, by omega⟩

private def CollapsedEdge {V : Type} (edge : V → V → Prop) (represent : V → V)
    (x y : V) : Prop :=
  ∃ u v, edge u v ∧ represent u = x ∧ represent v = y

private theorem walk_shape {V : Type} (edge : V → V → Prop) (represent : V → V) (a b : V)
    (collision : ∀ u v, represent u = represent v →
      u = v ∨ (AtOrigin a b u ∧ AtOrigin a b v))
    (x : V) {endVertex : V} {n : Nat}
    (path : Walk (CollapsedEdge edge represent) (represent x) n endVertex) :
    ∀ y, represent y = endVertex → LiftShape edge a b x y n := by
  induction path with
  | nil =>
    intro y same
    rcases collision x y same.symm with rfl | ⟨originFrom, originTo⟩
    · exact .regular .nil (Nat.le_refl 0)
    · exact .split originFrom originTo .nil .nil (Nat.le_refl 0)
  | @snoc n middle endVertex path link ih =>
    intro y same
    obtain ⟨u, v, edgeUV, uAt, vAt⟩ := link
    have toV := (ih u uAt).append edgeUV
    rcases collision v y (vAt.trans same.symm) with rfl | ⟨originFrom, originTo⟩
    · exact toV
    · exact toV.changeOrigin originFrom originTo

private theorem origin_collision (p q : Nat) (hp : 0 < p) (hq : 0 < q) (x y : Phase p q)
    (same : commonOriginPhase p q hp x = commonOriginPhase p q hp y) :
    x = y ∨ (AtOrigin (leftAt p q hp 0) (rightAt p q hq 0) x ∧
      AtOrigin (leftAt p q hp 0) (rightAt p q hq 0) y) := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact Or.inl same
    | inr j =>
      by_cases initial : j.val = 0
      · right
        have li : Sum.inl i = leftAt p q hp 0 := by
          simpa only [commonOriginPhase, initial, ite_true] using same
        have rj : Sum.inr j = rightAt p q hq 0 := by
          apply congrArg Sum.inr
          apply Fin.ext
          simpa [rightAt] using initial
        exact ⟨Or.inl li, Or.inr rj⟩
      · simp [commonOriginPhase, initial] at same
  | inr i =>
    cases y with
    | inl j =>
      by_cases initial : i.val = 0
      · right
        have rj : Sum.inl j = leftAt p q hp 0 := by
          simpa only [commonOriginPhase, initial, ite_true] using same.symm
        have li : Sum.inr i = rightAt p q hq 0 := by
          apply congrArg Sum.inr
          apply Fin.ext
          simpa [rightAt] using initial
        exact ⟨Or.inr li, Or.inl rj⟩
      · simp [commonOriginPhase, initial] at same
    | inr j =>
      left
      by_cases iz : i.val = 0 <;> by_cases jz : j.val = 0
      · exact congrArg Sum.inr (Fin.ext (iz.trans jz.symm))
      · simp [commonOriginPhase, iz, jz, leftAt] at same
      · simp [commonOriginPhase, iz, jz, leftAt] at same
      · simpa [commonOriginPhase, iz, jz] using same

theorem commonOrigin_phase_distance_decreases_by_at_most_one
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (tick : Nat) :
    let left := leftAt p q hp tick
    let right := rightAt p q hq tick
    let represent := commonOriginPhase p q hp
    ∃ original joined,
      Walk (ObservedEdge p q hp hq) left original right ∧
      (∀ n, Walk (ObservedEdge p q hp hq) left n right → original ≤ n) ∧
      Walk (CommonOriginEdge p q hp hq) (represent left) joined (represent right) ∧
      (∀ n, Walk (CommonOriginEdge p q hp hq) (represent left) n (represent right) → joined ≤ n) ∧
      joined ≤ original ∧ original ≤ joined + 1 := by
  obtain ⟨original, originalWalk, originalShortest, _, _⟩ :=
    observedPhase_exact_periodic_gap p q hp hq tick 0
  obtain ⟨joined, joinedWalk, joinedShortest, _, _⟩ :=
    exact_gap_with_common_origin p q hp hq tick 0
  refine ⟨original, joined, originalWalk, originalShortest, joinedWalk, joinedShortest, ?_, ?_⟩
  · exact joinedShortest _ (walk_commonOriginPhase p q hp hq _ _ original originalWalk)
  · have early : 0 < p + q - Nat.gcd p q := by
      have bounded := Nat.gcd_le_left q hp
      omega
    have originEdge : ObservedEdge p q hp hq (leftAt p q hp 0) (rightAt p q hq 0) :=
      ⟨0, early, Or.inl ⟨rfl, rfl⟩⟩
    have shape := walk_shape (ObservedEdge p q hp hq) (commonOriginPhase p q hp)
      (leftAt p q hp 0) (rightAt p q hq 0) (origin_collision p q hp hq)
      (leftAt p q hp tick) joinedWalk (rightAt p q hq tick) rfl
    obtain ⟨m, replay, short⟩ :=
      shape.join originEdge (observedEdge_symm p q hp hq _ _ originEdge)
    exact Nat.le_trans (originalShortest m replay) short


end Omega.Computability.ArchiveTables.ArchivePhaseGraph
